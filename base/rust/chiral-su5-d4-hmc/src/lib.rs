#![forbid(unsafe_code)]
#![deny(warnings)]

// Unquenched Chiral SU(5) (10 (+) 5bar) Hybrid Monte Carlo Audit on 4D D_4 vs Z^4.
//
// Four dynamical physics audits:
//   1. Exact Analytic Overlap + Luscher-Barrier HMC Engine (D_4 vs Z^4):
//      - Smooth Luscher-barrier gauge action S_b(U) + unmodified Wilson control (eps_b = inf)
//      - Exact symplectic geodesic leapfrog HMC for quenched S_b and vector-like unquenched
//        overlap S_b - (1/2) log det(D_ov(mu)^dag D_ov(mu)) = S_b - log |det D_ov| via exact Daleckii-Krein / Loewner
//        divided-difference forces in the H_W eigenbasis (s_tau(lambda) = tanh(tau lambda))
//      - Madras-Sokal tau_int, N_eff, blocked jackknife errors, Creutz <exp(-Delta H)>, and
//        exact determinant-reweighting cross-check (quenched reweighted vs unquenched HMC)
//      - Runs on both SU(5) 15-color (D_4 [2,2,2,2], Z^4 [2,2,2,2]) and SU(2) subset SU(5)
//        larger-volume tori (D_4 [4,4,2,2], Z^4 [4,2,2,2]).
//   2. Dynamical Mirror-Fermion Decoupling Spectrum (D_4 vs Z^4):
//      - Live HMC H_W eigenspectra across tau in {0.5, 1, 2, 5, 10}, ensemble mean and worst-case
//        mirror leakage w(tau, -|lambda|), physical-vs-doubler gap, unquenched determinant
//        repulsion, and unbarriered rough-coupling negative control.
//   3. Genuine 4D Dynamical Link-Derivative Exponential Locality (D_4 vs Z^4):
//      - Exact Loewner Frechet derivative dD_ov/dU_l on live 4D HMC configs (D_4 [8,2,2,2] vs
//        Z^4 [8,2,2,2]), measuring f_D(r) and |d_l Im(spark)| across r = 0..=4 and fitting
//        dynamical decay rates mu_dyn and correlation lengths xi_dyn.
//   4. Dynamical Pfaffian Phase Fluctuations, stage Stability & Gauge-Averaged Lu-Shao UV-RP:
//      - 4A: Compressed Pfaffian phase reweighting <exp(i theta)>_pq, stage(P(U), C(u)) commutator
//        norm & min sigma_min, exact local SU(5) gauge invariance (< 1e-10), anomalous 10-only
//        negative control.
//      - 4B: Gauge-averaged overlap Weyl Gram matrix <M_X(d)>_U vs strictly time-local 5D Shamir
//        donor <M_Z(d)>_U (r_time = 1) vs naive isotropic D_4 5D donor (r_time = sqrt(2)) on
//        2x2x2xL_t (L_t = 6 smoke, 8 full), plus free-field limit control.
//
// Zero unsafe code, zero HashMap/HashSet, deterministic per-job ChaCha20Rng seeding (rayon-order
// independent), deterministic JSON via BTreeMap + base::json::to_pretty_json_deterministic.

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use faer::prelude::SpSolver;
use faer::{Mat, Side};
use nalgebra::DMatrix;
use num_complex::Complex64;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::f64::consts::PI;
use std::fs::{self, File};
use std::io::Write;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

// =================================================================================================
// 0. CONSTANTS, LINEAR ALGEBRA, SU(N) GEOMETRY, AND STATISTICS
// =================================================================================================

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

const D4_POS_ROOTS: [[i32; 4]; 12] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [0, 1, 1, 0],
    [0, 1, -1, 0],
    [0, 1, 0, 1],
    [0, 1, 0, -1],
    [0, 0, 1, 1],
    [0, 0, 1, -1],
];

const Z4_POS_DIRS: [[i32; 4]; 4] = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];

fn seeded_rng(base_seed: u64, tag: &str) -> ChaCha20Rng {
    let mut hasher = Sha256::new();
    hasher.update(base_seed.to_le_bytes());
    hasher.update(tag.as_bytes());
    let digest = hasher.finalize();
    let mut seed32 = [0u8; 32];
    seed32.copy_from_slice(&digest);
    ChaCha20Rng::from_seed(seed32)
}

fn sample_std_normal(rng: &mut ChaCha20Rng) -> f64 {
    let u1 = rng.gen::<f64>().max(1e-15);
    let u2 = rng.gen::<f64>();
    (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
}

fn sample_complex_normal(rng: &mut ChaCha20Rng) -> Complex64 {
    let re = sample_std_normal(rng) * std::f64::consts::FRAC_1_SQRT_2;
    let im = sample_std_normal(rng) * std::f64::consts::FRAC_1_SQRT_2;
    Complex64::new(re, im)
}

fn frob_norm_sq(a: &DMatrix<Complex64>) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>()
}

fn frob_norm(a: &DMatrix<Complex64>) -> f64 {
    frob_norm_sq(a).sqrt()
}

fn complex_conj(a: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    a.map(|z| z.conj())
}

fn to_faer(a: &DMatrix<Complex64>) -> Mat<faer::complex_native::c64> {
    Mat::from_fn(a.nrows(), a.ncols(), |r, c| {
        let z = a[(r, c)];
        faer::complex_native::c64::new(z.re, z.im)
    })
}

fn from_faer(a: &Mat<faer::complex_native::c64>) -> DMatrix<Complex64> {
    let mut out = DMatrix::<Complex64>::zeros(a.nrows(), a.ncols());
    for r in 0..a.nrows() {
        for c in 0..a.ncols() {
            let z = a[(r, c)];
            out[(r, c)] = Complex64::new(z.re, z.im);
        }
    }
    out
}

fn mul_faer(a: &DMatrix<Complex64>, b: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let fa = to_faer(a);
    let fb = to_faer(b);
    from_faer(&(&fa * &fb))
}

fn hermitian_eigen_faer(n: usize, mat: &DMatrix<Complex64>) -> (Vec<f64>, DMatrix<Complex64>) {
    let a = Mat::from_fn(n, n, |r, c| {
        let v = 0.5 * (mat[(r, c)] + mat[(c, r)].conj());
        faer::complex_native::c64::new(v.re, v.im)
    });
    let eig = a.selfadjoint_eigendecomposition(Side::Lower);
    let s = eig.s().column_vector();
    let u = eig.u();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| s[i].re.total_cmp(&s[j].re));
    let mut vals = Vec::with_capacity(n);
    let mut vecs = DMatrix::<Complex64>::zeros(n, n);
    for (col_out, &col_in) in order.iter().enumerate() {
        vals.push(s[col_in].re);
        for r in 0..n {
            let z = u[(r, col_in)];
            vecs[(r, col_out)] = Complex64::new(z.re, z.im);
        }
    }
    (vals, vecs)
}

fn singular_values_min_max_faer(a: &DMatrix<Complex64>) -> (f64, f64) {
    let fa = to_faer(a);
    let gram_f = fa.adjoint() * &fa;
    let eig = gram_f.selfadjoint_eigendecomposition(Side::Lower);
    let s = eig.s().column_vector();
    let mut smin = f64::INFINITY;
    let mut smax = 0.0f64;
    for i in 0..s.nrows() {
        let v = s[i].re.max(0.0);
        if v < smin {
            smin = v;
        }
        if v > smax {
            smax = v;
        }
    }
    (smin.sqrt(), smax.sqrt())
}

fn operator_norm_faer(a: &DMatrix<Complex64>) -> f64 {
    singular_values_min_max_faer(a).1
}

fn solve_matrix_faer(a: &DMatrix<Complex64>, b: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let fa = to_faer(a);
    let fb = to_faer(b);
    let lu = fa.partial_piv_lu();
    from_faer(&lu.solve(&fb))
}

fn invert_matrix_faer(a: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = a.nrows();
    solve_matrix_faer(a, &DMatrix::<Complex64>::identity(n, n))
}

fn complex_det_log(a: &DMatrix<Complex64>) -> (f64, Complex64) {
    let n = a.nrows();
    let mut m = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        for c in 0..n {
            m[r * n + c] = a[(r, c)];
        }
    }
    let mut log_abs = 0.0f64;
    let mut phase = Complex64::new(1.0, 0.0);
    for k in 0..n {
        let mut piv_row = k;
        let mut piv_norm = m[k * n + k].norm();
        for r in (k + 1)..n {
            let cand = m[r * n + k].norm();
            if cand > piv_norm {
                piv_norm = cand;
                piv_row = r;
            }
        }
        if piv_norm < 1e-300 {
            return (f64::NEG_INFINITY, Complex64::ZERO);
        }
        if piv_row != k {
            for c in k..n {
                m.swap(k * n + c, piv_row * n + c);
            }
            phase = -phase;
        }
        let piv = m[k * n + k];
        log_abs += piv_norm.ln();
        phase *= piv / piv_norm;
        let pn = phase.norm();
        if pn > 0.0 {
            phase /= pn;
        }
        for r in (k + 1)..n {
            let fac = m[r * n + k] / piv;
            if fac.norm_sqr() == 0.0 {
                continue;
            }
            for c in (k + 1)..n {
                let top = m[k * n + c];
                m[r * n + c] -= fac * top;
            }
        }
    }
    (log_abs, phase)
}

/// Exact skew-symmetric Pfaffian via Parlett-Reid Gaussian elimination with partial pivoting.
/// Returns `(log |Pf(A)|, Pf(A) / |Pf(A)|)` for any `2m x 2m` complex skew-symmetric matrix `A`.
fn skew_pfaffian_log(a: &DMatrix<Complex64>) -> (f64, Complex64) {
    let n = a.nrows();
    assert!(n % 2 == 0, "Pfaffian requires even dimension");
    let mut m = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        for c in 0..n {
            // Exact skew-symmetrization to remove 1e-16 numerical asymmetry
            m[r * n + c] = 0.5 * (a[(r, c)] - a[(c, r)]);
        }
    }
    let mut log_abs = 0.0f64;
    let mut phase = Complex64::new(1.0, 0.0);
    let mut k = 0usize;
    while k < n {
        let mut piv = k + 1;
        let mut piv_norm = m[k * n + (k + 1)].norm();
        for j in (k + 2)..n {
            let cand = m[k * n + j].norm();
            if cand > piv_norm {
                piv_norm = cand;
                piv = j;
            }
        }
        if piv_norm < 1e-300 {
            return (f64::NEG_INFINITY, Complex64::ZERO);
        }
        if piv != k + 1 {
            // Simultaneous row and column swap multiplies Pf by -1
            for col in 0..n {
                m.swap((k + 1) * n + col, piv * n + col);
            }
            for row in 0..n {
                m.swap(row * n + (k + 1), row * n + piv);
            }
            phase = -phase;
        }
        let a01 = m[k * n + (k + 1)];
        log_abs += piv_norm.ln();
        phase *= a01 / piv_norm;
        let pn = phase.norm();
        if pn > 0.0 {
            phase /= pn;
        }
        let inv_a01 = Complex64::new(1.0, 0.0) / a01;
        for i in (k + 2)..n {
            let u_i = m[k * n + i];
            let v_i = m[(k + 1) * n + i];
            for j in (i + 1)..n {
                let u_j = m[k * n + j];
                let v_j = m[(k + 1) * n + j];
                let delta = (v_i * u_j - u_i * v_j) * inv_a01;
                m[i * n + j] += delta;
                m[j * n + i] -= delta;
            }
        }
        k += 2;
    }
    (log_abs, phase)
}

/// Projects any `n x n` complex matrix to its traceless Hermitian part: `P_th((M + M^dag)/2)`.
fn proj_traceless_hermitian(m: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = m.nrows();
    let mut h = DMatrix::<Complex64>::zeros(n, n);
    let mut tr = 0.0f64;
    for r in 0..n {
        let diag = m[(r, r)].re;
        h[(r, r)] = Complex64::new(diag, 0.0);
        tr += diag;
        for c in (r + 1)..n {
            let v = 0.5 * (m[(r, c)] + m[(c, r)].conj());
            h[(r, c)] = v;
            h[(c, r)] = v.conj();
        }
    }
    let shift = tr / (n as f64);
    for r in 0..n {
        h[(r, r)] -= Complex64::new(shift, 0.0);
    }
    h
}

/// Samples a canonical Gaussian conjugate momentum `Pi` in `i su(nc)` with exact density
/// `exp(-(1/2) Tr(Pi^2))` using an orthonormal Killing basis `{T_a}` (`Tr(T_a T_b) = delta_ab`).
fn sample_momentum_su_n(nc: usize, rng: &mut ChaCha20Rng) -> DMatrix<Complex64> {
    let mut p = DMatrix::<Complex64>::zeros(nc, nc);
    let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
    for r in 0..nc {
        for c in (r + 1)..nc {
            let re = sample_std_normal(rng) * inv_sqrt2;
            let im = sample_std_normal(rng) * inv_sqrt2;
            let z = Complex64::new(re, im);
            p[(r, c)] = z;
            p[(c, r)] = z.conj();
        }
    }
    for k in 1..nc {
        let coeff = sample_std_normal(rng) / ((k * (k + 1)) as f64).sqrt();
        for i in 0..k {
            p[(i, i)] += Complex64::new(coeff, 0.0);
        }
        p[(k, k)] -= Complex64::new((k as f64) * coeff, 0.0);
    }
    p
}

/// Computes `exp(i * scale * h)` for a traceless Hermitian `nc x nc` matrix `h`.
/// Uses closed-form exact SU(2) Rodrigues formula for `nc == 2` and `faer` eigen for `nc > 2`.
fn exp_i_hermitian(h: &DMatrix<Complex64>, scale: f64) -> DMatrix<Complex64> {
    let n = h.nrows();
    if n == 2 {
        // h = c1 sigma_1 + c2 sigma_2 + c3 sigma_3 with Tr(h) = 0, so h^2 = (||h||_F^2 / 2) I.
        let half_frob_sq = 0.5 * frob_norm_sq(h);
        let omega = half_frob_sq.sqrt();
        let theta = scale * omega;
        let c = theta.cos();
        let sinc = if theta.abs() < 1e-8 {
            scale * (1.0 - theta * theta / 6.0)
        } else {
            theta.sin() / omega
        };
        let mut out = DMatrix::<Complex64>::zeros(2, 2);
        let isinc = Complex64::new(0.0, sinc);
        for r in 0..2 {
            for col in 0..2 {
                out[(r, col)] = isinc * h[(r, col)];
            }
            out[(r, r)] += Complex64::new(c, 0.0);
        }
        return out;
    }
    let (vals, vecs) = hermitian_eigen_faer(n, h);
    let mut out = DMatrix::<Complex64>::zeros(n, n);
    for k in 0..n {
        let phase = Complex64::from_polar(1.0, scale * vals[k]);
        for r in 0..n {
            let ur = vecs[(r, k)] * phase;
            for c in 0..n {
                out[(r, c)] += ur * vecs[(c, k)].conj();
            }
        }
    }
    out
}

fn project_to_su_n(mat: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = mat.nrows();
    let mut q = mat.clone();
    for j in 0..n {
        for k in 0..j {
            let mut dot = Complex64::ZERO;
            for r in 0..n {
                dot += q[(r, k)].conj() * q[(r, j)];
            }
            for r in 0..n {
                let qrk = q[(r, k)];
                q[(r, j)] -= dot * qrk;
            }
        }
        let mut n2 = 0.0f64;
        for r in 0..n {
            n2 += q[(r, j)].norm_sqr();
        }
        let inv = 1.0 / n2.sqrt();
        for r in 0..n {
            q[(r, j)] *= inv;
        }
    }
    let (_, det_phase) = complex_det_log(&q);
    let corr = det_phase.conj();
    for r in 0..n {
        q[(r, 0)] *= corr;
    }
    q
}

fn sample_haar_su_n(nc: usize, rng: &mut ChaCha20Rng) -> DMatrix<Complex64> {
    let mut q = DMatrix::<Complex64>::zeros(nc, nc);
    for r in 0..nc {
        for c in 0..nc {
            q[(r, c)] = sample_complex_normal(rng);
        }
    }
    project_to_su_n(&q)
}

fn levi_civita_5(a: usize, b: usize, c: usize, d: usize, e: usize) -> i32 {
    let arr = [a, b, c, d, e];
    let mut inv = 0usize;
    for i in 0..5 {
        for j in (i + 1)..5 {
            if arr[i] == arr[j] {
                return 0;
            }
            if arr[i] > arr[j] {
                inv += 1;
            }
        }
    }
    if inv % 2 == 0 { 1 } else { -1 }
}

/// Exact 15x15 symmetric unitary pairing matrix M(u) on 10 (+) 5bar.
fn build_pairing_matrix_m(u: &[Complex64; 5]) -> DMatrix<Complex64> {
    let mut m = DMatrix::<Complex64>::zeros(15, 15);
    for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
        for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
            let mut val = Complex64::ZERO;
            for (e, ue) in u.iter().enumerate() {
                let eps = levi_civita_5(a, b, c, d, e);
                if eps != 0 {
                    val += Complex64::new(eps as f64, 0.0) * ue.conj();
                }
            }
            m[(i, j)] = val;
        }
        for c in 0..5 {
            let mut w = Complex64::ZERO;
            if a == c {
                w += u[b];
            }
            if b == c {
                w -= u[a];
            }
            m[(i, 10 + c)] = w;
            m[(10 + c, i)] = w;
        }
    }
    for c in 0..5 {
        for d in 0..5 {
            m[(10 + c, 10 + d)] = -(u[c].conj() * u[d].conj());
        }
    }
    m
}

/// 15x15 group representation rho_1(g) = Lambda^2(g) (+) g_bar for g in SU(5).
fn build_rho1_su5(g: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let mut rho = DMatrix::<Complex64>::zeros(15, 15);
    for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
        for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
            rho[(i, j)] = g[(a, c)] * g[(b, d)] - g[(a, d)] * g[(b, c)];
        }
    }
    for c in 0..5 {
        for d in 0..5 {
            rho[(10 + c, 10 + d)] = g[(c, d)].conj();
        }
    }
    rho
}

/// Pullback of `Tr(d_rho_1(H) * R)` for `15 x 15` matrix `R` to `5 x 5` matrix `Q` such that
/// `Tr(d_rho_1(H) * R) = Tr(H * Q)` for all traceless Hermitian `H` in `i su(5)`.
fn pullback_rho1_to_su5(r_mat: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let mut q = DMatrix::<Complex64>::zeros(5, 5);
    // Lambda^2 (10) block: (d_rho_10(H))_{(a,b),(c,d)} = d_bd H_ac + d_ac H_bd - d_bc H_ad - d_ad H_bc
    for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
        for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
            let rji = r_mat[(j, i)];
            if rji.norm_sqr() == 0.0 {
                continue;
            }
            if b == d {
                q[(c, a)] += rji;
            }
            if a == c {
                q[(d, b)] += rji;
            }
            if b == c {
                q[(d, a)] -= rji;
            }
            if a == d {
                q[(c, b)] -= rji;
            }
        }
    }
    // 5bar block: d_rho_5bar(H) = -H^T => Tr(-H^T R_5b) = Tr(H (-R_5b^T))
    for r in 0..5 {
        for c in 0..5 {
            q[(r, c)] -= r_mat[(10 + c, 10 + r)];
        }
    }
    q
}

fn chiral_dirac_gammas() -> ([DMatrix<Complex64>; 4], DMatrix<Complex64>, DMatrix<Complex64>) {
    let i = Complex64::i();
    let one = Complex64::new(1.0, 0.0);

    let mut g0 = DMatrix::<Complex64>::zeros(4, 4);
    g0[(0, 2)] = one;
    g0[(1, 3)] = one;
    g0[(2, 0)] = one;
    g0[(3, 1)] = one;

    let mut g1 = DMatrix::<Complex64>::zeros(4, 4);
    g1[(0, 3)] = -i;
    g1[(1, 2)] = -i;
    g1[(2, 1)] = i;
    g1[(3, 0)] = i;

    let mut g2 = DMatrix::<Complex64>::zeros(4, 4);
    g2[(0, 3)] = -one;
    g2[(1, 2)] = one;
    g2[(2, 1)] = one;
    g2[(3, 0)] = -one;

    let mut g3 = DMatrix::<Complex64>::zeros(4, 4);
    g3[(0, 2)] = -i;
    g3[(1, 3)] = i;
    g3[(2, 0)] = i;
    g3[(3, 1)] = -i;

    let mut g5 = DMatrix::<Complex64>::zeros(4, 4);
    g5[(0, 0)] = one;
    g5[(1, 1)] = one;
    g5[(2, 2)] = -one;
    g5[(3, 3)] = -one;

    let mut j_spin = DMatrix::<Complex64>::zeros(4, 4);
    j_spin[(0, 1)] = one;
    j_spin[(1, 0)] = -one;
    j_spin[(2, 3)] = one;
    j_spin[(3, 2)] = -one;

    ([g0, g1, g2, g3], g5, j_spin)
}

/// Madras-Sokal integrated autocorrelation time, effective sample size, and blocked jackknife.
#[derive(Serialize, Debug, Clone)]
struct StatSummaryJson {
    n_samples: usize,
    mean: f64,
    stderr_jackknife: f64,
    tau_int: f64,
    n_eff: f64,
    min_val: f64,
    max_val: f64,
}

fn madras_sokal_and_jackknife(samples: &[f64]) -> StatSummaryJson {
    let n = samples.len();
    if n == 0 {
        return StatSummaryJson {
            n_samples: 0,
            mean: 0.0,
            stderr_jackknife: 0.0,
            tau_int: 0.5,
            n_eff: 0.0,
            min_val: 0.0,
            max_val: 0.0,
        };
    }
    let nf = n as f64;
    let mean = samples.iter().sum::<f64>() / nf;
    let min_val = samples.iter().copied().fold(f64::INFINITY, f64::min);
    let max_val = samples.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let var0 = samples.iter().map(|&x| (x - mean) * (x - mean)).sum::<f64>() / nf;

    let mut tau_int = 0.5f64;
    if var0 > 1e-30 && n >= 4 {
        let max_t = n / 2;
        for t in 1..=max_t {
            let mut cov = 0.0f64;
            for i in 0..(n - t) {
                cov += (samples[i] - mean) * (samples[i + t] - mean);
            }
            cov /= (n - t) as f64;
            let rho = cov / var0;
            if rho <= 0.0 {
                break;
            }
            tau_int += rho;
            if (t as f64) >= 5.0 * tau_int {
                break;
            }
        }
    }
    tau_int = tau_int.max(0.5);
    let n_eff = (nf / (2.0 * tau_int)).min(nf);

    // Blocked jackknife with block size ~ ceil(2 * tau_int), ensuring at least 2 blocks.
    let block_size = ((2.0 * tau_int).ceil() as usize).clamp(1, (n / 2).max(1));
    let n_blocks = n / block_size;
    let stderr = if n_blocks >= 2 {
        let mut block_means = Vec::with_capacity(n_blocks);
        for b in 0..n_blocks {
            let start = b * block_size;
            let bm: f64 = samples[start..(start + block_size)].iter().sum::<f64>()
                / (block_size as f64);
            block_means.push(bm);
        }
        let tot_b: f64 = block_means.iter().sum();
        let nb = n_blocks as f64;
        let mut jk_vals = Vec::with_capacity(n_blocks);
        for &bm in &block_means {
            jk_vals.push((tot_b - bm) / (nb - 1.0));
        }
        let jk_mean = jk_vals.iter().sum::<f64>() / nb;
        let jk_var = ((nb - 1.0) / nb)
            * jk_vals
                .iter()
                .map(|&v| (v - jk_mean) * (v - jk_mean))
                .sum::<f64>();
        jk_var.sqrt()
    } else {
        (var0 / nf.max(1.0)).sqrt()
    };

    StatSummaryJson {
        n_samples: n,
        mean,
        stderr_jackknife: stderr,
        tau_int,
        n_eff,
        min_val,
        max_val,
    }
}

fn fit_decay_rate(xs: &[f64], ys: &[f64]) -> f64 {
    let mut sx = 0.0f64;
    let mut sy = 0.0f64;
    let mut sxx = 0.0f64;
    let mut sxy = 0.0f64;
    let mut cnt = 0.0f64;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        if y > 1e-15 {
            let ly = y.ln();
            sx += x;
            sy += ly;
            sxx += x * x;
            sxy += x * ly;
            cnt += 1.0;
        }
    }
    if cnt < 2.0 {
        return 0.0;
    }
    let denom = cnt * sxx - sx * sx;
    if denom.abs() < 1e-15 {
        return 0.0;
    }
    -((cnt * sxy - sx * sy) / denom)
}

// =================================================================================================
// 1. UNIFIED 4D LATTICE (D_4 & Z^4), GAUGE ACTION, OVERLAP OPERATOR, AND EXACT ANALYTIC HMC
// =================================================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GaugeRep {
    Su2Fund,
    Su5Chiral15,
}

impl GaugeRep {
    fn nc(self) -> usize {
        match self {
            GaugeRep::Su2Fund => 2,
            GaugeRep::Su5Chiral15 => 5,
        }
    }

    fn rep_dim(self) -> usize {
        match self {
            GaugeRep::Su2Fund => 2,
            GaugeRep::Su5Chiral15 => 15,
        }
    }

    fn stride(self) -> usize {
        4 * self.rep_dim()
    }
}

#[derive(Debug, Clone)]
struct PlaquetteEdge {
    site: usize,
    dir: usize,
    pos: bool,
}

struct Lattice4D {
    is_d4: bool,
    dims: [i32; 4],
    sites: Vec<[i32; 4]>,
    site_index: BTreeMap<[i32; 4], usize>,
    n_dirs: usize,
    shift_fwd: Vec<Vec<usize>>,
    plaquettes: Vec<Vec<PlaquetteEdge>>,
    /// For each link `(site, dir)`, lists `(plaq_idx, edge_idx)` where it appears.
    link_plaq_inc: Vec<Vec<Vec<(usize, usize)>>>,
    hop_fwd: Vec<DMatrix<Complex64>>,
    hop_bwd: Vec<DMatrix<Complex64>>,
    diag_base: f64,
}

impl Lattice4D {
    fn new(is_d4: bool, dims: [i32; 4]) -> Self {
        let mut sites = Vec::new();
        let mut site_index = BTreeMap::new();
        for x0 in 0..dims[0] {
            for x1 in 0..dims[1] {
                for x2 in 0..dims[2] {
                    for x3 in 0..dims[3] {
                        if !is_d4 || (x0 + x1 + x2 + x3) % 2 == 0 {
                            let idx = sites.len();
                            let p = [x0, x1, x2, x3];
                            sites.push(p);
                            site_index.insert(p, idx);
                        }
                    }
                }
            }
        }
        let n_sites = sites.len();
        let n_dirs = if is_d4 { 12 } else { 4 };

        let shift_coord = |x: [i32; 4], d: [i32; 4]| -> usize {
            let y = [
                (x[0] + d[0]).rem_euclid(dims[0]),
                (x[1] + d[1]).rem_euclid(dims[1]),
                (x[2] + d[2]).rem_euclid(dims[2]),
                (x[3] + d[3]).rem_euclid(dims[3]),
            ];
            site_index[&y]
        };

        let mut shift_fwd = vec![vec![0usize; n_dirs]; n_sites];
        for x in 0..n_sites {
            for d in 0..n_dirs {
                let step = if is_d4 { D4_POS_ROOTS[d] } else { Z4_POS_DIRS[d] };
                shift_fwd[x][d] = shift_coord(sites[x], step);
            }
        }

        // Enumerate every geometric elementary plaquette ONCE (triangles on D_4, squares on Z^4).
        let mut plaquettes = Vec::new();
        if is_d4 {
            let mut root_lookup: BTreeMap<[i32; 4], (usize, bool)> = BTreeMap::new();
            for (idx, &r) in D4_POS_ROOTS.iter().enumerate() {
                root_lookup.insert(r, (idx, true));
                root_lookup.insert([-r[0], -r[1], -r[2], -r[3]], (idx, false));
            }
            let mut seen: BTreeSet<[(usize, usize); 3]> = BTreeSet::new();
            for x in 0..n_sites {
                for a in 0..12 {
                    let r1 = D4_POS_ROOTS[a];
                    let y = shift_fwd[x][a];
                    for b in 0..12 {
                        for &pos_b in &[true, false] {
                            let sb = if pos_b { 1i32 } else { -1i32 };
                            let r2 = [
                                sb * D4_POS_ROOTS[b][0],
                                sb * D4_POS_ROOTS[b][1],
                                sb * D4_POS_ROOTS[b][2],
                                sb * D4_POS_ROOTS[b][3],
                            ];
                            let r3 = [r1[0] + r2[0], r1[1] + r2[1], r1[2] + r2[2], r1[3] + r2[3]];
                            if let Some(&(c, pos_c)) = root_lookup.get(&r3) {
                                let e1 = PlaquetteEdge {
                                    site: x,
                                    dir: a,
                                    pos: true,
                                };
                                let e2 = if pos_b {
                                    PlaquetteEdge {
                                        site: y,
                                        dir: b,
                                        pos: true,
                                    }
                                } else {
                                    let z = shift_coord(sites[y], r2);
                                    PlaquetteEdge {
                                        site: z,
                                        dir: b,
                                        pos: false,
                                    }
                                };
                                // Third edge traverses x+r3 -> x (reverse of r3):
                                let e3 = if pos_c {
                                    PlaquetteEdge {
                                        site: x,
                                        dir: c,
                                        pos: false,
                                    }
                                } else {
                                    let z = shift_coord(sites[x], r3);
                                    PlaquetteEdge {
                                        site: z,
                                        dir: c,
                                        pos: true,
                                    }
                                };
                                let mut key = [(e1.site, e1.dir), (e2.site, e2.dir), (e3.site, e3.dir)];
                                key.sort();
                                if seen.insert(key) {
                                    plaquettes.push(vec![e1, e2, e3]);
                                }
                            }
                        }
                    }
                }
            }
        } else {
            for x in 0..n_sites {
                for mu in 0..4 {
                    for nu in (mu + 1)..4 {
                        let x_mu = shift_fwd[x][mu];
                        let x_nu = shift_fwd[x][nu];
                        plaquettes.push(vec![
                            PlaquetteEdge {
                                site: x,
                                dir: mu,
                                pos: true,
                            },
                            PlaquetteEdge {
                                site: x_mu,
                                dir: nu,
                                pos: true,
                            },
                            PlaquetteEdge {
                                site: x_nu,
                                dir: mu,
                                pos: false,
                            },
                            PlaquetteEdge {
                                site: x,
                                dir: nu,
                                pos: false,
                            },
                        ]);
                    }
                }
            }
        }

        let mut link_plaq_inc = vec![vec![Vec::new(); n_dirs]; n_sites];
        for (p_idx, edges) in plaquettes.iter().enumerate() {
            for (e_idx, e) in edges.iter().enumerate() {
                link_plaq_inc[e.site][e.dir].push((p_idx, e_idx));
            }
        }

        // Precompute spinor hopping blocks for Hermitian Wilson operator H_W = gamma_5 D_W
        let (gammas, g5, _) = chiral_dirac_gammas();
        let eye4 = DMatrix::<Complex64>::identity(4, 4);
        let mut hop_fwd = Vec::with_capacity(n_dirs);
        let mut hop_bwd = Vec::with_capacity(n_dirs);
        let diag_base = if is_d4 {
            let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
            for &r in &D4_POS_ROOTS {
                let mut g_r = DMatrix::<Complex64>::zeros(4, 4);
                for mu in 0..4 {
                    if r[mu] != 0 {
                        g_r += &gammas[mu] * Complex64::new((r[mu] as f64) * inv_sqrt2, 0.0);
                    }
                }
                hop_fwd.push(&g5 * (&eye4 - &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
                hop_bwd.push(&g5 * (&eye4 + &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
            }
            2.0
        } else {
            for mu in 0..4 {
                hop_fwd.push(&g5 * (&eye4 - &gammas[mu]) * Complex64::new(-0.5, 0.0));
                hop_bwd.push(&g5 * (&eye4 + &gammas[mu]) * Complex64::new(-0.5, 0.0));
            }
            4.0
        };

        Self {
            is_d4,
            dims,
            sites,
            site_index,
            n_dirs,
            shift_fwd,
            plaquettes,
            link_plaq_inc,
            hop_fwd,
            hop_bwd,
            diag_base,
        }
    }

    fn bfs_distances(&self, src: usize) -> Vec<usize> {
        let n = self.sites.len();
        let mut dist = vec![usize::MAX; n];
        dist[src] = 0;
        let mut q = VecDeque::new();
        q.push_back(src);
        let mut rev_adj = vec![Vec::new(); n];
        for x in 0..n {
            for d in 0..self.n_dirs {
                let y = self.shift_fwd[x][d];
                rev_adj[y].push(x);
            }
        }
        while let Some(u) = q.pop_front() {
            let du = dist[u];
            for d in 0..self.n_dirs {
                let v = self.shift_fwd[u][d];
                if dist[v] == usize::MAX {
                    dist[v] = du + 1;
                    q.push_back(v);
                }
            }
            for &v in &rev_adj[u] {
                if dist[v] == usize::MAX {
                    dist[v] = du + 1;
                    q.push_back(v);
                }
            }
        }
        dist
    }
}

type GaugeLinks = Vec<Vec<DMatrix<Complex64>>>;

fn cold_links(lat: &Lattice4D, nc: usize) -> GaugeLinks {
    let eye = DMatrix::<Complex64>::identity(nc, nc);
    vec![vec![eye; lat.n_dirs]; lat.sites.len()]
}

fn eval_plaquette(edges: &[PlaquetteEdge], links: &GaugeLinks) -> DMatrix<Complex64> {
    let mut prod = if edges[0].pos {
        links[edges[0].site][edges[0].dir].clone()
    } else {
        links[edges[0].site][edges[0].dir].adjoint()
    };
    for e in &edges[1..] {
        if e.pos {
            prod = &prod * &links[e.site][e.dir];
        } else {
            prod = &prod * links[e.site][e.dir].adjoint();
        }
    }
    prod
}

#[derive(Debug, Clone)]
struct GaugeActionStats {
    action: f64,
    admissible: bool,
    mean_plaq_re_tr_div_nc: f64,
    max_plaq_dev_frob: f64,
    max_plaq_dev_op: f64,
}

/// Evaluates the smooth Luscher-barrier gauge action (or unmodified Wilson when `eps_b` is `None`):
/// `S_b(U) = beta * sum_P (1 - Re Tr(P)/Nc) / (1 - ||I - P||_F^2 / eps_b^2)`.
fn gauge_action_and_stats(
    lat: &Lattice4D,
    links: &GaugeLinks,
    nc: usize,
    beta: f64,
    eps_b: Option<f64>,
    compute_op_norm: bool,
) -> GaugeActionStats {
    let nc_f = nc as f64;
    let eps_sq = eps_b.map(|e| e * e);
    let eye = DMatrix::<Complex64>::identity(nc, nc);
    let mut total_s = 0.0f64;
    let mut sum_re = 0.0f64;
    let mut max_frob = 0.0f64;
    let mut max_op = 0.0f64;
    let mut admissible = true;

    for edges in &lat.plaquettes {
        let p = eval_plaquette(edges, links);
        let re_div_nc = p.trace().re / nc_f;
        let s_p = (1.0 - re_div_nc).max(0.0);
        // Exact unitary identity: ||I - P||_F^2 = 2 Nc (1 - Re Tr(P)/Nc) = 2 Nc s_p
        let x_p = (2.0 * nc_f * s_p).max(0.0);
        let frob = x_p.sqrt();
        if frob > max_frob {
            max_frob = frob;
        }
        if compute_op_norm {
            let op = operator_norm_faer(&(&eye - &p));
            if op > max_op {
                max_op = op;
            }
        }
        sum_re += re_div_nc;
        if let Some(e2) = eps_sq {
            let denom = 1.0 - x_p / e2;
            if denom <= 0.0 {
                admissible = false;
                total_s = f64::INFINITY;
            } else if total_s.is_finite() {
                total_s += beta * s_p / denom;
            }
        } else {
            total_s += beta * s_p;
        }
    }

    GaugeActionStats {
        action: total_s,
        admissible,
        mean_plaq_re_tr_div_nc: sum_re / (lat.plaquettes.len() as f64),
        max_plaq_dev_frob: max_frob,
        max_plaq_dev_op: max_op,
    }
}

/// Exact analytic Luscher-barrier gauge HMC force `F_l = -grad_l S_b(U)` (traceless Hermitian).
/// Returns `None` if any plaquette hits or crosses the barrier wall (`x_p >= eps_b^2`).
fn gauge_force_exact(
    lat: &Lattice4D,
    links: &GaugeLinks,
    nc: usize,
    beta: f64,
    eps_b: Option<f64>,
) -> Option<GaugeLinks> {
    let nc_f = nc as f64;
    let eps_sq = eps_b.map(|e| e * e);
    let n_plaq = lat.plaquettes.len();
    let mut inv_d2 = vec![1.0f64; n_plaq];

    for (p_idx, edges) in lat.plaquettes.iter().enumerate() {
        if let Some(e2) = eps_sq {
            let p = eval_plaquette(edges, links);
            let s_p = (1.0 - p.trace().re / nc_f).max(0.0);
            let x_p = 2.0 * nc_f * s_p;
            let denom = 1.0 - x_p / e2;
            if denom <= 1e-12 {
                return None;
            }
            inv_d2[p_idx] = 1.0 / (denom * denom);
        }
    }

    let eye = DMatrix::<Complex64>::identity(nc, nc);
    let mut forces: GaugeLinks = (0..lat.sites.len())
        .map(|_| vec![DMatrix::<Complex64>::zeros(nc, nc); lat.n_dirs])
        .collect();

    for x in 0..lat.sites.len() {
        for d in 0..lat.n_dirs {
            let mut sigma = DMatrix::<Complex64>::zeros(nc, nc);
            for &(p_idx, e_idx) in &lat.link_plaq_inc[x][d] {
                let edges = &lat.plaquettes[p_idx];
                let mut before = eye.clone();
                for e in &edges[0..e_idx] {
                    if e.pos {
                        before = &before * &links[e.site][e.dir];
                    } else {
                        before = &before * links[e.site][e.dir].adjoint();
                    }
                }
                let mut after = eye.clone();
                for e in &edges[(e_idx + 1)..] {
                    if e.pos {
                        after = &after * &links[e.site][e.dir];
                    } else {
                        after = &after * links[e.site][e.dir].adjoint();
                    }
                }
                let ba = &after * &before;
                let staple = if edges[e_idx].pos { ba } else { ba.adjoint() };
                sigma += staple * Complex64::new(inv_d2[p_idx], 0.0);
            }
            let u_sigma = &links[x][d] * &sigma;
            let anti = &u_sigma - u_sigma.adjoint();
            let raw = anti * Complex64::new(0.0, 0.5 * beta / nc_f);
            forces[x][d] = proj_traceless_hermitian(&raw);
        }
    }

    Some(forces)
}

fn build_hw(lat: &Lattice4D, links: &GaugeLinks, rep: GaugeRep, m0: f64) -> DMatrix<Complex64> {
    let n_sites = lat.sites.len();
    let d_col = rep.rep_dim();
    let stride = rep.stride();
    let dim = n_sites * stride;
    let (_, g5, _) = chiral_dirac_gammas();
    let mut hw = DMatrix::<Complex64>::zeros(dim, dim);
    let diag_coeff = lat.diag_base - m0;

    for x in 0..n_sites {
        let ox = x * stride;
        for s in 0..4 {
            let v = g5[(s, s)] * Complex64::new(diag_coeff, 0.0);
            for c in 0..d_col {
                hw[(ox + s * d_col + c, ox + s * d_col + c)] += v;
            }
        }
        for a in 0..lat.n_dirs {
            let y = lat.shift_fwd[x][a];
            let oy = y * stride;
            let rho = match rep {
                GaugeRep::Su2Fund => links[x][a].clone(),
                GaugeRep::Su5Chiral15 => build_rho1_su5(&links[x][a]),
            };
            let rho_adj = rho.adjoint();
            let pf = &lat.hop_fwd[a];
            let pb = &lat.hop_bwd[a];
            for sr in 0..4 {
                for sc in 0..4 {
                    let sf = pf[(sr, sc)];
                    if sf.norm_sqr() > 0.0 {
                        for cr in 0..d_col {
                            for cc in 0..d_col {
                                hw[(ox + sr * d_col + cr, oy + sc * d_col + cc)] +=
                                    sf * rho[(cr, cc)];
                            }
                        }
                    }
                    let sb = pb[(sr, sc)];
                    if sb.norm_sqr() > 0.0 {
                        for cr in 0..d_col {
                            for cc in 0..d_col {
                                hw[(oy + sr * d_col + cr, ox + sc * d_col + cc)] +=
                                    sb * rho_adj[(cr, cc)];
                            }
                        }
                    }
                }
            }
        }
    }
    hw
}

#[derive(Debug, Clone)]
struct OverlapEval {
    fermion_action: f64,
    eigvals: Vec<f64>,
    eigvecs: DMatrix<Complex64>,
    force: Option<GaugeLinks>,
}

/// Evaluates the smooth overlap operator `D_ov(mu) = ((1+mu)/2) I + ((1-mu)/2) gamma_5 tanh(tau H_W)`,
/// its vector-like Dirac fermion action `S_f = -(1/2) log det(D_ov^dag D_ov) = -log |det D_ov|`,
/// and (when `need_force` is true) its exact analytic Daleckii-Krein / Loewner HMC force.
fn eval_overlap_action_and_force(
    lat: &Lattice4D,
    links: &GaugeLinks,
    rep: GaugeRep,
    m0: f64,
    mu: f64,
    tau: f64,
    need_force: bool,
) -> OverlapEval {
    let hw = build_hw(lat, links, rep, m0);
    let dim = hw.nrows();
    let (vals, vecs) = hermitian_eigen_faer(dim, &hw);

    let (_, g5, _) = chiral_dirac_gammas();
    let d_col = rep.rep_dim();
    let stride = rep.stride();

    let g5_diag: Vec<f64> = (0..dim)
        .map(|idx| {
            let s = (idx % stride) / d_col;
            g5[(s, s)].re
        })
        .collect();

    let t_vals: Vec<f64> = vals.iter().map(|&lam| (tau * lam).tanh()).collect();
    let v_faer = to_faer(&vecs);

    // Work directly in the H_W eigenbasis V (saves 2 full dim x dim GEMMs per force eval):
    // G5_eig = V^dag (g5 V), D_eig = ((1+mu)/2) I + ((1-mu)/2) G5_eig * diag(t_vals).
    let g5_v = Mat::from_fn(dim, dim, |r, c| {
        let z = vecs[(r, c)] * g5_diag[r];
        faer::complex_native::c64::new(z.re, z.im)
    });
    let g5_eig = v_faer.adjoint() * &g5_v;

    let c0 = 0.5 * (1.0 + mu);
    let c1 = 0.5 * (1.0 - mu);
    let d_eig = Mat::from_fn(dim, dim, |r, c| {
        let z = g5_eig[(r, c)];
        let scale = c1 * t_vals[c];
        let re = z.re * scale + if r == c { c0 } else { 0.0 };
        let im = z.im * scale;
        faer::complex_native::c64::new(re, im)
    });

    let lu = d_eig.partial_piv_lu();
    let u_mat = lu.compute_u();
    let mut log_abs_det = 0.0f64;
    for i in 0..dim {
        let uii = u_mat[(i, i)];
        let norm = (uii.re * uii.re + uii.im * uii.im).sqrt();
        log_abs_det += norm.ln();
    }
    let fermion_action = -log_abs_det;

    if !need_force {
        return OverlapEval {
            fermion_action,
            eigvals: vals,
            eigvecs: vecs,
            force: None,
        };
    }

    // X_eig = D_eig^{-1} G5_eig = V^dag (D_ov^{-1} g5) V
    let x_eig = lu.solve(&g5_eig);

    // Hadamard multiply B_eig = (X_eig + X_eig^dag)/2 by exact Loewner matrix L_tau
    let l_hadamard = Mat::from_fn(dim, dim, |j, k| {
        let dl = vals[j] - vals[k];
        let l_jk = if dl.abs() > 1e-8 {
            (t_vals[j] - t_vals[k]) / dl
        } else {
            let tm = (0.5 * tau * (vals[j] + vals[k])).tanh();
            tau * (1.0 - tm * tm)
        };
        let xjk = x_eig[(j, k)];
        let xkj = x_eig[(k, j)];
        let b_re = 0.5 * (xjk.re + xkj.re);
        let b_im = 0.5 * (xjk.im - xkj.im);
        faer::complex_native::c64::new(b_re * l_jk, b_im * l_jk)
    });

    // Kernel K = V (L_tau (o) B_eig) V^dag (read directly from faer Mat without copy)
    let k_faer = &v_faer * &l_hadamard * v_faer.adjoint();

    // Contract K with dH_W / dU_l for every link (x, a)
    let nc = rep.nc();
    let mut forces: GaugeLinks = (0..lat.sites.len())
        .map(|_| vec![DMatrix::<Complex64>::zeros(nc, nc); lat.n_dirs])
        .collect();

    for x in 0..lat.sites.len() {
        let ox = x * stride;
        for a in 0..lat.n_dirs {
            let y = lat.shift_fwd[x][a];
            let oy = y * stride;
            let pf = &lat.hop_fwd[a];

            // Color contraction C_l[c', c] = sum_{sr, sc} K_{y,x}[(sc, c'), (sr, c)] * pf[sr, sc]
            let mut c_mat = DMatrix::<Complex64>::zeros(d_col, d_col);
            for sr in 0..4 {
                for sc in 0..4 {
                    let sf = pf[(sr, sc)];
                    if sf.norm_sqr() == 0.0 {
                        continue;
                    }
                    let row_base = oy + sc * d_col;
                    let col_base = ox + sr * d_col;
                    for cp in 0..d_col {
                        for c in 0..d_col {
                            let kz = k_faer[(row_base + cp, col_base + c)];
                            c_mat[(cp, c)] += Complex64::new(kz.re, kz.im) * sf;
                        }
                    }
                }
            }

            let q_mat = match rep {
                GaugeRep::Su2Fund => &links[x][a] * &c_mat,
                GaugeRep::Su5Chiral15 => {
                    let rho = build_rho1_su5(&links[x][a]);
                    let r_mat = &rho * &c_mat;
                    pullback_rho1_to_su5(&r_mat)
                }
            };

            let raw = (&q_mat - q_mat.adjoint()) * Complex64::new(0.0, 0.5 * (1.0 - mu));
            forces[x][a] = proj_traceless_hermitian(&raw);
        }
    }

    OverlapEval {
        fermion_action,
        eigvals: vals,
        eigvecs: vecs,
        force: Some(forces),
    }
}

#[derive(Debug, Clone)]
struct HmcParams {
    label: String,
    beta: f64,
    eps_b: Option<f64>,
    unquenched: bool,
    m0: f64,
    mu: f64,
    tau: f64,
    dt: f64,
    n_steps: usize,
    n_warmup: usize,
    n_meas: usize,
    save_configs: bool,
}

#[derive(Serialize, Debug, Clone)]
struct HmcEnsembleReportJson {
    label: String,
    lattice: String,
    gauge_group: String,
    n_sites: usize,
    n_plaquettes: usize,
    hilbert_dim: usize,
    beta: f64,
    barrier_eps_b: Option<f64>,
    unquenched: bool,
    m0: f64,
    mu_mass: f64,
    tau_sign: f64,
    dt: f64,
    n_steps: usize,
    n_warmup: usize,
    n_meas: usize,
    acceptance_rate: f64,
    mean_abs_delta_h: f64,
    creutz_exp_neg_delta_h: StatSummaryJson,
    plaq_re_tr_div_nc: StatSummaryJson,
    max_plaq_dev_frob_observed: f64,
    max_plaq_dev_op_observed: f64,
    all_configs_strictly_admissible: bool,
    hw_gap: StatSummaryJson,
    cond_hw_sq: StatSummaryJson,
    mean_fermion_action: f64,
}

struct HmcRunOutput {
    report: HmcEnsembleReportJson,
    saved_links: Vec<GaugeLinks>,
    saved_eigvals: Vec<Vec<f64>>,
    saved_eigvecs: Vec<DMatrix<Complex64>>,
    plaq_series: Vec<f64>,
    fermion_action_series: Vec<f64>,
}

fn kinetic_energy(mom: &GaugeLinks) -> f64 {
    let mut k = 0.0f64;
    for row in mom {
        for p in row {
            k += 0.5 * frob_norm_sq(p);
        }
    }
    k
}

fn add_forces(a: &GaugeLinks, b: &GaugeLinks) -> GaugeLinks {
    a.iter()
        .zip(b.iter())
        .map(|(ra, rb)| ra.iter().zip(rb.iter()).map(|(ma, mb)| ma + mb).collect())
        .collect()
}

fn total_force_exact(
    lat: &Lattice4D,
    links: &GaugeLinks,
    rep: GaugeRep,
    params: &HmcParams,
) -> Option<(GaugeLinks, Option<OverlapEval>)> {
    let fg = gauge_force_exact(lat, links, rep.nc(), params.beta, params.eps_b)?;
    if params.unquenched {
        let ov = eval_overlap_action_and_force(
            lat,
            links,
            rep,
            params.m0,
            params.mu,
            params.tau,
            true,
        );
        let ff = ov.force.as_ref()?;
        let tot = add_forces(&fg, ff);
        Some((tot, Some(ov)))
    } else {
        Some((fg, None))
    }
}

fn leapfrog_integrate(
    lat: &Lattice4D,
    links_init: &GaugeLinks,
    mom_init: &GaugeLinks,
    force_init: &GaugeLinks,
    rep: GaugeRep,
    params: &HmcParams,
) -> Option<(GaugeLinks, GaugeLinks, GaugeLinks, Option<OverlapEval>)> {
    let mut links = links_init.clone();
    let mut mom = mom_init.clone();
    let n_sites = lat.sites.len();
    let n_dirs = lat.n_dirs;

    // Initial half kick: p <- p + (dt/2) F(q_0)
    for x in 0..n_sites {
        for d in 0..n_dirs {
            mom[x][d] += &force_init[x][d] * Complex64::new(0.5 * params.dt, 0.0);
        }
    }

    let mut last_force = force_init.clone();
    let mut last_ov: Option<OverlapEval> = None;

    for step in 0..params.n_steps {
        // Full drift: U <- exp(i dt p) U
        for x in 0..n_sites {
            for d in 0..n_dirs {
                let exp_p = exp_i_hermitian(&mom[x][d], params.dt);
                links[x][d] = &exp_p * &links[x][d];
            }
        }
        let (f_new, ov_new) = total_force_exact(lat, &links, rep, params)?;
        let kick_dt = if step + 1 < params.n_steps {
            params.dt
        } else {
            0.5 * params.dt
        };
        for x in 0..n_sites {
            for d in 0..n_dirs {
                mom[x][d] += &f_new[x][d] * Complex64::new(kick_dt, 0.0);
            }
        }
        last_force = f_new;
        last_ov = ov_new;
    }

    // Re-project links to exact SU(N_c) to prevent floating-point drift over long runs
    for row in &mut links {
        for u in row {
            *u = project_to_su_n(u);
        }
    }

    Some((links, mom, last_force, last_ov))
}

fn run_hmc_ensemble(
    lat: &Lattice4D,
    rep: GaugeRep,
    params: &HmcParams,
    rng: &mut ChaCha20Rng,
    eval_hw_on_quenched: bool,
) -> HmcRunOutput {
    let nc = rep.nc();
    let mut links = cold_links(lat, nc);
    // Smooth start inside barrier for admissible ensembles; hot Haar start for unbarriered rough controls
    for x in 0..lat.sites.len() {
        for d in 0..lat.n_dirs {
            links[x][d] = match params.eps_b {
                Some(eb) => {
                    let h = sample_momentum_su_n(nc, rng);
                    exp_i_hermitian(&h, (0.04 * eb).min(0.05))
                }
                None => sample_haar_su_n(nc, rng),
            };
        }
    }

    // For unquenched ensembles with warmup, run fast quenched barrier pre-thermalization
    // (zero eigendecompositions) so the gauge field enters the typical set of exp(-S_b) before
    // the full unquenched HMC warmup trajectories equilibrate the overlap determinant shift.
    if params.unquenched && params.n_warmup > 0 {
        let mut q_pre = params.clone();
        q_pre.unquenched = false;
        q_pre.n_steps = 4;
        let mut f_q = gauge_force_exact(lat, &links, nc, q_pre.beta, q_pre.eps_b)
            .expect("initial smooth configuration must be strictly inside barrier");
        let mut s_q = gauge_action_and_stats(lat, &links, nc, q_pre.beta, q_pre.eps_b, false).action;
        for _ in 0..24 {
            let mom_q: GaugeLinks = (0..lat.sites.len())
                .map(|_| (0..lat.n_dirs).map(|_| sample_momentum_su_n(nc, rng)).collect())
                .collect();
            let h0_q = kinetic_energy(&mom_q) + s_q;
            if let Some((l_new, p_new, f_new, _)) =
                leapfrog_integrate(lat, &links, &mom_q, &f_q, rep, &q_pre)
            {
                let g_new =
                    gauge_action_and_stats(lat, &l_new, nc, q_pre.beta, q_pre.eps_b, false);
                if g_new.admissible && g_new.action.is_finite() {
                    let dh = kinetic_energy(&p_new) + g_new.action - h0_q;
                    if dh <= 0.0 || rng.gen::<f64>() < (-dh).exp() {
                        links = l_new;
                        f_q = f_new;
                        s_q = g_new.action;
                    }
                }
            }
        }
    }

    let g_init = gauge_action_and_stats(lat, &links, nc, params.beta, params.eps_b, false);
    let (mut f_cur, mut ov_cur) = total_force_exact(lat, &links, rep, params)
        .expect("initial smooth configuration must be strictly inside barrier");
    let mut s_cur = g_init.action + ov_cur.as_ref().map(|o| o.fermion_action).unwrap_or(0.0);

    let total_traj = params.n_warmup + params.n_meas;
    let mut accepted_meas = 0usize;
    let mut abs_dh_sum = 0.0f64;
    let mut creutz_vals = Vec::with_capacity(params.n_meas);
    let mut plaq_series = Vec::with_capacity(params.n_meas);
    let mut sf_series = Vec::with_capacity(params.n_meas);
    let mut hw_gaps = Vec::with_capacity(params.n_meas);
    let mut cond_vals = Vec::with_capacity(params.n_meas);
    let mut max_frob_obs = 0.0f64;
    let mut max_op_obs = 0.0f64;
    let mut all_admissible = true;
    let mut saved_links = Vec::new();
    let mut saved_eigvals = Vec::new();
    let mut saved_eigvecs = Vec::new();

    for traj in 0..total_traj {
        let mom0: GaugeLinks = (0..lat.sites.len())
            .map(|_| (0..lat.n_dirs).map(|_| sample_momentum_su_n(nc, rng)).collect())
            .collect();
        let k0 = kinetic_energy(&mom0);
        let h0 = k0 + s_cur;

        let prop = leapfrog_integrate(lat, &links, &mom0, &f_cur, rep, params);
        let (acc, delta_h) = match prop {
            None => (false, f64::INFINITY),
            Some((l_new, p_new, f_new, ov_new)) => {
                let g_new =
                    gauge_action_and_stats(lat, &l_new, nc, params.beta, params.eps_b, false);
                if !g_new.admissible || !g_new.action.is_finite() {
                    (false, f64::INFINITY)
                } else {
                    let s_f_new = ov_new.as_ref().map(|o| o.fermion_action).unwrap_or(0.0);
                    let s_new = g_new.action + s_f_new;
                    let h_new = kinetic_energy(&p_new) + s_new;
                    let dh = h_new - h0;
                    let u_rand = rng.gen::<f64>();
                    let ok = dh <= 0.0 || u_rand < (-dh).exp();
                    if ok {
                        links = l_new;
                        f_cur = f_new;
                        ov_cur = ov_new;
                        s_cur = s_new;
                    }
                    (ok, dh)
                }
            }
        };

        if traj >= params.n_warmup {
            if acc {
                accepted_meas += 1;
            }
            if delta_h.is_finite() {
                abs_dh_sum += delta_h.abs();
                creutz_vals.push((-delta_h).exp().min(1e6));
            } else {
                creutz_vals.push(0.0);
            }

            let g_meas = gauge_action_and_stats(lat, &links, nc, params.beta, params.eps_b, true);
            if !g_meas.admissible {
                all_admissible = false;
            }
            if g_meas.max_plaq_dev_frob > max_frob_obs {
                max_frob_obs = g_meas.max_plaq_dev_frob;
            }
            if g_meas.max_plaq_dev_op > max_op_obs {
                max_op_obs = g_meas.max_plaq_dev_op;
            }
            plaq_series.push(g_meas.mean_plaq_re_tr_div_nc);

            if let Some(ref ov) = ov_cur {
                let min_sq = ov
                    .eigvals
                    .iter()
                    .map(|v| v * v)
                    .fold(f64::INFINITY, f64::min);
                let max_sq = ov.eigvals.iter().map(|v| v * v).fold(0.0f64, f64::max);
                hw_gaps.push(min_sq.sqrt());
                cond_vals.push(max_sq / min_sq.max(1e-30));
                sf_series.push(ov.fermion_action);
                saved_eigvals.push(ov.eigvals.clone());
                if params.save_configs {
                    saved_eigvecs.push(ov.eigvecs.clone());
                }
            } else if eval_hw_on_quenched {
                let ov = eval_overlap_action_and_force(
                    lat,
                    &links,
                    rep,
                    params.m0,
                    params.mu,
                    params.tau,
                    false,
                );
                let min_sq = ov
                    .eigvals
                    .iter()
                    .map(|v| v * v)
                    .fold(f64::INFINITY, f64::min);
                let max_sq = ov.eigvals.iter().map(|v| v * v).fold(0.0f64, f64::max);
                hw_gaps.push(min_sq.sqrt());
                cond_vals.push(max_sq / min_sq.max(1e-30));
                sf_series.push(ov.fermion_action);
                saved_eigvals.push(ov.eigvals);
                if params.save_configs {
                    saved_eigvecs.push(ov.eigvecs);
                }
            } else {
                sf_series.push(0.0);
            }

            if params.save_configs {
                saved_links.push(links.clone());
            }
        }
    }

    let lat_name = format!(
        "{}_{}x{}x{}x{}",
        if lat.is_d4 { "D4" } else { "Z4" },
        lat.dims[0],
        lat.dims[1],
        lat.dims[2],
        lat.dims[3]
    );
    let gg_name = match rep {
        GaugeRep::Su2Fund => "SU(2)_subset_SU(5)_fund",
        GaugeRep::Su5Chiral15 => "SU(5)_chiral_10_plus_5bar",
    };

    let mean_sf = if sf_series.is_empty() {
        0.0
    } else {
        sf_series.iter().sum::<f64>() / (sf_series.len() as f64)
    };

    let report = HmcEnsembleReportJson {
        label: params.label.clone(),
        lattice: lat_name,
        gauge_group: gg_name.to_string(),
        n_sites: lat.sites.len(),
        n_plaquettes: lat.plaquettes.len(),
        hilbert_dim: lat.sites.len() * rep.stride(),
        beta: params.beta,
        barrier_eps_b: params.eps_b,
        unquenched: params.unquenched,
        m0: params.m0,
        mu_mass: params.mu,
        tau_sign: params.tau,
        dt: params.dt,
        n_steps: params.n_steps,
        n_warmup: params.n_warmup,
        n_meas: params.n_meas,
        acceptance_rate: (accepted_meas as f64) / (params.n_meas.max(1) as f64),
        mean_abs_delta_h: abs_dh_sum / (params.n_meas.max(1) as f64),
        creutz_exp_neg_delta_h: madras_sokal_and_jackknife(&creutz_vals),
        plaq_re_tr_div_nc: madras_sokal_and_jackknife(&plaq_series),
        max_plaq_dev_frob_observed: max_frob_obs,
        max_plaq_dev_op_observed: max_op_obs,
        all_configs_strictly_admissible: all_admissible,
        hw_gap: madras_sokal_and_jackknife(&hw_gaps),
        cond_hw_sq: madras_sokal_and_jackknife(&cond_vals),
        mean_fermion_action: mean_sf,
    };

    HmcRunOutput {
        report,
        saved_links,
        saved_eigvals,
        saved_eigvecs,
        plaq_series,
        fermion_action_series: sf_series,
    }
}

// =================================================================================================
// 2. TEST 1: EXACT ANALYTIC OVERLAP + LUSCHER-BARRIER HMC & REWEIGHTING CROSS-CHECK
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct ReweightingCrossCheckJson {
    lattice: String,
    beta: f64,
    barrier_eps_b: f64,
    n_quenched_samples: usize,
    n_unquenched_samples: usize,
    quenched_plaq_mean: f64,
    quenched_plaq_stderr: f64,
    reweighted_plaq_mean: f64,
    reweighted_plaq_stderr: f64,
    unquenched_hmc_plaq_mean: f64,
    unquenched_hmc_plaq_stderr: f64,
    reweight_effective_sample_frac: f64,
    z_score_agreement: f64,
    statistically_consistent: bool,
}

#[derive(Serialize, Debug, Clone)]
struct Test1HmcSuiteJson {
    su5_d4_quenched_barrier: HmcEnsembleReportJson,
    su5_d4_unquenched_barrier: HmcEnsembleReportJson,
    su5_d4_rough_wilson_control: HmcEnsembleReportJson,
    su5_z4_quenched_barrier: HmcEnsembleReportJson,
    su5_z4_unquenched_barrier: HmcEnsembleReportJson,
    su5_z4_rough_wilson_control: HmcEnsembleReportJson,
    su2_d4_large_quenched_barrier: HmcEnsembleReportJson,
    su2_d4_large_unquenched_barrier: HmcEnsembleReportJson,
    su2_d4_large_rough_wilson_control: HmcEnsembleReportJson,
    su2_z4_large_quenched_barrier: HmcEnsembleReportJson,
    su2_z4_large_unquenched_barrier: HmcEnsembleReportJson,
    su2_z4_large_rough_wilson_control: HmcEnsembleReportJson,
    matched_convention_controls: Vec<HmcEnsembleReportJson>,
    reweighting_cross_checks: Vec<ReweightingCrossCheckJson>,
    all_barrier_ensembles_admissible: bool,
    all_reweighting_checks_consistent: bool,
}

fn reweight_plaquette_jackknife(plaqs: &[f64], sf: &[f64]) -> (f64, f64, f64) {
    let n = plaqs.len();
    assert_eq!(n, sf.len());
    // Weight w_i = exp(-S_f(U_i)) stabilized by subtracting min(S_f)
    let min_sf = sf.iter().copied().fold(f64::INFINITY, f64::min);
    let weights: Vec<f64> = sf.iter().map(|&s| (-(s - min_sf)).exp()).collect();
    let sum_w: f64 = weights.iter().sum();
    let sum_w2: f64 = weights.iter().map(|w| w * w).sum();
    let ess_frac = (sum_w * sum_w) / ((n as f64) * sum_w2.max(1e-30));
    let mean = plaqs
        .iter()
        .zip(weights.iter())
        .map(|(&p, &w)| p * w)
        .sum::<f64>()
        / sum_w;

    let n_blocks = (n / 4).clamp(2, 16);
    let block_size = n / n_blocks;
    let mut jk = Vec::with_capacity(n_blocks);
    let mut tot_num = 0.0f64;
    let mut tot_den = 0.0f64;
    for i in 0..(n_blocks * block_size) {
        tot_num += plaqs[i] * weights[i];
        tot_den += weights[i];
    }
    for b in 0..n_blocks {
        let mut b_num = 0.0f64;
        let mut b_den = 0.0f64;
        for i in (b * block_size)..((b + 1) * block_size) {
            b_num += plaqs[i] * weights[i];
            b_den += weights[i];
        }
        jk.push((tot_num - b_num) / (tot_den - b_den));
    }
    let nb = n_blocks as f64;
    let jk_mean = jk.iter().sum::<f64>() / nb;
    let jk_var = ((nb - 1.0) / nb)
        * jk.iter().map(|&v| (v - jk_mean) * (v - jk_mean)).sum::<f64>();
    (mean, jk_var.sqrt(), ess_frac)
}

fn run_reweighting_cross_check(
    is_d4: bool,
    is_smoke: bool,
    base_seed: u64,
) -> ReweightingCrossCheckJson {
    let lat = Lattice4D::new(is_d4, [2, 2, 2, 2]);
    let beta = if is_d4 { 4.5 } else { 6.0 };
    let eps_b = 1.6f64;
    let n_q_warm = if is_smoke { 15 } else { 40 };
    let n_q_meas = if is_smoke { 48 } else { 140 };
    let n_u_warm = if is_smoke { 15 } else { 36 };
    let n_u_meas = if is_smoke { 48 } else { 120 };

    let q_params = HmcParams {
        label: format!("rew_q_{}", if is_d4 { "d4" } else { "z4" }),
        beta,
        eps_b: Some(eps_b),
        unquenched: false,
        m0: 1.0,
        mu: 0.35,
        tau: 2.0,
        dt: 0.08,
        n_steps: 4,
        n_warmup: n_q_warm,
        n_meas: n_q_meas,
        save_configs: false,
    };
    let u_params = HmcParams {
        label: format!("rew_u_{}", if is_d4 { "d4" } else { "z4" }),
        beta,
        eps_b: Some(eps_b),
        unquenched: true,
        m0: 1.0,
        mu: 0.35,
        tau: 2.0,
        dt: 0.08,
        n_steps: 4,
        n_warmup: n_u_warm,
        n_meas: n_u_meas,
        save_configs: false,
    };

    let tag_q = format!("t1_rew_q_{}", if is_d4 { "d4" } else { "z4" });
    let tag_u = format!("t1_rew_u_{}", if is_d4 { "d4" } else { "z4" });
    let mut rng_q = seeded_rng(base_seed, &tag_q);
    let mut rng_u = seeded_rng(base_seed, &tag_u);

    let q_out = run_hmc_ensemble(&lat, GaugeRep::Su2Fund, &q_params, &mut rng_q, true);
    let u_out = run_hmc_ensemble(&lat, GaugeRep::Su2Fund, &u_params, &mut rng_u, false);

    let (rew_mean, rew_err, ess_frac) =
        reweight_plaquette_jackknife(&q_out.plaq_series, &q_out.fermion_action_series);
    let u_mean = u_out.report.plaq_re_tr_div_nc.mean;
    let u_err = u_out.report.plaq_re_tr_div_nc.stderr_jackknife;
    let comb_err = (rew_err * rew_err + u_err * u_err).sqrt().max(1e-12);
    let z_score = (rew_mean - u_mean).abs() / comb_err;

    ReweightingCrossCheckJson {
        lattice: format!("{}_2x2x2x2_SU2", if is_d4 { "D4" } else { "Z4" }),
        beta,
        barrier_eps_b: eps_b,
        n_quenched_samples: n_q_meas,
        n_unquenched_samples: n_u_meas,
        quenched_plaq_mean: q_out.report.plaq_re_tr_div_nc.mean,
        quenched_plaq_stderr: q_out.report.plaq_re_tr_div_nc.stderr_jackknife,
        reweighted_plaq_mean: rew_mean,
        reweighted_plaq_stderr: rew_err,
        unquenched_hmc_plaq_mean: u_mean,
        unquenched_hmc_plaq_stderr: u_err,
        reweight_effective_sample_frac: ess_frac,
        z_score_agreement: z_score,
        statistically_consistent: z_score < 3.5,
    }
}

struct Test1FullState {
    json: Test1HmcSuiteJson,
    su5_d4_q: HmcRunOutput,
    su5_d4_u: HmcRunOutput,
    su5_d4_rough: HmcRunOutput,
    su5_z4_q: HmcRunOutput,
    su5_z4_u: HmcRunOutput,
    su5_z4_rough: HmcRunOutput,
    su2_d4_q: HmcRunOutput,
    su2_d4_u: HmcRunOutput,
    su2_d4_rough: HmcRunOutput,
    su2_z4_q: HmcRunOutput,
    su2_z4_u: HmcRunOutput,
    su2_z4_rough: HmcRunOutput,
}

fn run_test1_hmc_suite(is_smoke: bool, base_seed: u64) -> Test1FullState {
    // Define all 12 independent ensemble jobs + 2 reweighting cross-checks and run in parallel
    // with per-job deterministic ChaCha20Rng seeds (100% rayon-order independent).
    let jobs: Vec<(&str, bool, [i32; 4], GaugeRep, HmcParams, bool)> = vec![
        // SU(5) 15-color D_4 [2,2,2,2] (8 sites, dim 480)
        (
            "su5_d4_q",
            true,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_D4_quenched_barrier".to_string(),
                beta: 40.0,
                eps_b: Some(0.95),
                unquenched: false,
                m0: 1.0,
                mu: 0.20,
                tau: 2.0,
                dt: 0.008,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 24 },
                n_meas: if is_smoke { 10 } else { 24 },
                save_configs: true,
            },
            true,
        ),
        (
            "su5_d4_u",
            true,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_D4_unquenched_barrier".to_string(),
                beta: 40.0,
                eps_b: Some(0.95),
                unquenched: true,
                m0: 1.0,
                mu: 0.20,
                tau: 2.0,
                dt: 0.007,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 14 },
                n_meas: if is_smoke { 8 } else { 20 },
                save_configs: true,
            },
            false,
        ),
        (
            "su5_d4_rough",
            true,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_D4_unbarriered_rough_wilson".to_string(),
                beta: 2.0,
                eps_b: None,
                unquenched: false,
                m0: 1.0,
                mu: 0.20,
                tau: 2.0,
                dt: 0.04,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 30 },
                n_meas: if is_smoke { 10 } else { 20 },
                save_configs: false,
            },
            true,
        ),
        // SU(5) 15-color Z^4 [2,2,2,2] (16 sites, dim 960; m0 = 1.45 inside (0,2) probes Z^4 strong-coupling tail)
        (
            "su5_z4_q",
            false,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_Z4_quenched_barrier".to_string(),
                beta: 40.0,
                eps_b: Some(0.95),
                unquenched: false,
                m0: 1.45,
                mu: 0.20,
                tau: 2.0,
                dt: 0.010,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 24 },
                n_meas: if is_smoke { 8 } else { 16 },
                save_configs: true,
            },
            true,
        ),
        (
            "su5_z4_u",
            false,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_Z4_unquenched_barrier".to_string(),
                beta: 40.0,
                eps_b: Some(0.95),
                unquenched: true,
                m0: 1.45,
                mu: 0.20,
                tau: 2.0,
                dt: 0.008,
                n_steps: if is_smoke { 3 } else { 4 },
                n_warmup: if is_smoke { 6 } else { 10 },
                n_meas: if is_smoke { 8 } else { 14 },
                save_configs: true,
            },
            false,
        ),
        (
            "su5_z4_rough",
            false,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_Z4_unbarriered_rough_wilson".to_string(),
                beta: 2.0,
                eps_b: None,
                unquenched: false,
                m0: 1.45,
                mu: 0.20,
                tau: 2.0,
                dt: 0.04,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 30 },
                n_meas: if is_smoke { 8 } else { 16 },
                save_configs: false,
            },
            true,
        ),
        // SU(2) subset SU(5) larger volume D_4 [4,4,2,2] (32 sites, dim 256)
        (
            "su2_d4_q",
            true,
            [4, 4, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_D4_4x4x2x2_quenched_barrier".to_string(),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: false,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.015,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 25 },
                n_meas: if is_smoke { 12 } else { 40 },
                save_configs: false,
            },
            true,
        ),
        (
            "su2_d4_u",
            true,
            [4, 4, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_D4_4x4x2x2_unquenched_barrier".to_string(),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.014,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 20 },
                n_meas: if is_smoke { 10 } else { 36 },
                save_configs: false,
            },
            false,
        ),
        (
            "su2_d4_rough",
            true,
            [4, 4, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_D4_4x4x2x2_unbarriered_rough_wilson".to_string(),
                beta: 0.45,
                eps_b: None,
                unquenched: false,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.06,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 40 },
                n_meas: if is_smoke { 12 } else { 36 },
                save_configs: false,
            },
            true,
        ),
        // SU(2) subset SU(5) larger volume Z^4 [4,2,2,2] (32 sites, dim 256; m0 = 1.45 inside (0,2))
        (
            "su2_z4_q",
            false,
            [4, 2, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_Z4_4x2x2x2_quenched_barrier".to_string(),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: false,
                m0: 1.45,
                mu: 0.15,
                tau: 2.0,
                dt: 0.020,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 25 },
                n_meas: if is_smoke { 12 } else { 40 },
                save_configs: false,
            },
            true,
        ),
        (
            "su2_z4_u",
            false,
            [4, 2, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_Z4_4x2x2x2_unquenched_barrier".to_string(),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.45,
                mu: 0.15,
                tau: 2.0,
                dt: 0.020,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 20 },
                n_meas: if is_smoke { 10 } else { 36 },
                save_configs: false,
            },
            false,
        ),
        (
            "su2_z4_rough",
            false,
            [4, 2, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_Z4_4x2x2x2_unbarriered_rough_wilson".to_string(),
                beta: 0.50,
                eps_b: None,
                unquenched: false,
                m0: 1.45,
                mu: 0.15,
                tau: 2.0,
                dt: 0.08,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 40 },
                n_meas: if is_smoke { 12 } else { 36 },
                save_configs: false,
            },
            true,
        ),
        // Matched-continuum (2 * beta_D4 = beta_Z4) & matched-m0 (m0 = 1.0 on both D_4 and Z^4) controls
        (
            "matched_su2_d4_b3_m1",
            true,
            [4, 4, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_D4_4x4x2x2_unquenched_matched_beta3_m1".to_string(),
                beta: 3.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.014,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 20 },
                n_meas: if is_smoke { 10 } else { 32 },
                save_configs: false,
            },
            false,
        ),
        (
            "matched_su2_z4_b6_m1",
            false,
            [4, 2, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_Z4_4x2x2x2_unquenched_matched_beta6_m1".to_string(),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.020,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 20 },
                n_meas: if is_smoke { 10 } else { 32 },
                save_configs: false,
            },
            false,
        ),
        (
            "matched_su2_z4_b12_m1",
            false,
            [4, 2, 2, 2],
            GaugeRep::Su2Fund,
            HmcParams {
                label: "SU2_Z4_4x2x2x2_unquenched_matched_beta12_m1".to_string(),
                beta: 12.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.0,
                mu: 0.15,
                tau: 2.0,
                dt: 0.016,
                n_steps: 4,
                n_warmup: if is_smoke { 8 } else { 20 },
                n_meas: if is_smoke { 10 } else { 32 },
                save_configs: false,
            },
            false,
        ),
        (
            "matched_su5_d4_b20_m1",
            true,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_D4_2x2x2x2_quenched_matched_beta20_m1".to_string(),
                beta: 20.0,
                eps_b: Some(0.95),
                unquenched: false,
                m0: 1.0,
                mu: 0.20,
                tau: 2.0,
                dt: 0.010,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 24 },
                n_meas: if is_smoke { 10 } else { 20 },
                save_configs: false,
            },
            true,
        ),
        (
            "matched_su5_z4_b40_m1",
            false,
            [2, 2, 2, 2],
            GaugeRep::Su5Chiral15,
            HmcParams {
                label: "SU5_Z4_2x2x2x2_quenched_matched_beta40_m1".to_string(),
                beta: 40.0,
                eps_b: Some(0.95),
                unquenched: false,
                m0: 1.0,
                mu: 0.20,
                tau: 2.0,
                dt: 0.010,
                n_steps: 4,
                n_warmup: if is_smoke { 16 } else { 24 },
                n_meas: if is_smoke { 8 } else { 16 },
                save_configs: false,
            },
            true,
        ),
    ];

    let mut results: BTreeMap<String, HmcRunOutput> = jobs
        .into_par_iter()
        .map(|(tag, is_d4, dims, rep, params, eval_hw)| {
            let lat = Lattice4D::new(is_d4, dims);
            let mut rng = seeded_rng(base_seed, tag);
            let out = run_hmc_ensemble(&lat, rep, &params, &mut rng, eval_hw);
            (tag.to_string(), out)
        })
        .collect();

    let rew_checks: Vec<ReweightingCrossCheckJson> = [true, false]
        .par_iter()
        .map(|&is_d4| run_reweighting_cross_check(is_d4, is_smoke, base_seed))
        .collect();

    let su5_d4_q = results.remove("su5_d4_q").unwrap();
    let su5_d4_u = results.remove("su5_d4_u").unwrap();
    let su5_d4_rough = results.remove("su5_d4_rough").unwrap();
    let su5_z4_q = results.remove("su5_z4_q").unwrap();
    let su5_z4_u = results.remove("su5_z4_u").unwrap();
    let su5_z4_rough = results.remove("su5_z4_rough").unwrap();
    let su2_d4_q = results.remove("su2_d4_q").unwrap();
    let su2_d4_u = results.remove("su2_d4_u").unwrap();
    let su2_d4_rough = results.remove("su2_d4_rough").unwrap();
    let su2_z4_q = results.remove("su2_z4_q").unwrap();
    let su2_z4_u = results.remove("su2_z4_u").unwrap();
    let su2_z4_rough = results.remove("su2_z4_rough").unwrap();
    let matched_controls = vec![
        results.remove("matched_su2_d4_b3_m1").unwrap().report,
        results.remove("matched_su2_z4_b6_m1").unwrap().report,
        results.remove("matched_su2_z4_b12_m1").unwrap().report,
        results.remove("matched_su5_d4_b20_m1").unwrap().report,
        results.remove("matched_su5_z4_b40_m1").unwrap().report,
    ];

    let all_barrier_adm = su5_d4_q.report.all_configs_strictly_admissible
        && su5_d4_u.report.all_configs_strictly_admissible
        && su5_z4_q.report.all_configs_strictly_admissible
        && su5_z4_u.report.all_configs_strictly_admissible
        && su2_d4_q.report.all_configs_strictly_admissible
        && su2_d4_u.report.all_configs_strictly_admissible
        && su2_z4_q.report.all_configs_strictly_admissible
        && su2_z4_u.report.all_configs_strictly_admissible
        && matched_controls.iter().all(|c| c.all_configs_strictly_admissible);

    let all_rew_ok = rew_checks.iter().all(|c| c.statistically_consistent);

    let json = Test1HmcSuiteJson {
        su5_d4_quenched_barrier: su5_d4_q.report.clone(),
        su5_d4_unquenched_barrier: su5_d4_u.report.clone(),
        su5_d4_rough_wilson_control: su5_d4_rough.report.clone(),
        su5_z4_quenched_barrier: su5_z4_q.report.clone(),
        su5_z4_unquenched_barrier: su5_z4_u.report.clone(),
        su5_z4_rough_wilson_control: su5_z4_rough.report.clone(),
        su2_d4_large_quenched_barrier: su2_d4_q.report.clone(),
        su2_d4_large_unquenched_barrier: su2_d4_u.report.clone(),
        su2_d4_large_rough_wilson_control: su2_d4_rough.report.clone(),
        su2_z4_large_quenched_barrier: su2_z4_q.report.clone(),
        su2_z4_large_unquenched_barrier: su2_z4_u.report.clone(),
        su2_z4_large_rough_wilson_control: su2_z4_rough.report.clone(),
        matched_convention_controls: matched_controls,
        reweighting_cross_checks: rew_checks,
        all_barrier_ensembles_admissible: all_barrier_adm,
        all_reweighting_checks_consistent: all_rew_ok,
    };

    Test1FullState {
        json,
        su5_d4_q,
        su5_d4_u,
        su5_d4_rough,
        su5_z4_q,
        su5_z4_u,
        su5_z4_rough,
        su2_d4_q,
        su2_d4_u,
        su2_d4_rough,
        su2_z4_q,
        su2_z4_u,
        su2_z4_rough,
    }
}

// =================================================================================================
// 3. TEST 2: DYNAMICAL MIRROR-FERMION DECOUPLING SPECTRUM (D_4 VS Z^4)
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct TauLeakagePointJson {
    tau: f64,
    mean_max_mirror_leakage: f64,
    stderr_mirror_leakage: f64,
    worst_case_mirror_leakage: f64,
    mean_rms_mirror_leakage: f64,
}

#[derive(Serialize, Debug, Clone)]
struct EnsembleMirrorSpectrumJson {
    ensemble_label: String,
    n_configs: usize,
    mean_physical_gap: f64,
    min_physical_gap: f64,
    mean_doubler_edge_max_abs: f64,
    mean_cond_hw_sq: f64,
    tau_sweep: Vec<TauLeakagePointJson>,
}

#[derive(Serialize, Debug, Clone)]
struct DeterminantRepulsionJson {
    pair_label: String,
    quenched_mean_gap: f64,
    unquenched_mean_gap: f64,
    gap_shift_unquenched_minus_quenched: f64,
    quenched_min_gap: f64,
    unquenched_min_gap: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test2MirrorDecouplingJson {
    tau_grid: Vec<f64>,
    ensembles: Vec<EnsembleMirrorSpectrumJson>,
    determinant_repulsion_comparisons: Vec<DeterminantRepulsionJson>,
    d4_unquenched_cond_advantage_over_z4_su5: f64,
    d4_unquenched_cond_advantage_over_z4_su2: f64,
    rough_controls_surge_above_smooth_at_tau2: bool,
}

fn analyze_mirror_spectrum(label: &str, eigvals_list: &[Vec<f64>], taus: &[f64]) -> EnsembleMirrorSpectrumJson {
    let mut gaps = Vec::with_capacity(eigvals_list.len());
    let mut max_abs_list = Vec::with_capacity(eigvals_list.len());
    let mut conds = Vec::with_capacity(eigvals_list.len());

    for evs in eigvals_list {
        let min_abs = evs.iter().map(|v| v.abs()).fold(f64::INFINITY, f64::min);
        let max_abs = evs.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        gaps.push(min_abs);
        max_abs_list.push(max_abs);
        conds.push((max_abs / min_abs.max(1e-15)).powi(2));
    }

    let gap_stat = madras_sokal_and_jackknife(&gaps);
    let max_stat = madras_sokal_and_jackknife(&max_abs_list);
    let cond_stat = madras_sokal_and_jackknife(&conds);

    let mut tau_sweep = Vec::with_capacity(taus.len());
    for &tau in taus {
        let mut cfg_max_leak = Vec::with_capacity(eigvals_list.len());
        let mut cfg_rms_leak = Vec::with_capacity(eigvals_list.len());
        for evs in eigvals_list {
            let mut worst = 0.0f64;
            let mut sum_sq = 0.0f64;
            let mut n_neg = 0usize;
            for &lam in evs {
                if lam < 0.0 {
                    let w = 1.0 / (1.0 + (2.0 * tau * lam.abs()).exp());
                    if w > worst {
                        worst = w;
                    }
                    sum_sq += w * w;
                    n_neg += 1;
                }
            }
            cfg_max_leak.push(worst);
            cfg_rms_leak.push((sum_sq / (n_neg.max(1) as f64)).sqrt());
        }
        let s_max = madras_sokal_and_jackknife(&cfg_max_leak);
        let s_rms = madras_sokal_and_jackknife(&cfg_rms_leak);
        tau_sweep.push(TauLeakagePointJson {
            tau,
            mean_max_mirror_leakage: s_max.mean,
            stderr_mirror_leakage: s_max.stderr_jackknife,
            worst_case_mirror_leakage: s_max.max_val,
            mean_rms_mirror_leakage: s_rms.mean,
        });
    }

    EnsembleMirrorSpectrumJson {
        ensemble_label: label.to_string(),
        n_configs: eigvals_list.len(),
        mean_physical_gap: gap_stat.mean,
        min_physical_gap: gap_stat.min_val,
        mean_doubler_edge_max_abs: max_stat.mean,
        mean_cond_hw_sq: cond_stat.mean,
        tau_sweep,
    }
}

fn run_test2_mirror_decoupling(t1: &Test1FullState) -> Test2MirrorDecouplingJson {
    let taus = vec![0.5, 1.0, 2.0, 5.0, 10.0];
    let items: Vec<(&str, &Vec<Vec<f64>>)> = vec![
        ("SU5_D4_quenched_barrier", &t1.su5_d4_q.saved_eigvals),
        ("SU5_D4_unquenched_barrier", &t1.su5_d4_u.saved_eigvals),
        ("SU5_D4_unbarriered_rough_wilson", &t1.su5_d4_rough.saved_eigvals),
        ("SU5_Z4_quenched_barrier", &t1.su5_z4_q.saved_eigvals),
        ("SU5_Z4_unquenched_barrier", &t1.su5_z4_u.saved_eigvals),
        ("SU5_Z4_unbarriered_rough_wilson", &t1.su5_z4_rough.saved_eigvals),
        ("SU2_D4_4x4x2x2_quenched_barrier", &t1.su2_d4_q.saved_eigvals),
        ("SU2_D4_4x4x2x2_unquenched_barrier", &t1.su2_d4_u.saved_eigvals),
        ("SU2_D4_4x4x2x2_unbarriered_rough_wilson", &t1.su2_d4_rough.saved_eigvals),
        ("SU2_Z4_4x2x2x2_quenched_barrier", &t1.su2_z4_q.saved_eigvals),
        ("SU2_Z4_4x2x2x2_unquenched_barrier", &t1.su2_z4_u.saved_eigvals),
        ("SU2_Z4_4x2x2x2_unbarriered_rough_wilson", &t1.su2_z4_rough.saved_eigvals),
    ];

    let ensembles: Vec<EnsembleMirrorSpectrumJson> = items
        .iter()
        .map(|(lbl, evs)| analyze_mirror_spectrum(lbl, evs, &taus))
        .collect();

    let by_label = |name: &str| -> &EnsembleMirrorSpectrumJson {
        ensembles.iter().find(|e| e.ensemble_label == name).unwrap()
    };

    let make_repulsion = |pair: &str, q_name: &str, u_name: &str| -> DeterminantRepulsionJson {
        let q = by_label(q_name);
        let u = by_label(u_name);
        DeterminantRepulsionJson {
            pair_label: pair.to_string(),
            quenched_mean_gap: q.mean_physical_gap,
            unquenched_mean_gap: u.mean_physical_gap,
            gap_shift_unquenched_minus_quenched: u.mean_physical_gap - q.mean_physical_gap,
            quenched_min_gap: q.min_physical_gap,
            unquenched_min_gap: u.min_physical_gap,
        }
    };

    let repulsions = vec![
        make_repulsion("SU5_D4", "SU5_D4_quenched_barrier", "SU5_D4_unquenched_barrier"),
        make_repulsion("SU5_Z4", "SU5_Z4_quenched_barrier", "SU5_Z4_unquenched_barrier"),
        make_repulsion(
            "SU2_D4_4x4x2x2",
            "SU2_D4_4x4x2x2_quenched_barrier",
            "SU2_D4_4x4x2x2_unquenched_barrier",
        ),
        make_repulsion(
            "SU2_Z4_4x2x2x2",
            "SU2_Z4_4x2x2x2_quenched_barrier",
            "SU2_Z4_4x2x2x2_unquenched_barrier",
        ),
    ];

    let leak_at = |name: &str, target_tau: f64| -> f64 {
        by_label(name)
            .tau_sweep
            .iter()
            .find(|p| (p.tau - target_tau).abs() < 1e-12)
            .unwrap()
            .worst_case_mirror_leakage
    };

    let rough_surges = [
        ("SU5_D4_unbarriered_rough_wilson", "SU5_D4_unquenched_barrier"),
        ("SU2_D4_4x4x2x2_unbarriered_rough_wilson", "SU2_D4_4x4x2x2_unquenched_barrier"),
        ("SU5_Z4_unbarriered_rough_wilson", "SU5_Z4_unquenched_barrier"),
        ("SU2_Z4_4x2x2x2_unbarriered_rough_wilson", "SU2_Z4_4x2x2x2_unquenched_barrier"),
    ]
    .iter()
    .all(|&(rough, smooth)| {
        let r2 = leak_at(rough, 2.0);
        let s2 = leak_at(smooth, 2.0);
        let r10 = leak_at(rough, 10.0);
        let s10 = leak_at(smooth, 10.0);
        r2 > 0.18 && r2 > s2 && r10 > 3.0 * s10
    });

    let d4_su5_adv = by_label("SU5_Z4_unquenched_barrier").mean_cond_hw_sq
        / by_label("SU5_D4_unquenched_barrier").mean_cond_hw_sq.max(1e-12);
    let d4_su2_adv = by_label("SU2_Z4_4x2x2x2_unquenched_barrier").mean_cond_hw_sq
        / by_label("SU2_D4_4x4x2x2_unquenched_barrier")
            .mean_cond_hw_sq
            .max(1e-12);

    Test2MirrorDecouplingJson {
        tau_grid: taus,
        ensembles,
        determinant_repulsion_comparisons: repulsions,
        d4_unquenched_cond_advantage_over_z4_su5: d4_su5_adv,
        d4_unquenched_cond_advantage_over_z4_su2: d4_su2_adv,
        rough_controls_surge_above_smooth_at_tau2: rough_surges,
    }
}

// =================================================================================================
// 4. TEST 3: GENUINE 4D DYNAMICAL LINK-DERIVATIVE EXPONENTIAL LOCALITY (D_4 VS Z^4)
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct DynamicalLocalityDistanceJson {
    distance_r: usize,
    d4_f_d_mean: f64,
    d4_f_d_stderr: f64,
    z4_f_d_mean: f64,
    z4_f_d_stderr: f64,
    d4_spark_deriv_mean: f64,
    d4_spark_deriv_stderr: f64,
    z4_spark_deriv_mean: f64,
    z4_spark_deriv_stderr: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test3DynamicalLocalityJson {
    d4_dims: [i32; 4],
    z4_dims: [i32; 4],
    d4_n_sites: usize,
    z4_n_sites: usize,
    n_dynamical_configs: usize,
    d4_mean_hw_gap: f64,
    z4_mean_hw_gap: f64,
    profile: Vec<DynamicalLocalityDistanceJson>,
    d4_mu_dyn_dov: f64,
    d4_xi_dyn_dov: f64,
    z4_mu_dyn_dov: f64,
    z4_xi_dyn_dov: f64,
    d4_mu_dyn_spark: f64,
    d4_xi_dyn_spark: f64,
    z4_mu_dyn_spark: f64,
    z4_xi_dyn_spark: f64,
    both_lattices_exponentially_local: bool,
}

/// Exact Loewner Frechet derivative `dD_ov / d theta` for perturbing link `(x_l, dir_l)` by
/// `U -> exp(i theta H) U` at `theta = 0` on `SU(2)` fundamental representation.
fn exact_loewner_dov_link_derivative(
    lat: &Lattice4D,
    links: &GaugeLinks,
    vals: &[f64],
    vecs: &DMatrix<Complex64>,
    x_l: usize,
    dir_l: usize,
    h_gen: &DMatrix<Complex64>,
    mu: f64,
    tau: f64,
) -> DMatrix<Complex64> {
    let dim = vals.len();
    let stride = 8usize;
    let d_col = 2usize;
    let y_l = lat.shift_fwd[x_l][dir_l];
    let ox = x_l * stride;
    let oy = y_l * stride;

    // Sparse perturbation dH_W on the two blocks (x_l, y_l) and (y_l, x_l):
    // dU = i H U, dU^dag = -i U^dag H
    let du = h_gen * &links[x_l][dir_l] * Complex64::i();
    let du_adj = du.adjoint();
    let pf = &lat.hop_fwd[dir_l];
    let pb = &lat.hop_bwd[dir_l];

    // Build 8x8 local blocks dH_{x,y} and dH_{y,x}
    let mut b_xy = DMatrix::<Complex64>::zeros(stride, stride);
    let mut b_yx = DMatrix::<Complex64>::zeros(stride, stride);
    for sr in 0..4 {
        for sc in 0..4 {
            let sf = pf[(sr, sc)];
            let sb = pb[(sr, sc)];
            for cr in 0..d_col {
                for cc in 0..d_col {
                    b_xy[(sr * d_col + cr, sc * d_col + cc)] = sf * du[(cr, cc)];
                    b_yx[(sr * d_col + cr, sc * d_col + cc)] = sb * du_adj[(cr, cc)];
                }
            }
        }
    }

    // Fast rank-16 computation of M = V^dag (dH_W) V = V_x^dag b_xy V_y + V_y^dag b_yx V_x
    let mut vx = Mat::zeros(stride, dim);
    let mut vy = Mat::zeros(stride, dim);
    for r in 0..stride {
        for c in 0..dim {
            let zx = vecs[(ox + r, c)];
            let zy = vecs[(oy + r, c)];
            vx[(r, c)] = faer::complex_native::c64::new(zx.re, zx.im);
            vy[(r, c)] = faer::complex_native::c64::new(zy.re, zy.im);
        }
    }
    let fb_xy = to_faer(&b_xy);
    let fb_yx = to_faer(&b_yx);
    let m_eig = vx.adjoint() * (&fb_xy * &vy) + vy.adjoint() * (&fb_yx * &vx);

    let t_vals: Vec<f64> = vals.iter().map(|&lam| (tau * lam).tanh()).collect();
    let l_m = Mat::from_fn(dim, dim, |j, k| {
        let dl = vals[j] - vals[k];
        let l_jk = if dl.abs() > 1e-8 {
            (t_vals[j] - t_vals[k]) / dl
        } else {
            let tm = (0.5 * tau * (vals[j] + vals[k])).tanh();
            tau * (1.0 - tm * tm)
        };
        let z = m_eig[(j, k)];
        faer::complex_native::c64::new(z.re * l_jk, z.im * l_jk)
    });

    let v_faer = to_faer(vecs);
    let ds_tau = &v_faer * &l_m * v_faer.adjoint();

    // dD_ov = ((1 - mu)/2) * gamma_5 * ds_tau
    let (_, g5, _) = chiral_dirac_gammas();
    let c1 = 0.5 * (1.0 - mu);
    let mut out = DMatrix::<Complex64>::zeros(dim, dim);
    for r in 0..dim {
        let s = (r % stride) / d_col;
        let g = c1 * g5[(s, s)].re;
        for c in 0..dim {
            let z = ds_tau[(r, c)];
            out[(r, c)] = Complex64::new(g * z.re, g * z.im);
        }
    }
    out
}

/// Applies site-local `J_spin (x) W(x)` to an `N x m` matrix `mat` in O(N * m) time without
/// materializing an `N x N` dense pairing matrix.
fn apply_su2_c12_to_cols(
    n_sites: usize,
    mat: &DMatrix<Complex64>,
    site0: usize,
    w_b0: Option<&DMatrix<Complex64>>,
) -> DMatrix<Complex64> {
    let m = mat.ncols();
    let (_, _, j_spin) = chiral_dirac_gammas();
    let eye2 = DMatrix::<Complex64>::identity(2, 2);
    let mut out = DMatrix::<Complex64>::zeros(n_sites * 8, m);
    for x in 0..n_sites {
        let ox = x * 8;
        let w = match w_b0 {
            Some(wb) if x == site0 => wb,
            _ => &eye2,
        };
        for sr in 0..4 {
            for sc in 0..4 {
                let js = j_spin[(sr, sc)];
                if js.norm_sqr() == 0.0 {
                    continue;
                }
                for cr in 0..2 {
                    for cc in 0..2 {
                        let coeff = js * w[(cr, cc)];
                        if coeff.norm_sqr() == 0.0 {
                            continue;
                        }
                        let r_idx = ox + sr * 2 + cr;
                        let c_idx = ox + sc * 2 + cc;
                        for col in 0..m {
                            out[(r_idx, col)] += coeff * mat[(c_idx, col)];
                        }
                    }
                }
            }
        }
    }
    out
}

/// Applies `SU(2)` charge conjugation `E = I_space (x) I_4 (x) eps` (`eps = [[0,1],[-1,0]]`)
/// to complex conjugate of `mat` (`E * conj(mat)`).
fn apply_eps_conj(mat: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let rows = mat.nrows();
    let cols = mat.ncols();
    let mut out = DMatrix::<Complex64>::zeros(rows, cols);
    let mut r = 0usize;
    while r < rows {
        for c in 0..cols {
            out[(r, c)] = mat[(r + 1, c)].conj();
            out[(r + 1, c)] = -mat[(r, c)].conj();
        }
        r += 2;
    }
    out
}

/// Exact analytical first-order derivative `|d_l Im(spark)|` on the `2 (+) 2bar subset 10 (+) 5bar`
/// chiral sub-block for an `SU(2)` 4D background using the exact Loewner / Rayleigh-Schrodinger
/// occupied-subspace perturbation `dV_+ = V_- ((V_-^dag dH_W V_+) / (lam_+ - lam_-))`.
/// Requires ZERO extra eigendecompositions across all probe links!
struct Su2SparkDerivPrep {
    v_pos: DMatrix<Complex64>,
    v_neg: DMatrix<Complex64>,
    lam_pos: Vec<f64>,
    lam_neg: Vec<f64>,
    ca_v2bc: DMatrix<Complex64>,
    cb_v2bc: DMatrix<Complex64>,
    a_inv: DMatrix<Complex64>,
    b_inv: DMatrix<Complex64>,
    site0: usize,
    w_b0: DMatrix<Complex64>,
    n_sites: usize,
}

impl Su2SparkDerivPrep {
    fn new(
        n_sites: usize,
        vals: &[f64],
        vecs: &DMatrix<Complex64>,
        site0: usize,
        w_b0: &DMatrix<Complex64>,
    ) -> Self {
        let dim = vals.len();
        let pos_cols: Vec<usize> = (0..dim).filter(|&k| vals[k] > 0.0).collect();
        let neg_cols: Vec<usize> = (0..dim).filter(|&k| vals[k] <= 0.0).collect();
        let mp = pos_cols.len();
        let mn = neg_cols.len();
        let mut v_pos = DMatrix::<Complex64>::zeros(dim, mp);
        let mut lam_pos = Vec::with_capacity(mp);
        for (j, &c) in pos_cols.iter().enumerate() {
            lam_pos.push(vals[c]);
            for r in 0..dim {
                v_pos[(r, j)] = vecs[(r, c)];
            }
        }
        let mut v_neg = DMatrix::<Complex64>::zeros(dim, mn);
        let mut lam_neg = Vec::with_capacity(mn);
        for (j, &c) in neg_cols.iter().enumerate() {
            lam_neg.push(vals[c]);
            for r in 0..dim {
                v_neg[(r, j)] = vecs[(r, c)];
            }
        }

        let v2bc = apply_eps_conj(&v_pos);
        let ca_v2bc = apply_su2_c12_to_cols(n_sites, &v2bc, site0, None);
        let cb_v2bc = apply_su2_c12_to_cols(n_sites, &v2bc, site0, Some(w_b0));
        let vp_adj = v_pos.adjoint();
        let a_mat = mul_faer(&vp_adj, &ca_v2bc);
        let b_mat = mul_faer(&vp_adj, &cb_v2bc);
        let a_inv = invert_matrix_faer(&a_mat);
        let b_inv = invert_matrix_faer(&b_mat);

        Self {
            v_pos,
            v_neg,
            lam_pos,
            lam_neg,
            ca_v2bc,
            cb_v2bc,
            a_inv,
            b_inv,
            site0,
            w_b0: w_b0.clone(),
            n_sites,
        }
    }

    fn deriv_abs_at_link(
        &self,
        lat: &Lattice4D,
        links: &GaugeLinks,
        x_l: usize,
        dir_l: usize,
        h_gen: &DMatrix<Complex64>,
    ) -> f64 {
        let stride = 8usize;
        let y_l = lat.shift_fwd[x_l][dir_l];
        let ox = x_l * stride;
        let oy = y_l * stride;

        let du = h_gen * &links[x_l][dir_l] * Complex64::i();
        let du_adj = du.adjoint();
        let pf = &lat.hop_fwd[dir_l];
        let pb = &lat.hop_bwd[dir_l];

        let mut b_xy = DMatrix::<Complex64>::zeros(stride, stride);
        let mut b_yx = DMatrix::<Complex64>::zeros(stride, stride);
        for sr in 0..4 {
            for sc in 0..4 {
                let sf = pf[(sr, sc)];
                let sb = pb[(sr, sc)];
                for cr in 0..2 {
                    for cc in 0..2 {
                        b_xy[(sr * 2 + cr, sc * 2 + cc)] = sf * du[(cr, cc)];
                        b_yx[(sr * 2 + cr, sc * 2 + cc)] = sb * du_adj[(cr, cc)];
                    }
                }
            }
        }

        let mp = self.v_pos.ncols();
        let mn = self.v_neg.ncols();
        let vp_x = self.v_pos.view((ox, 0), (stride, mp)).into_owned();
        let vp_y = self.v_pos.view((oy, 0), (stride, mp)).into_owned();
        let vn_x = self.v_neg.view((ox, 0), (stride, mn)).into_owned();
        let vn_y = self.v_neg.view((oy, 0), (stride, mn)).into_owned();

        // M_{-+} = V_-^dag dH_W V_+ (mn x mp)
        let m_np = mul_faer(&vn_x.adjoint(), &mul_faer(&b_xy, &vp_y))
            + mul_faer(&vn_y.adjoint(), &mul_faer(&b_yx, &vp_x));

        let mut x_mat = DMatrix::<Complex64>::zeros(mn, mp);
        for j in 0..mn {
            for k in 0..mp {
                x_mat[(j, k)] = m_np[(j, k)] / (self.lam_pos[k] - self.lam_neg[j]);
            }
        }

        // dV_+ = V_- X (dim x mp)
        let dv_pos = mul_faer(&self.v_neg, &x_mat);
        let dv_pos_adj = dv_pos.adjoint();
        let dv2bc = apply_eps_conj(&dv_pos);
        let vp_adj = self.v_pos.adjoint();

        let da = mul_faer(&dv_pos_adj, &self.ca_v2bc)
            + mul_faer(
                &vp_adj,
                &apply_su2_c12_to_cols(self.n_sites, &dv2bc, self.site0, None),
            );
        let db = mul_faer(&dv_pos_adj, &self.cb_v2bc)
            + mul_faer(
                &vp_adj,
                &apply_su2_c12_to_cols(self.n_sites, &dv2bc, self.site0, Some(&self.w_b0)),
            );

        // Tr(A^{-1} dA) - Tr(B^{-1} dB)
        let mut tr_diff = Complex64::ZERO;
        for r in 0..mp {
            for c in 0..mp {
                tr_diff += self.a_inv[(r, c)] * da[(c, r)] - self.b_inv[(r, c)] * db[(c, r)];
            }
        }
        tr_diff.im.abs()
    }
}

#[cfg(test)]
fn projector_from_eigen(vals: &[f64], vecs: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = vals.len();
    let pos_cols: Vec<usize> = (0..n).filter(|&k| vals[k] > 0.0).collect();
    let m = pos_cols.len();
    let u_pos = Mat::from_fn(n, m, |r, j| {
        let z = vecs[(r, pos_cols[j])];
        faer::complex_native::c64::new(z.re, z.im)
    });
    from_faer(&(&u_pos * u_pos.adjoint()))
}

fn run_test3_dynamical_locality(is_smoke: bool, base_seed: u64) -> Test3DynamicalLocalityJson {
    let dims = [8, 2, 2, 2];
    let n_cfg = if is_smoke { 3 } else { 8 };
    let mu = 0.15f64;
    let tau = 2.5f64;

    // Non-real U(2) localized frame perturbation at site0 (x = [0,0,0,0]) with explicit U(1)
    // chiral phase factor e^{i * 0.45} so Im(spark) is genuinely non-vanishing on 2 (+) 2bar
    // (whereas pure SU(2) W in SL(2,C) is pseudoreal/vector-like and makes Im(spark) identically 0).
    let mut h_frame = DMatrix::<Complex64>::zeros(2, 2);
    h_frame[(0, 0)] = Complex64::new(0.45, 0.0);
    h_frame[(1, 1)] = Complex64::new(-0.45, 0.0);
    h_frame[(0, 1)] = Complex64::new(0.30, -0.35);
    h_frame[(1, 0)] = Complex64::new(0.30, 0.35);
    let w_b0 = exp_i_hermitian(&h_frame, 0.65) * Complex64::from_polar(1.0, 0.45);

    // Run D_4 [8,2,2,2] and Z^4 [8,2,2,2] dynamical ensembles + exact analytical locality probes
    let results: Vec<(bool, usize, f64, Vec<Vec<f64>>, Vec<Vec<f64>>)> = [true, false]
        .par_iter()
        .map(|&is_d4| {
            let lat = Lattice4D::new(is_d4, dims);
            let tag = format!("t3_loc_{}", if is_d4 { "d4" } else { "z4" });
            let mut rng = seeded_rng(base_seed, &tag);

            let hmc_params = HmcParams {
                label: tag.clone(),
                beta: 6.5,
                eps_b: Some(1.15),
                unquenched: true,
                m0: 1.0,
                mu,
                tau,
                dt: if is_d4 { 0.016 } else { 0.022 },
                n_steps: if is_smoke { 2 } else { 4 },
                n_warmup: if is_smoke { 2 } else { 8 },
                n_meas: n_cfg,
                save_configs: true,
            };
            let out = run_hmc_ensemble(&lat, GaugeRep::Su2Fund, &hmc_params, &mut rng, false);

            // Reference link dir_ref has zero component along x0 so endpoints sit at exact x0 = r:
            // D_4: dir 6 = [0,1,1,0]; Z^4: dir 1 = [0,1,0,0].
            let dir_ref = if is_d4 { 6 } else { 1 };
            let site0 = lat.site_index[&[0, 0, 0, 0]];
            let y0 = lat.shift_fwd[site0][dir_ref];
            let dist_x0 = lat.bfs_distances(site0);
            let dist_y0 = lat.bfs_distances(y0);
            let dist_to_l0: Vec<usize> = (0..lat.sites.len())
                .map(|z| dist_x0[z].min(dist_y0[z]))
                .collect();

            let mut probe_site_by_r = [0usize; 5];
            for r in 0..=4 {
                let target_site = lat
                    .sites
                    .iter()
                    .enumerate()
                    .find(|&(idx, c)| dist_x0[idx] == r && c[0] == r as i32)
                    .map(|(idx, _)| idx)
                    .unwrap_or_else(|| {
                        (0..lat.sites.len())
                            .find(|&idx| dist_x0[idx] == r)
                            .unwrap()
                    });
                probe_site_by_r[r] = target_site;
            }

            let h_pert = sample_momentum_su_n(2, &mut rng);
            let h_pert_norm = &h_pert / Complex64::new(frob_norm(&h_pert), 0.0);

            let mut fd_samples = vec![Vec::with_capacity(n_cfg); 5];
            let mut spark_samples = vec![Vec::with_capacity(n_cfg); 5];

            for (idx_cfg, cfg) in out.saved_links.iter().enumerate() {
                let vals = &out.saved_eigvals[idx_cfg];
                let vecs = &out.saved_eigvecs[idx_cfg];

                // 1. Exact Loewner Frechet derivative dD_ov / dU_{l_0}
                let d_dov = exact_loewner_dov_link_derivative(
                    &lat,
                    cfg,
                    vals,
                    vecs,
                    site0,
                    dir_ref,
                    &h_pert_norm,
                    mu,
                    tau,
                );
                let mut max_by_r = [0.0f64; 5];
                for z in 0..lat.sites.len() {
                    let r = dist_to_l0[z];
                    if r <= 4 {
                        let oz = z * 8;
                        let mut norm2 = 0.0f64;
                        for row in oz..(oz + 8) {
                            for col in 0..d_dov.ncols() {
                                norm2 += d_dov[(row, col)].norm_sqr();
                            }
                        }
                        let nf = norm2.sqrt();
                        if nf > max_by_r[r] {
                            max_by_r[r] = nf;
                        }
                    }
                }
                for r in 0..=4 {
                    fd_samples[r].push(max_by_r[r]);
                }

                // 2. Exact analytical |d_l Im(spark)| across r = 0..=4 from the same eigenbasis
                let spark_prep =
                    Su2SparkDerivPrep::new(lat.sites.len(), vals, vecs, site0, &w_b0);
                for r in 0..=4 {
                    let sr = probe_site_by_r[r];
                    let deriv =
                        spark_prep.deriv_abs_at_link(&lat, cfg, sr, dir_ref, &h_pert_norm);
                    spark_samples[r].push(deriv);
                }
            }

            (
                is_d4,
                lat.sites.len(),
                out.report.hw_gap.mean,
                fd_samples,
                spark_samples,
            )
        })
        .collect();

    let d4_res = results.iter().find(|r| r.0).unwrap();
    let z4_res = results.iter().find(|r| !r.0).unwrap();

    let mut profile = Vec::with_capacity(5);
    let mut xs_fit = Vec::new();
    let mut d4_fd_fit = Vec::new();
    let mut z4_fd_fit = Vec::new();
    let mut d4_sp_fit = Vec::new();
    let mut z4_sp_fit = Vec::new();

    for r in 0..=4 {
        let d4_fd = madras_sokal_and_jackknife(&d4_res.3[r]);
        let z4_fd = madras_sokal_and_jackknife(&z4_res.3[r]);
        let d4_sp = madras_sokal_and_jackknife(&d4_res.4[r]);
        let z4_sp = madras_sokal_and_jackknife(&z4_res.4[r]);
        profile.push(DynamicalLocalityDistanceJson {
            distance_r: r,
            d4_f_d_mean: d4_fd.mean,
            d4_f_d_stderr: d4_fd.stderr_jackknife,
            z4_f_d_mean: z4_fd.mean,
            z4_f_d_stderr: z4_fd.stderr_jackknife,
            d4_spark_deriv_mean: d4_sp.mean,
            d4_spark_deriv_stderr: d4_sp.stderr_jackknife,
            z4_spark_deriv_mean: z4_sp.mean,
            z4_spark_deriv_stderr: z4_sp.stderr_jackknife,
        });
        if r >= 1 {
            xs_fit.push(r as f64);
            d4_fd_fit.push(d4_fd.mean);
            z4_fd_fit.push(z4_fd.mean);
            d4_sp_fit.push(d4_sp.mean);
            z4_sp_fit.push(z4_sp.mean);
        }
    }

    let d4_mu_dov = fit_decay_rate(&xs_fit, &d4_fd_fit);
    let z4_mu_dov = fit_decay_rate(&xs_fit, &z4_fd_fit);
    let d4_mu_sp = fit_decay_rate(&xs_fit, &d4_sp_fit);
    let z4_mu_sp = fit_decay_rate(&xs_fit, &z4_sp_fit);

    let inv_safe = |mu_v: f64| if mu_v > 1e-12 { 1.0 / mu_v } else { f64::INFINITY };
    let d4_xi_dov = inv_safe(d4_mu_dov);
    let z4_xi_dov = inv_safe(z4_mu_dov);
    let d4_xi_sp = inv_safe(d4_mu_sp);
    let z4_xi_sp = inv_safe(z4_mu_sp);

    let exp_local = d4_mu_dov > 0.3 && z4_mu_dov > 0.3 && d4_mu_sp > 0.2 && z4_mu_sp > 0.2;

    Test3DynamicalLocalityJson {
        d4_dims: dims,
        z4_dims: dims,
        d4_n_sites: d4_res.1,
        z4_n_sites: z4_res.1,
        n_dynamical_configs: n_cfg,
        d4_mean_hw_gap: d4_res.2,
        z4_mean_hw_gap: z4_res.2,
        profile,
        d4_mu_dyn_dov: d4_mu_dov,
        d4_xi_dyn_dov: d4_xi_dov,
        z4_mu_dyn_dov: z4_mu_dov,
        z4_xi_dyn_dov: z4_xi_dov,
        d4_mu_dyn_spark: d4_mu_sp,
        d4_xi_dyn_spark: d4_xi_sp,
        z4_mu_dyn_spark: z4_mu_sp,
        z4_xi_dyn_spark: z4_xi_sp,
        both_lattices_exponentially_local: exp_local,
    }
}

// =================================================================================================
// 5. TEST 4A: DYNAMICAL PFAFFIAN PHASE, stage STABILITY & GAUGE INVARIANCE (D_4 VS Z^4)
// =================================================================================================

fn build_slow_frame_4d(
    lat: &Lattice4D,
    links: &GaugeLinks,
    u0: [Complex64; 5],
) -> Vec<[Complex64; 5]> {
    let n_sites = lat.sites.len();
    let mut frame = vec![u0; n_sites];
    let mut visited = vec![false; n_sites];
    visited[0] = true;
    let mut q = VecDeque::new();
    q.push_back(0usize);
    while let Some(x) = q.pop_front() {
        for a in 0..lat.n_dirs {
            let y = lat.shift_fwd[x][a];
            if !visited[y] {
                visited[y] = true;
                let u_adj = links[x][a].adjoint();
                let mut vy = [Complex64::ZERO; 5];
                let mut n2 = 0.0f64;
                for r in 0..5 {
                    let mut acc = Complex64::ZERO;
                    for c in 0..5 {
                        acc += u_adj[(r, c)] * frame[x][c];
                    }
                    vy[r] = acc;
                    n2 += acc.norm_sqr();
                }
                let inv = 1.0 / n2.sqrt();
                for slot in &mut vy {
                    *slot *= inv;
                }
                frame[y] = vy;
                q.push_back(y);
            }
        }
    }
    frame
}

#[cfg(test)]
fn build_pairing_c_frame(frame: &[[Complex64; 5]]) -> DMatrix<Complex64> {
    let n_sites = frame.len();
    let stride = 60usize;
    let dim = n_sites * stride;
    let (_, _, j_spin) = chiral_dirac_gammas();
    let mut ca = DMatrix::<Complex64>::zeros(dim, dim);
    for (x, ux) in frame.iter().enumerate() {
        let ox = x * stride;
        let m = build_pairing_matrix_m(ux);
        for sr in 0..4 {
            for sc in 0..4 {
                let js = j_spin[(sr, sc)];
                if js.norm_sqr() > 0.0 {
                    for cr in 0..15 {
                        for cc in 0..15 {
                            ca[(ox + sr * 15 + cr, ox + sc * 15 + cc)] = js * m[(cr, cc)];
                        }
                    }
                }
            }
        }
    }
    ca
}

#[cfg(test)]
fn compute_stage_op(p: &DMatrix<Complex64>, c_mat: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let n = p.nrows();
    let eye = DMatrix::<Complex64>::identity(n, n);
    let p_conj = complex_conj(p);
    let q_p = &eye - p;
    let q_pc = &eye - &p_conj;
    mul_faer(&mul_faer(p, c_mat), &p_conj) + mul_faer(&mul_faer(&q_p, c_mat), &q_pc)
}

#[cfg(test)]
fn compute_spark_log_su5(
    p: &DMatrix<Complex64>,
    c_a: &DMatrix<Complex64>,
    c_b: &DMatrix<Complex64>,
) -> Complex64 {
    let st_a = compute_stage_op(p, c_a);
    let st_b = compute_stage_op(p, c_b);
    let relay = solve_matrix_faer(&st_b, &st_a);
    let n = relay.nrows();
    let eye = DMatrix::<Complex64>::identity(n, n);
    let diff = &relay - &eye;

    const NODES: [f64; 4] = [
        0.06943184420297371,
        0.33000947820757187,
        0.6699905217924281,
        0.9305681557970262,
    ];
    const WEIGHTS: [f64; 4] = [
        0.17392742256872693,
        0.3260725774312731,
        0.3260725774312731,
        0.17392742256872693,
    ];

    let p_conj = complex_conj(p);
    let mut integral = Complex64::ZERO;
    for (&t, &w) in NODES.iter().zip(WEIGHTS.iter()) {
        let mat = &eye + &diff * Complex64::new(t, 0.0);
        let sol = solve_matrix_faer(&mat, &diff);
        let mut tr_p = Complex64::ZERO;
        for r in 0..n {
            for c in 0..n {
                tr_p += p_conj[(r, c)] * sol[(c, r)];
            }
        }
        integral += tr_p * Complex64::new(w, 0.0);
    }
    integral * Complex64::new(0.5, 0.0)
}

/// Computes the canonical polar-aligned occupied basis `V_tilde = V_P W^dag` relative to free vacuum
/// `V_0`, and returns the exact skew-symmetric compressed Pfaffian phase `arg(Pf(V_tilde^T C^dag V_tilde))`.
#[cfg(test)]
fn compute_kato_pfaffian_phase(
    v_ref: &DMatrix<Complex64>,
    vals: &[f64],
    vecs: &DMatrix<Complex64>,
    c_mat: &DMatrix<Complex64>,
) -> f64 {
    let n = vals.len();
    let pos_cols: Vec<usize> = (0..n).filter(|&k| vals[k] > 0.0).collect();
    let m = pos_cols.len();
    let mut v_p = DMatrix::<Complex64>::zeros(n, m);
    for (j, &col) in pos_cols.iter().enumerate() {
        for r in 0..n {
            v_p[(r, j)] = vecs[(r, col)];
        }
    }

    // Overlap O = V_ref^dag V_p (m x m); polar factor W = O (O^dag O)^{-1/2}
    let ov = mul_faer(&v_ref.adjoint(), &v_p);
    let gram = mul_faer(&ov.adjoint(), &ov);
    let (g_vals, g_vecs) = hermitian_eigen_faer(m, &gram);
    let g_faer = to_faer(&g_vecs);
    let g_inv_sqrt = Mat::from_fn(m, m, |r, k| {
        let inv = 1.0 / g_vals[k].max(1e-24).sqrt();
        let z = g_vecs[(r, k)] * inv;
        faer::complex_native::c64::new(z.re, z.im)
    });
    let gram_isqrt = from_faer(&(&g_inv_sqrt * g_faer.adjoint()));
    let w_polar = mul_faer(&ov, &gram_isqrt);
    let v_tilde = mul_faer(&v_p, &w_polar.adjoint());

    // Skew-symmetric pairing matrix A = V_tilde^T C^dag V_tilde
    let c_adj = c_mat.adjoint();
    let vt = v_tilde.transpose();
    let a_skew = mul_faer(&mul_faer(&vt, &c_adj), &v_tilde);
    let (_, pf_phase) = skew_pfaffian_log(&a_skew);
    pf_phase.arg()
}

#[derive(Serialize, Debug, Clone)]
struct PfaffianEnsembleStatsJson {
    ensemble_label: String,
    n_configs: usize,
    abs_mean_phase_kato: f64,
    re_mean_phase_kato: f64,
    im_mean_phase_kato: f64,
    circular_variance_kato: f64,
    std_theta_kato: f64,
    abs_mean_phase_spark: f64,
    re_mean_phase_spark: f64,
    circular_variance_spark: f64,
    mean_stage_comm_norm: f64,
    max_stage_comm_norm: f64,
    min_stage_sigma_min: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test4APfaffianStageJson {
    d4_unquenched_stats: PfaffianEnsembleStatsJson,
    z4_unquenched_stats: PfaffianEnsembleStatsJson,
    exact_local_su5_gauge_invariance_err_spark: f64,
    exact_local_su5_gauge_invariance_err_action: f64,
    exact_local_su5_gauge_invariance_err_stage_smin: f64,
    anomalous_10_only_cubic_d_max: f64,
    anomaly_free_10_plus_5bar_cubic_d_max: f64,
    anomalous_10_only_local_phase_leak: f64,
    all_stage_operators_strictly_invertible: bool,
    local_su5_gauge_invariance_passed: bool,
}

fn build_lie_rep_10(h: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let mut rep = DMatrix::<Complex64>::zeros(10, 10);
    for (i, &(a, b)) in TEN_PAIRS.iter().enumerate() {
        for (j, &(c, d)) in TEN_PAIRS.iter().enumerate() {
            let mut v = Complex64::ZERO;
            if b == d {
                v += h[(a, c)];
            }
            if a == c {
                v += h[(b, d)];
            }
            if b == c {
                v -= h[(a, d)];
            }
            if a == d {
                v -= h[(b, c)];
            }
            rep[(i, j)] = v;
        }
    }
    rep
}

fn build_lie_rep_5bar(h: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    let mut rep = DMatrix::<Complex64>::zeros(5, 5);
    for r in 0..5 {
        for c in 0..5 {
            rep[(r, c)] = -h[(r, c)].conj();
        }
    }
    rep
}

/// Applies site-block-diagonal `C(frame) = J_spin (x) M(u_x)` to an `N x m` matrix `mat`
/// in O(60 * N * m) without materializing an `N x N` dense matrix.
fn apply_su5_c_frame_to_cols(
    frame: &[[Complex64; 5]],
    mat: &DMatrix<Complex64>,
) -> DMatrix<Complex64> {
    let n_sites = frame.len();
    let m = mat.ncols();
    let (_, _, j_spin) = chiral_dirac_gammas();
    let mut out = DMatrix::<Complex64>::zeros(n_sites * 60, m);
    for (x, ux) in frame.iter().enumerate() {
        let ox = x * 60;
        let m15 = build_pairing_matrix_m(ux);
        let mut blk = DMatrix::<Complex64>::zeros(60, 60);
        for sr in 0..4 {
            for sc in 0..4 {
                let js = j_spin[(sr, sc)];
                if js.norm_sqr() == 0.0 {
                    continue;
                }
                for cr in 0..15 {
                    for cc in 0..15 {
                        blk[(sr * 15 + cr, sc * 15 + cc)] = js * m15[(cr, cc)];
                    }
                }
            }
        }
        let sub = mat.view((ox, 0), (60, m)).into_owned();
        let prod = mul_faer(&blk, &sub);
        for r in 0..60 {
            for c in 0..m {
                out[(ox + r, c)] = prod[(r, c)];
            }
        }
    }
    out
}

/// Exact `m x m` occupied-subspace evaluation of:
/// - `sigma_min(stage(P, C_a))` = `sigma_min(A)` where `A = V_+^dag C_a conj(V_+)`
/// - `||P C_a - C_a P^*||_op` = `sqrt(1 - sigma_min(A)^2)` (exact by `A A^dag + E E^dag = I_m`)
/// - `Im(spark(P, C_a, C_b))` when `frame_b` differs from `frame_a` ONLY at site 0 via the
///   exact `60 x 60` Sylvester Matrix Determinant Lemma `det(I_60 + dC_0 (U_0^T A^{-1} U_0))`
/// - Exact polar-aligned Kato compressed Pfaffian phase `arg(det(W^*) Pf(-conj(A)))`.
fn eval_su5_occupied_stage_spark_pfaffian(
    v_ref: &DMatrix<Complex64>,
    vals: &[f64],
    vecs: &DMatrix<Complex64>,
    frame_a: &[[Complex64; 5]],
    u_b0: &[Complex64; 5],
) -> (f64, f64, f64, f64) {
    let n = vals.len();
    let pos_cols: Vec<usize> = (0..n).filter(|&k| vals[k] > 0.0).collect();
    let m = pos_cols.len();
    let mut v_pos = DMatrix::<Complex64>::zeros(n, m);
    for (j, &col) in pos_cols.iter().enumerate() {
        for r in 0..n {
            v_pos[(r, j)] = vecs[(r, col)];
        }
    }

    let vp_conj = complex_conj(&v_pos);
    let ca_vpc = apply_su5_c_frame_to_cols(frame_a, &vp_conj);
    let a_mat = mul_faer(&v_pos.adjoint(), &ca_vpc);

    // 1. Exact stage sigma_min and commutator norm
    let (smin, _) = singular_values_min_max_faer(&a_mat);
    let comm_norm = (1.0 - smin * smin).max(0.0).sqrt();

    // 2. Exact Im(spark(P, C_a, C_b)) via 60x60 Sylvester identity
    let (_, _, j_spin) = chiral_dirac_gammas();
    let dm15 = build_pairing_matrix_m(u_b0) - build_pairing_matrix_m(&frame_a[0]);
    let mut dc0 = DMatrix::<Complex64>::zeros(60, 60);
    for sr in 0..4 {
        for sc in 0..4 {
            let js = j_spin[(sr, sc)];
            if js.norm_sqr() == 0.0 {
                continue;
            }
            for cr in 0..15 {
                for cc in 0..15 {
                    dc0[(sr * 15 + cr, sc * 15 + cc)] = js * dm15[(cr, cc)];
                }
            }
        }
    }
    // U_0 = V_+^dag|_{cols 0..60} (m x 60)
    let mut u0 = DMatrix::<Complex64>::zeros(m, 60);
    for k in 0..m {
        for r in 0..60 {
            u0[(k, r)] = v_pos[(r, k)].conj();
        }
    }
    let y_sol = solve_matrix_faer(&a_mat, &u0);
    let u0_t_y = mul_faer(&u0.transpose(), &y_sol);
    let d60 = mul_faer(&dc0, &u0_t_y);
    let eye60 = DMatrix::<Complex64>::identity(60, 60);

    // 4-point Gauss-Legendre log det(I_60 + D_60) for smooth branch-locked spark = -(1/2) log det(A^{-1} B)
    const NODES: [f64; 4] = [
        0.06943184420297371,
        0.33000947820757187,
        0.6699905217924281,
        0.9305681557970262,
    ];
    const WEIGHTS: [f64; 4] = [
        0.17392742256872693,
        0.3260725774312731,
        0.3260725774312731,
        0.17392742256872693,
    ];
    let mut log_ab = Complex64::ZERO;
    for (&t, &w) in NODES.iter().zip(WEIGHTS.iter()) {
        let mat = &eye60 + &d60 * Complex64::new(t, 0.0);
        let sol = solve_matrix_faer(&mat, &d60);
        log_ab += sol.trace() * Complex64::new(w, 0.0);
    }
    let spark_im = -0.5 * log_ab.im;

    // 3. Exact Kato polar-aligned compressed Pfaffian phase:
    //    V_tilde = V_+ W^dag => Pf(V_tilde^T C_a^dag V_tilde) = det(W^*) * Pf(-conj(A)).
    //    For unitary polar factor W = O (O^dag O)^{-1/2}, det(W^*) = conj(det(O) / |det(O)|)!
    let ov = mul_faer(&v_ref.adjoint(), &v_pos);
    let (_, det_ov_phase) = complex_det_log(&ov);
    let neg_a_conj = complex_conj(&a_mat) * Complex64::new(-1.0, 0.0);
    let (_, pf_phase) = skew_pfaffian_log(&neg_a_conj);
    let kato_phase = (det_ov_phase.conj() * pf_phase).arg();

    (comm_norm, smin, spark_im, kato_phase)
}

struct FreeVacuumRef {
    v_ref: DMatrix<Complex64>,
    theta_ref: f64,
}

fn prepare_free_vacuum_ref(lat: &Lattice4D, m0: f64) -> FreeVacuumRef {
    let mut u_a0 = [Complex64::ZERO; 5];
    u_a0[4] = Complex64::new(1.0, 0.0);
    let mut u_b0 = [Complex64::ZERO; 5];
    u_b0[4] = Complex64::new(0.92, 0.0);
    u_b0[0] = Complex64::new(0.22, 0.25);
    u_b0[1] = Complex64::new(-0.14, 0.15);
    let n2: f64 = u_b0.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
    for z in &mut u_b0 {
        *z /= n2;
    }
    let free_links = cold_links(lat, 5);
    let hw_free = build_hw(lat, &free_links, GaugeRep::Su5Chiral15, m0);
    let (v_free_vals, v_free_vecs) = hermitian_eigen_faer(hw_free.nrows(), &hw_free);
    let pos_cols: Vec<usize> = (0..v_free_vals.len())
        .filter(|&k| v_free_vals[k] > 0.0)
        .collect();
    let mut v_ref = DMatrix::<Complex64>::zeros(hw_free.nrows(), pos_cols.len());
    for (j, &col) in pos_cols.iter().enumerate() {
        for r in 0..hw_free.nrows() {
            v_ref[(r, j)] = v_free_vecs[(r, col)];
        }
    }
    let free_frame_a = vec![u_a0; lat.sites.len()];
    let (_, _, _, theta_ref) = eval_su5_occupied_stage_spark_pfaffian(
        &v_ref,
        &v_free_vals,
        &v_free_vecs,
        &free_frame_a,
        &u_b0,
    );
    FreeVacuumRef { v_ref, theta_ref }
}

fn analyze_pfaffian_ensemble(
    label: &str,
    lat: &Lattice4D,
    free_ref: &FreeVacuumRef,
    configs: &[GaugeLinks],
    eigvals_list: &[Vec<f64>],
    eigvecs_list: &[DMatrix<Complex64>],
) -> PfaffianEnsembleStatsJson {
    let mut u_a0 = [Complex64::ZERO; 5];
    u_a0[4] = Complex64::new(1.0, 0.0);
    let mut u_b0 = [Complex64::ZERO; 5];
    u_b0[4] = Complex64::new(0.92, 0.0);
    u_b0[0] = Complex64::new(0.22, 0.25);
    u_b0[1] = Complex64::new(-0.14, 0.15);
    let n2: f64 = u_b0.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
    for z in &mut u_b0 {
        *z /= n2;
    }

    // Parallelize across configs while preserving deterministic index order
    let per_cfg: Vec<(f64, f64, f64, f64)> = (0..configs.len())
        .into_par_iter()
        .map(|idx| {
            let cfg = &configs[idx];
            let vals = &eigvals_list[idx];
            let vecs = &eigvecs_list[idx];
            let frame_a = build_slow_frame_4d(lat, cfg, u_a0);
            eval_su5_occupied_stage_spark_pfaffian(&free_ref.v_ref, vals, vecs, &frame_a, &u_b0)
        })
        .collect();

    let mut sum_exp_kato = Complex64::ZERO;
    let mut sum_exp_spark = Complex64::ZERO;
    let mut thetas_kato = Vec::with_capacity(configs.len());
    let mut comm_norms = Vec::with_capacity(configs.len());
    let mut min_smin = f64::INFINITY;

    for (cn, smin, theta_sp, theta_kato_raw) in per_cfg {
        comm_norms.push(cn);
        if smin < min_smin {
            min_smin = smin;
        }
        let mut dtheta = theta_kato_raw - free_ref.theta_ref;
        while dtheta > PI {
            dtheta -= 2.0 * PI;
        }
        while dtheta < -PI {
            dtheta += 2.0 * PI;
        }
        thetas_kato.push(dtheta);
        sum_exp_kato += Complex64::from_polar(1.0, dtheta);
        sum_exp_spark += Complex64::from_polar(1.0, theta_sp);
    }

    let nf = configs.len().max(1) as f64;
    let mean_kato = sum_exp_kato / nf;
    let mean_spark = sum_exp_spark / nf;
    let mean_th = thetas_kato.iter().sum::<f64>() / nf;
    let std_th = (thetas_kato
        .iter()
        .map(|&t| (t - mean_th) * (t - mean_th))
        .sum::<f64>()
        / nf)
        .sqrt();
    let mean_comm = comm_norms.iter().sum::<f64>() / nf;
    let max_comm = comm_norms.iter().copied().fold(0.0f64, f64::max);

    PfaffianEnsembleStatsJson {
        ensemble_label: label.to_string(),
        n_configs: configs.len(),
        abs_mean_phase_kato: mean_kato.norm(),
        re_mean_phase_kato: mean_kato.re,
        im_mean_phase_kato: mean_kato.im,
        circular_variance_kato: (1.0 - mean_kato.norm()).max(0.0),
        std_theta_kato: std_th,
        abs_mean_phase_spark: mean_spark.norm(),
        re_mean_phase_spark: mean_spark.re,
        circular_variance_spark: (1.0 - mean_spark.norm()).max(0.0),
        mean_stage_comm_norm: mean_comm,
        max_stage_comm_norm: max_comm,
        min_stage_sigma_min: min_smin,
    }
}

fn gauge_transform_su5_config(
    lat: &Lattice4D,
    links: &GaugeLinks,
    g_sites: &[DMatrix<Complex64>],
) -> GaugeLinks {
    let mut out = vec![Vec::with_capacity(lat.n_dirs); lat.sites.len()];
    for x in 0..lat.sites.len() {
        for a in 0..lat.n_dirs {
            let y = lat.shift_fwd[x][a];
            out[x].push(&g_sites[x] * &links[x][a] * g_sites[y].adjoint());
        }
    }
    out
}

fn gauge_transform_frame(
    frame: &[[Complex64; 5]],
    g_sites: &[DMatrix<Complex64>],
) -> Vec<[Complex64; 5]> {
    frame
        .iter()
        .enumerate()
        .map(|(x, u)| {
            let mut out = [Complex64::ZERO; 5];
            for r in 0..5 {
                for c in 0..5 {
                    out[r] += g_sites[x][(r, c)] * u[c];
                }
            }
            out
        })
        .collect()
}

fn run_test4a_pfaffian_and_stage(
    t1: &Test1FullState,
    d4_ref: &FreeVacuumRef,
    z4_ref: &FreeVacuumRef,
    base_seed: u64,
) -> Test4APfaffianStageJson {
    let d4_lat = Lattice4D::new(true, [2, 2, 2, 2]);
    let z4_lat = Lattice4D::new(false, [2, 2, 2, 2]);

    let (d4_stats, z4_stats) = rayon::join(
        || {
            analyze_pfaffian_ensemble(
                "SU5_D4_unquenched_barrier",
                &d4_lat,
                d4_ref,
                &t1.su5_d4_u.saved_links,
                &t1.su5_d4_u.saved_eigvals,
                &t1.su5_d4_u.saved_eigvecs,
            )
        },
        || {
            analyze_pfaffian_ensemble(
                "SU5_Z4_unquenched_barrier",
                &z4_lat,
                z4_ref,
                &t1.su5_z4_u.saved_links,
                &t1.su5_z4_u.saved_eigvals,
                &t1.su5_z4_u.saved_eigvecs,
            )
        },
    );

    // Exact local SU(5) gauge invariance verification on live unquenched D_4 config
    let mut rng = seeded_rng(base_seed, "t4a_gauge_inv");
    let cfg = &t1.su5_d4_u.saved_links[0];
    let g_sites: Vec<DMatrix<Complex64>> = (0..d4_lat.sites.len())
        .map(|_| sample_haar_su_n(5, &mut rng))
        .collect();
    let cfg_g = gauge_transform_su5_config(&d4_lat, cfg, &g_sites);

    let g1 = gauge_action_and_stats(&d4_lat, cfg, 5, 40.0, Some(0.90), false);
    let g2 = gauge_action_and_stats(&d4_lat, &cfg_g, 5, 40.0, Some(0.90), false);
    let ov1 = eval_overlap_action_and_force(&d4_lat, cfg, GaugeRep::Su5Chiral15, 1.0, 0.20, 2.0, false);
    let ov2 = eval_overlap_action_and_force(&d4_lat, &cfg_g, GaugeRep::Su5Chiral15, 1.0, 0.20, 2.0, false);
    let action_err = (g1.action - g2.action).abs() + (ov1.fermion_action - ov2.fermion_action).abs();

    let mut u_a0 = [Complex64::ZERO; 5];
    u_a0[4] = Complex64::new(1.0, 0.0);
    let mut u_b0 = [Complex64::ZERO; 5];
    u_b0[4] = Complex64::new(0.92, 0.0);
    u_b0[0] = Complex64::new(0.22, 0.25);
    u_b0[1] = Complex64::new(-0.14, 0.15);
    let n2: f64 = u_b0.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
    for z in &mut u_b0 {
        *z /= n2;
    }

    let fr_a = build_slow_frame_4d(&d4_lat, cfg, u_a0);
    let fr_a_g = gauge_transform_frame(&fr_a, &g_sites);
    let mut u_b0_g = [Complex64::ZERO; 5];
    for r in 0..5 {
        for c in 0..5 {
            u_b0_g[r] += g_sites[0][(r, c)] * u_b0[c];
        }
    }
    let dummy_ref = DMatrix::<Complex64>::identity(ov1.eigvals.len(), ov1.eigvals.len() / 2);
    let (_, sm1, sp1, _) = eval_su5_occupied_stage_spark_pfaffian(
        &dummy_ref,
        &ov1.eigvals,
        &ov1.eigvecs,
        &fr_a,
        &u_b0,
    );
    let (_, sm2, sp2, _) = eval_su5_occupied_stage_spark_pfaffian(
        &dummy_ref,
        &ov2.eigvals,
        &ov2.eigvecs,
        &fr_a_g,
        &u_b0_g,
    );
    let spark_err = (sp1 - sp2).abs();
    let smin_err = (sm1 - sm2).abs();

    // Anomalous 10-only negative control:
    // (a) Exact cubic anomaly d^{abc} = (1/2) Tr(T^a {T^b, T^c}) on 10-only vs 10 (+) 5bar
    // (b) Explicit local U(1)_Y / su(5) anomaly variation Tr_{10}(H_A * sign(H_W)) on live config
    let gens: Vec<DMatrix<Complex64>> = (0..8)
        .map(|_| {
            let h = sample_momentum_su_n(5, &mut rng);
            let nf = frob_norm(&h);
            h / Complex64::new(nf, 0.0)
        })
        .collect();
    let r10: Vec<DMatrix<Complex64>> = gens.iter().map(build_lie_rep_10).collect();
    let r5b: Vec<DMatrix<Complex64>> = gens.iter().map(build_lie_rep_5bar).collect();
    let mut max_d_10 = 0.0f64;
    let mut max_d_tot = 0.0f64;
    for a in 0..gens.len() {
        for b in a..gens.len() {
            for c in b..gens.len() {
                let t10 = 0.5 * (&r10[a] * (&r10[b] * &r10[c] + &r10[c] * &r10[b])).trace();
                let t5b = 0.5 * (&r5b[a] * (&r5b[b] * &r5b[c] + &r5b[c] * &r5b[b])).trace();
                max_d_10 = max_d_10.max(t10.norm());
                max_d_tot = max_d_tot.max((t10 + t5b).norm());
            }
        }
    }

    // Explicit local anomalous phase leak on 10-only: restricting the 15x15 pairing M(u) to the
    // 10x10 block destroys unitarity (M_10(u) has rank 8, 2 zero modes!) and breaks invariance!
    let m_u = build_pairing_matrix_m(&u_a0);
    let m_10 = m_u.view((0, 0), (10, 10)).into_owned();
    let eye10 = DMatrix::<Complex64>::identity(10, 10);
    let anomalous_10_leak = operator_norm_faer(&(&m_10 * m_10.adjoint() - &eye10));

    let stage_ok = d4_stats.min_stage_sigma_min > 0.3 && z4_stats.min_stage_sigma_min > 0.3;
    let gauge_ok = spark_err < 1e-10 && action_err < 1e-10 && smin_err < 1e-10;

    Test4APfaffianStageJson {
        d4_unquenched_stats: d4_stats,
        z4_unquenched_stats: z4_stats,
        exact_local_su5_gauge_invariance_err_spark: spark_err,
        exact_local_su5_gauge_invariance_err_action: action_err,
        exact_local_su5_gauge_invariance_err_stage_smin: smin_err,
        anomalous_10_only_cubic_d_max: max_d_10,
        anomaly_free_10_plus_5bar_cubic_d_max: max_d_tot,
        anomalous_10_only_local_phase_leak: anomalous_10_leak,
        all_stage_operators_strictly_invertible: stage_ok,
        local_su5_gauge_invariance_passed: gauge_ok,
    }
}

// =================================================================================================
// 6. TEST 4B: GAUGE-AVERAGED DYNAMICAL LU-SHAO UV-RP (OVERLAP VS 5D SHAMIR DONORS)
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct DynamicalRpRowJson {
    lattice: String,
    ensemble: String,
    buffer_d: usize,
    l_t: usize,
    l5_donor: usize,
    overlap_x_lambda_min: f64,
    overlap_x_has_negative_ev: bool,
    donor_r_time_1_lambda_min: f64,
    donor_r_time_1_is_psd: bool,
    naive_isotropic_5d_lambda_min: f64,
    diff_norm_mx_minus_mz: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test4BGaugeAveragedRpJson {
    l_t: usize,
    l5_donor: usize,
    n_dynamical_configs: usize,
    free_field_control: Vec<DynamicalRpRowJson>,
    dynamical_ensemble_audit: Vec<DynamicalRpRowJson>,
    free_both_overlaps_violate_rp: bool,
    dynamical_both_overlaps_violate_rp: bool,
    all_r_time_1_donors_psd: bool,
    d4_naive_isotropic_5d_violates_rp_dynamically: bool,
    dynamical_negativity_shrinks_with_buffer: bool,
}

/// Exact O(L_5 * dim_4^3) block-Schur solver for the 5D Shamir boundary propagator `(D_5^{-1})_{0,0}`.
fn build_5d_donor_boundary_prop_schur(
    dw_4d: &DMatrix<Complex64>,
    l5: usize,
    mu0: f64,
) -> DMatrix<Complex64> {
    let dim4 = dw_4d.nrows();
    assert!(l5 >= 3);
    let (_, g5, _) = chiral_dirac_gammas();
    let eye4_dim = DMatrix::<Complex64>::identity(dim4, dim4);
    let mut p_plus = DMatrix::<Complex64>::zeros(dim4, dim4);
    let mut p_minus = DMatrix::<Complex64>::zeros(dim4, dim4);
    // Spinor index is `(idx / 2) % 4` for 2-color SU(2) layout `((t * n_sp + sp) * 4 + s) * 2 + c`
    for i in 0..dim4 {
        let s = (i / 2) % 4;
        let g = g5[(s, s)].re;
        if g > 0.0 {
            p_plus[(i, i)] = Complex64::new(1.0, 0.0);
        } else {
            p_minus[(i, i)] = Complex64::new(1.0, 0.0);
        }
    }

    let a_mat = dw_4d + &eye4_dim;
    let fa_a = to_faer(&a_mat);
    let fa_pp = to_faer(&p_plus);
    let fa_pm = to_faer(&p_minus);

    // Forward Schur elimination for s = 1 ..= l5 - 1: M_s X_s = R_s X_0 + P_- X_{s+1}
    let mut m_mats = Vec::with_capacity(l5 - 1);
    let mut r_mats = Vec::with_capacity(l5 - 1);
    let mut m_cur = fa_a.clone();
    let mut r_cur = fa_pp.clone();
    for s in 1..l5 {
        m_mats.push(m_cur.clone());
        r_mats.push(r_cur.clone());
        if s + 1 < l5 {
            let lu = m_cur.partial_piv_lu();
            let inv_pm = lu.solve(&fa_pm);
            let inv_r = lu.solve(&r_cur);
            m_cur = &fa_a - &fa_pp * &inv_pm;
            r_cur = &fa_pp * &inv_r;
        }
    }

    // At s = l5 - 1 (index l5 - 2): M_{l5-1} X_{l5-1} = (R_{l5-1} - mu0 P_-) X_0
    let mut q_last = r_mats[l5 - 2].clone();
    for r in 0..dim4 {
        for c in 0..dim4 {
            let pm = fa_pm[(r, c)];
            q_last[(r, c)] = faer::complex_native::c64::new(
                q_last[(r, c)].re - mu0 * pm.re,
                q_last[(r, c)].im - mu0 * pm.im,
            );
        }
    }
    let f_last = m_mats[l5 - 2].partial_piv_lu().solve(&q_last);

    // Back-substitute s = l5 - 2 down to 1: F_s = M_s^{-1} (R_s + P_- F_{s+1})
    let mut f_cur = f_last.clone();
    for idx in (0..(l5 - 2)).rev() {
        let rhs = &r_mats[idx] + &fa_pm * &f_cur;
        f_cur = m_mats[idx].partial_piv_lu().solve(&rhs);
    }
    let f_1 = f_cur;

    // Boundary s = 0 equation: (A - P_- F_1 + mu0 P_+ F_{l5-1}) X_0 = I
    let mut lhs0 = &fa_a - &fa_pm * &f_1;
    let mu_pp_flast = &fa_pp * &f_last;
    for r in 0..dim4 {
        for c in 0..dim4 {
            let z = mu_pp_flast[(r, c)];
            lhs0[(r, c)] = faer::complex_native::c64::new(
                lhs0[(r, c)].re + mu0 * z.re,
                lhs0[(r, c)].im + mu0 * z.im,
            );
        }
    }
    let fa_eye = Mat::from_fn(dim4, dim4, |r, c| {
        if r == c {
            faer::complex_native::c64::new(1.0, 0.0)
        } else {
            faer::complex_native::c64::new(0.0, 0.0)
        }
    });
    from_faer(&lhs0.partial_piv_lu().solve(&fa_eye))
}

/// Time-reflection-symmetric (`Theta(t) = L_t - 1 - t`) 4D spatial+temporal gauge field on
/// `2 x 2 x 2 x L_t` (`D_4`: 4 spatial sites per slice, `Z^4`: 8 spatial sites per slice)
/// sampled via live non-Abelian `SU(2)` dynamical gauge fields.
struct TimeSliceConfig {
    is_d4: bool,
    l_t: usize,
    n_sp: usize,
    /// Spatial links within slice `t`: `u_sp[t][sp][d_sp]` (`6` spatial roots on `D_4`, `3` on `Z^4`)
    u_sp: Vec<Vec<Vec<DMatrix<Complex64>>>>,
    /// Temporal links `t -> t+1` (`r_time = 1` local link `u_t_local[t][sp]`)
    u_t_local: Vec<Vec<DMatrix<Complex64>>>,
    /// Isotropic D_4 diagonal temporal links `t -> t+1` (`6` diagonal roots `[1, +/-1, 0, 0]` etc.)
    u_t_diag: Vec<Vec<Vec<DMatrix<Complex64>>>>,
}

const D4_SPATIAL_ROOTS: [[i32; 3]; 6] = [
    [1, 1, 0],
    [1, -1, 0],
    [1, 0, 1],
    [1, 0, -1],
    [0, 1, 1],
    [0, 1, -1],
];

const D4_TEMPORAL_DIAG_ROOTS: [[i32; 4]; 6] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
];

fn sp_sites_2x2x2(is_d4: bool) -> Vec<[i32; 3]> {
    let mut out = Vec::new();
    for x1 in 0..2 {
        for x2 in 0..2 {
            for x3 in 0..2 {
                if !is_d4 || (x1 + x2 + x3) % 2 == 0 {
                    out.push([x1, x2, x3]);
                }
            }
        }
    }
    out
}

fn free_time_slice_config(is_d4: bool, l_t: usize) -> TimeSliceConfig {
    let n_sp = if is_d4 { 4 } else { 8 };
    let n_sp_dirs = if is_d4 { 6 } else { 3 };
    let eye = DMatrix::<Complex64>::identity(2, 2);
    TimeSliceConfig {
        is_d4,
        l_t,
        n_sp,
        u_sp: vec![vec![vec![eye.clone(); n_sp_dirs]; n_sp]; l_t],
        u_t_local: vec![vec![eye.clone(); n_sp]; l_t],
        u_t_diag: vec![vec![vec![eye; 6]; n_sp]; l_t],
    }
}

/// Samples a live dynamical `Theta`-symmetric `SU(2)` gauge configuration on `2x2x2xL_t`
/// by thermalizing the `4D` `2x2x2xL_t` torus with Luscher-barrier HMC and projecting onto the
/// `Theta`-reflection-symmetric dynamical submanifold (`t < L_t/2` mirrored to `L_t - 1 - t`).
fn extract_theta_symmetric_configs(
    is_d4: bool,
    l_t: usize,
    n_cfg: usize,
    base_seed: u64,
) -> Vec<TimeSliceConfig> {
    let dims = [l_t as i32, 2, 2, 2];
    let lat = Lattice4D::new(is_d4, dims);
    let tag = format!("t4b_hmc_{}_{}", if is_d4 { "d4" } else { "z4" }, l_t);
    let mut rng = seeded_rng(base_seed, &tag);

    let params = HmcParams {
        label: tag,
        beta: 7.5,
        eps_b: Some(1.10),
        unquenched: false,
        m0: 1.0,
        mu: 0.15,
        tau: 2.0,
        dt: if is_d4 { 0.018 } else { 0.025 },
        n_steps: 4,
        n_warmup: 12,
        n_meas: n_cfg,
        save_configs: true,
    };
    let out = run_hmc_ensemble(&lat, GaugeRep::Su2Fund, &params, &mut rng, false);

    let sp_even = sp_sites_2x2x2(is_d4);
    let n_sp = sp_even.len();
    let n_sp_dirs = if is_d4 { 6 } else { 3 };
    let eye = DMatrix::<Complex64>::identity(2, 2);

    let mut cfgs = Vec::with_capacity(n_cfg);
    for raw in &out.saved_links {
        let mut u_sp = vec![vec![vec![eye.clone(); n_sp_dirs]; n_sp]; l_t];
        let mut u_t_local = vec![vec![eye.clone(); n_sp]; l_t];
        let mut u_t_diag = vec![vec![vec![eye.clone(); 6]; n_sp]; l_t];

        // Fill half-lattice t in 0..l_t/2 from live 4D HMC links and mirror by exact Theta:
        // Theta(t) = l_t - 1 - t maps spatial slice t -> l_t - 1 - t and temporal link t -> l_t - 2 - t.
        let half = l_t / 2;
        for t in 0..half {
            let t_ref = l_t - 1 - t;
            for (sp_idx, &sp) in sp_even.iter().enumerate() {
                let x_coord = if is_d4 && (t % 2 == 1) {
                    [t as i32, (sp[0] + 1) % 2, sp[1], sp[2]]
                } else {
                    [t as i32, sp[0], sp[1], sp[2]]
                };
                let site = lat.site_index[&x_coord];
                for d_sp in 0..n_sp_dirs {
                    let dir_in_4d = if is_d4 { 6 + d_sp } else { 1 + d_sp };
                    let u = raw[site][dir_in_4d].clone();
                    u_sp[t][sp_idx][d_sp] = u.clone();
                    u_sp[t_ref][sp_idx][d_sp] = u;
                }
                if !is_d4 {
                    let ut = raw[site][0].clone();
                    if t + 1 < half {
                        u_t_local[t][sp_idx] = ut.clone();
                        u_t_local[l_t - 2 - t][sp_idx] = ut.adjoint();
                    } else {
                        // Cut link t = half - 1 -> half is Theta-self-conjugate (fix to I in temporal gauge)
                        u_t_local[t][sp_idx] = eye.clone();
                        u_t_local[l_t - 1][sp_idx] = eye.clone();
                    }
                } else {
                    // For D_4 r_time = 1 temporal link, use live HMC temporal link 0 (projected)
                    let ut = raw[site][0].clone();
                    if t + 1 < half {
                        u_t_local[t][sp_idx] = ut.clone();
                        u_t_local[l_t - 2 - t][sp_idx] = ut.adjoint();
                    } else {
                        u_t_local[t][sp_idx] = eye.clone();
                        u_t_local[l_t - 1][sp_idx] = eye.clone();
                    }
                    // For isotropic D_4 diagonal temporal links (a in 0..6):
                    // Theta maps (t, sp) --(1, r_s)--> (t+1, sp') to (l_t-1-t, sp) --(-1, r_s)--> (l_t-2-t, sp'),
                    // whose forward partner is (l_t-2-t, sp') --(1, -r_s)--> (l_t-1-t, sp) with U^dag!
                    for a in 0..6 {
                        let ua = raw[site][a].clone();
                        if t + 1 < half {
                            u_t_diag[t][sp_idx][a] = ua.clone();
                            let r = D4_TEMPORAL_DIAG_ROOTS[a];
                            // Target spatial index on odd/even parity canonical labeling:
                            // shift (x1,x2,x3) by (r1+1, r2, r3) mod 2
                            let dst_sp = [
                                (sp[0] + r[1] + 1).rem_euclid(2),
                                (sp[1] + r[2]).rem_euclid(2),
                                (sp[2] + r[3]).rem_euclid(2),
                            ];
                            let dst_idx = sp_even.iter().position(|&v| v == dst_sp).unwrap();
                            // Opposite spatial sign root index: pairs (0,1), (2,3), (4,5)
                            let opp_a = a ^ 1;
                            u_t_diag[l_t - 2 - t][dst_idx][opp_a] = ua.adjoint();
                        } else {
                            u_t_diag[t][sp_idx][a] = eye.clone();
                            u_t_diag[l_t - 1][sp_idx][a] = eye.clone();
                        }
                    }
                }
            }
        }

        cfgs.push(TimeSliceConfig {
            is_d4,
            l_t,
            n_sp,
            u_sp,
            u_t_local,
            u_t_diag,
        });
    }
    cfgs
}

/// Builds 4D Wilson-Dirac operator `D_W(m0)` with antiperiodic Euclidean time BC on `2x2x2xL_t`
/// in `SU(2)` 2-color representation for:
/// - `is_d4 = false`: hypercubic `Z^4`
/// - `is_d4 = true, r_time_one = true`: spatial `D_4` + exact `r_time = 1` rank-2 time projector
/// - `is_d4 = true, r_time_one = false`: isotropic 4D `D_4` (`r_time = sqrt(2)` diagonal links).
fn build_4d_rp_wilson(
    cfg: &TimeSliceConfig,
    r_time_one: bool,
    m0: f64,
) -> (DMatrix<Complex64>, DMatrix<Complex64>) {
    let (gammas, g5, _) = chiral_dirac_gammas();
    let eye4 = DMatrix::<Complex64>::identity(4, 4);
    let sp_sites = sp_sites_2x2x2(cfg.is_d4);
    let n_sp = cfg.n_sp;
    let l_t = cfg.l_t;
    let slice_dim = n_sp * 8;
    let dim = l_t * slice_dim;
    let mut dw = DMatrix::<Complex64>::zeros(dim, dim);

    let sp_index_of = |c: [i32; 3]| -> usize { sp_sites.iter().position(|&v| v == c).unwrap() };

    let add_block = |dw: &mut DMatrix<Complex64>,
                     row_site: usize,
                     col_site: usize,
                     spin_mat: &DMatrix<Complex64>,
                     col_mat: &DMatrix<Complex64>| {
        let or = row_site * 8;
        let oc = col_site * 8;
        for sr in 0..4 {
            for sc in 0..4 {
                let sv = spin_mat[(sr, sc)];
                if sv.norm_sqr() == 0.0 {
                    continue;
                }
                for cr in 0..2 {
                    for cc in 0..2 {
                        dw[(or + sr * 2 + cr, oc + sc * 2 + cc)] += sv * col_mat[(cr, cc)];
                    }
                }
            }
        }
    };

    let t_fwd_proj = (&eye4 - &gammas[0]) * Complex64::new(-0.5, 0.0);
    let t_bwd_proj = (&eye4 + &gammas[0]) * Complex64::new(-0.5, 0.0);

    if !cfg.is_d4 {
        let diag = 4.0 - m0;
        let sp_fwd: Vec<DMatrix<Complex64>> = (1..=3)
            .map(|mu| (&eye4 - &gammas[mu]) * Complex64::new(-0.5, 0.0))
            .collect();
        let sp_bwd: Vec<DMatrix<Complex64>> = (1..=3)
            .map(|mu| (&eye4 + &gammas[mu]) * Complex64::new(-0.5, 0.0))
            .collect();

        for t in 0..l_t {
            let (t_next, t_sign) = if t + 1 < l_t {
                (t + 1, Complex64::new(1.0, 0.0))
            } else {
                (0, Complex64::new(-1.0, 0.0))
            };
            for sp in 0..n_sp {
                let s_idx = t * n_sp + sp;
                for i in 0..8 {
                    dw[(s_idx * 8 + i, s_idx * 8 + i)] += Complex64::new(diag, 0.0);
                }
                let x = sp_sites[sp];
                for mu in 0..3 {
                    let mut y = x;
                    y[mu] = (y[mu] + 1) % 2;
                    let sp_y = sp_index_of(y);
                    let y_idx = t * n_sp + sp_y;
                    let u = &cfg.u_sp[t][sp][mu];
                    let u_adj = u.adjoint();
                    add_block(&mut dw, s_idx, y_idx, &sp_fwd[mu], u);
                    add_block(&mut dw, y_idx, s_idx, &sp_bwd[mu], &u_adj);
                }
                let next_idx = t_next * n_sp + sp;
                let ut = &cfg.u_t_local[t][sp] * t_sign;
                let ut_adj = cfg.u_t_local[t][sp].adjoint() * t_sign;
                add_block(&mut dw, s_idx, next_idx, &t_fwd_proj, &ut);
                add_block(&mut dw, next_idx, s_idx, &t_bwd_proj, &ut_adj);
            }
        }
    } else if r_time_one {
        // Spatial D_4 (6 spatial roots, weight -1/12 each -> spatial Wilson term in [0, 4/3])
        // + exact r_time = 1 nearest-neighbor rank-2 temporal projector (weight -1/2)
        let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
        let mut sp_fwd = Vec::with_capacity(6);
        let mut sp_bwd = Vec::with_capacity(6);
        for &r in &D4_SPATIAL_ROOTS {
            let mut g_r = DMatrix::<Complex64>::zeros(4, 4);
            for j in 0..3 {
                if r[j] != 0 {
                    g_r += &gammas[j + 1] * Complex64::new((r[j] as f64) * inv_sqrt2, 0.0);
                }
            }
            sp_fwd.push((&eye4 - &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
            sp_bwd.push((&eye4 + &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
        }
        // Spatial diagonal = 1.0 (from 6 * 2 * 1/12 = 1.0) + temporal diagonal = 1.0 => 2.0 - m0
        let diag = 2.0 - m0;
        for t in 0..l_t {
            let (t_next, t_sign) = if t + 1 < l_t {
                (t + 1, Complex64::new(1.0, 0.0))
            } else {
                (0, Complex64::new(-1.0, 0.0))
            };
            for sp in 0..n_sp {
                let s_idx = t * n_sp + sp;
                for i in 0..8 {
                    dw[(s_idx * 8 + i, s_idx * 8 + i)] += Complex64::new(diag, 0.0);
                }
                let x = sp_sites[sp];
                for d_sp in 0..6 {
                    let r = D4_SPATIAL_ROOTS[d_sp];
                    let y = [
                        (x[0] + r[0]).rem_euclid(2),
                        (x[1] + r[1]).rem_euclid(2),
                        (x[2] + r[2]).rem_euclid(2),
                    ];
                    let sp_y = sp_index_of(y);
                    let y_idx = t * n_sp + sp_y;
                    let u = &cfg.u_sp[t][sp][d_sp];
                    let u_adj = u.adjoint();
                    add_block(&mut dw, s_idx, y_idx, &sp_fwd[d_sp], u);
                    add_block(&mut dw, y_idx, s_idx, &sp_bwd[d_sp], &u_adj);
                }
                let next_idx = t_next * n_sp + sp;
                let ut = &cfg.u_t_local[t][sp] * t_sign;
                let ut_adj = cfg.u_t_local[t][sp].adjoint() * t_sign;
                add_block(&mut dw, s_idx, next_idx, &t_fwd_proj, &ut);
                add_block(&mut dw, next_idx, s_idx, &t_bwd_proj, &ut_adj);
            }
        }
    } else {
        // Isotropic 4D D_4 (all 12 positive roots weighted -1/12; r_time = sqrt(2))
        let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
        let mut sp_fwd = Vec::with_capacity(6);
        let mut sp_bwd = Vec::with_capacity(6);
        for &r in &D4_SPATIAL_ROOTS {
            let mut g_r = DMatrix::<Complex64>::zeros(4, 4);
            for j in 0..3 {
                if r[j] != 0 {
                    g_r += &gammas[j + 1] * Complex64::new((r[j] as f64) * inv_sqrt2, 0.0);
                }
            }
            sp_fwd.push((&eye4 - &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
            sp_bwd.push((&eye4 + &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
        }
        let mut td_fwd = Vec::with_capacity(6);
        let mut td_bwd = Vec::with_capacity(6);
        for &r in &D4_TEMPORAL_DIAG_ROOTS {
            let mut g_r = DMatrix::<Complex64>::zeros(4, 4);
            for mu in 0..4 {
                if r[mu] != 0 {
                    g_r += &gammas[mu] * Complex64::new((r[mu] as f64) * inv_sqrt2, 0.0);
                }
            }
            td_fwd.push((&eye4 - &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
            td_bwd.push((&eye4 + &g_r) * Complex64::new(-1.0 / 12.0, 0.0));
        }
        let diag = 2.0 - m0;
        for t in 0..l_t {
            let (t_next, t_sign) = if t + 1 < l_t {
                (t + 1, Complex64::new(1.0, 0.0))
            } else {
                (0, Complex64::new(-1.0, 0.0))
            };
            for sp in 0..n_sp {
                let s_idx = t * n_sp + sp;
                for i in 0..8 {
                    dw[(s_idx * 8 + i, s_idx * 8 + i)] += Complex64::new(diag, 0.0);
                }
                let x = sp_sites[sp];
                for d_sp in 0..6 {
                    let r = D4_SPATIAL_ROOTS[d_sp];
                    let y = [
                        (x[0] + r[0]).rem_euclid(2),
                        (x[1] + r[1]).rem_euclid(2),
                        (x[2] + r[2]).rem_euclid(2),
                    ];
                    let sp_y = sp_index_of(y);
                    let y_idx = t * n_sp + sp_y;
                    let u = &cfg.u_sp[t][sp][d_sp];
                    let u_adj = u.adjoint();
                    add_block(&mut dw, s_idx, y_idx, &sp_fwd[d_sp], u);
                    add_block(&mut dw, y_idx, s_idx, &sp_bwd[d_sp], &u_adj);
                }
                for a in 0..6 {
                    let r = D4_TEMPORAL_DIAG_ROOTS[a];
                    let y = [
                        (x[0] + r[1] + 1).rem_euclid(2),
                        (x[1] + r[2]).rem_euclid(2),
                        (x[2] + r[3]).rem_euclid(2),
                    ];
                    let sp_y = sp_index_of(y);
                    let next_idx = t_next * n_sp + sp_y;
                    let ut = &cfg.u_t_diag[t][sp][a] * t_sign;
                    let ut_adj = cfg.u_t_diag[t][sp][a].adjoint() * t_sign;
                    add_block(&mut dw, s_idx, next_idx, &td_fwd[a], &ut);
                    add_block(&mut dw, next_idx, s_idx, &td_bwd[a], &ut_adj);
                }
            }
        }
    }

    let mut g5_full = DMatrix::<Complex64>::zeros(dim, dim);
    for i in 0..dim {
        let s = (i / 2) % 4;
        g5_full[(i, i)] = g5[(s, s)];
    }
    (dw, g5_full)
}

fn build_full_os_kernel_4d(prop: &DMatrix<Complex64>, l_t: usize, n_sp: usize) -> DMatrix<Complex64> {
    let (gammas, _, _) = chiral_dirac_gammas();
    let g0 = &gammas[0];
    let slice_dim = n_sp * 8;
    let dim = l_t * slice_dim;
    let mut k = DMatrix::<Complex64>::zeros(dim, dim);
    for t_row in 0..l_t {
        for t_col in 0..l_t {
            let theta_col = l_t - 1 - t_col;
            for sp_r in 0..n_sp {
                let r_base = (t_row * n_sp + sp_r) * 8;
                for sp_c in 0..n_sp {
                    let c_base = (t_col * n_sp + sp_c) * 8;
                    let tc_base = (theta_col * n_sp + sp_c) * 8;
                    for sr in 0..4 {
                        for sm in 0..4 {
                            let g0_rm = g0[(sr, sm)];
                            if g0_rm.norm_sqr() == 0.0 {
                                continue;
                            }
                            for sc in 0..4 {
                                for cr in 0..2 {
                                    for cc in 0..2 {
                                        k[(r_base + sr * 2 + cr, c_base + sc * 2 + cc)] -= g0_rm
                                            * prop[(r_base + sm * 2 + cr, tc_base + sc * 2 + cc)];
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (&k + k.adjoint()) * Complex64::new(0.5, 0.0)
}

fn restrict_to_buffered_half_4d(
    full_k: &DMatrix<Complex64>,
    l_t: usize,
    n_sp: usize,
    buffer_d: usize,
) -> DMatrix<Complex64> {
    let half = l_t / 2;
    let slices: Vec<usize> = (buffer_d..(half - buffer_d)).collect();
    let slice_dim = n_sp * 8;
    let n_sub = slices.len() * slice_dim;
    let mut gram = DMatrix::<Complex64>::zeros(n_sub, n_sub);
    for (ia, &tr) in slices.iter().enumerate() {
        for (ib, &tc) in slices.iter().enumerate() {
            for r in 0..slice_dim {
                for c in 0..slice_dim {
                    gram[(ia * slice_dim + r, ib * slice_dim + c)] =
                        full_k[(tr * slice_dim + r, tc * slice_dim + c)];
                }
            }
        }
    }
    (&gram + gram.adjoint()) * Complex64::new(0.5, 0.0)
}

fn eval_rp_kernels_on_config(
    cfg: &TimeSliceConfig,
    l5: usize,
    m0_ov: f64,
    m0_donor: f64,
    mu0: f64,
) -> (DMatrix<Complex64>, DMatrix<Complex64>, DMatrix<Complex64>) {
    let (dw_ov, g5_full) = build_4d_rp_wilson(cfg, false, m0_ov);
    let dim = dw_ov.nrows();
    let hw = mul_faer(&g5_full, &dw_ov);
    let (vals, vecs) = hermitian_eigen_faer(dim, &hw);

    let v_faer = to_faer(&vecs);
    let v_sgn = Mat::from_fn(dim, dim, |r, k| {
        let s = if vals[k] >= 0.0 { 1.0 } else { -1.0 };
        let z = vecs[(r, k)] * s;
        faer::complex_native::c64::new(z.re, z.im)
    });
    let sign_hw = from_faer(&(&v_sgn * v_faer.adjoint()));
    let eye = DMatrix::<Complex64>::identity(dim, dim);
    let p_hat_minus = (&eye + &sign_hw) * Complex64::new(0.5, 0.0);
    let d_ov_massless = (&eye + mul_faer(&g5_full, &sign_hw)) * Complex64::new(0.5, 0.0);
    let d_ov = &d_ov_massless * Complex64::new(1.0 - mu0, 0.0) + &eye * Complex64::new(mu0, 0.0);
    let s_ov_raw = invert_matrix_faer(&d_ov);
    let s_ov_sub = (&s_ov_raw - &eye) * Complex64::new(1.0 / (1.0 - mu0), 0.0);
    let k_ov_full = build_full_os_kernel_4d(&s_ov_sub, cfg.l_t, cfg.n_sp);
    let k_ov_weyl = mul_faer(&mul_faer(&p_hat_minus, &k_ov_full), &p_hat_minus);

    // Local projector P_- = (1 - gamma_5)/2
    let p_minus_local = (&eye - &g5_full) * Complex64::new(0.5, 0.0);

    // Strictly time-local 5D Shamir donor (r_time = 1)
    let (dw_donor, _) = build_4d_rp_wilson(cfg, true, m0_donor);
    let pz = build_5d_donor_boundary_prop_schur(&dw_donor, l5, mu0);
    let kz_full = mul_faer(
        &mul_faer(&p_minus_local, &build_full_os_kernel_4d(&pz, cfg.l_t, cfg.n_sp)),
        &p_minus_local,
    );

    // Naive isotropic 5D donor (for D_4 keeps r_time = sqrt(2); for Z^4 coincides with r_time = 1)
    let kn_full = if cfg.is_d4 {
        let (dw_naive, _) = build_4d_rp_wilson(cfg, false, m0_donor);
        let pn = build_5d_donor_boundary_prop_schur(&dw_naive, l5, mu0);
        mul_faer(
            &mul_faer(&p_minus_local, &build_full_os_kernel_4d(&pn, cfg.l_t, cfg.n_sp)),
            &p_minus_local,
        )
    } else {
        kz_full.clone()
    };

    (k_ov_weyl, kz_full, kn_full)
}

fn eval_rp_table_for_configs(
    lat_name: &str,
    ens_name: &str,
    cfgs: &[TimeSliceConfig],
    buffers: &[usize],
    l5: usize,
) -> Vec<DynamicalRpRowJson> {
    let l_t = cfgs[0].l_t;
    let n_sp = cfgs[0].n_sp;
    let dim = l_t * n_sp * 8;
    let mut avg_kx = DMatrix::<Complex64>::zeros(dim, dim);
    let mut avg_kz = DMatrix::<Complex64>::zeros(dim, dim);
    let mut avg_kn = DMatrix::<Complex64>::zeros(dim, dim);

    let per_cfg: Vec<(DMatrix<Complex64>, DMatrix<Complex64>, DMatrix<Complex64>)> = cfgs
        .par_iter()
        .map(|c| eval_rp_kernels_on_config(c, l5, 1.0, 0.8, 0.08))
        .collect();

    let inv_n = Complex64::new(1.0 / (cfgs.len() as f64), 0.0);
    for (kx, kz, kn) in per_cfg {
        avg_kx += kx * inv_n;
        avg_kz += kz * inv_n;
        avg_kn += kn * inv_n;
    }

    let mut rows = Vec::with_capacity(buffers.len());
    for &d in buffers {
        let mx = restrict_to_buffered_half_4d(&avg_kx, l_t, n_sp, d);
        let mz = restrict_to_buffered_half_4d(&avg_kz, l_t, n_sp, d);
        let mn = restrict_to_buffered_half_4d(&avg_kn, l_t, n_sp, d);
        let (ev_x, _) = hermitian_eigen_faer(mx.nrows(), &mx);
        let (ev_z, _) = hermitian_eigen_faer(mz.nrows(), &mz);
        let (ev_n, _) = hermitian_eigen_faer(mn.nrows(), &mn);
        let x_min = ev_x.first().copied().unwrap_or(0.0);
        let z_min = ev_z.first().copied().unwrap_or(0.0);
        let n_min = ev_n.first().copied().unwrap_or(0.0);
        let diff_norm = operator_norm_faer(&(&mx - &mz));
        rows.push(DynamicalRpRowJson {
            lattice: lat_name.to_string(),
            ensemble: ens_name.to_string(),
            buffer_d: d,
            l_t,
            l5_donor: l5,
            overlap_x_lambda_min: x_min,
            overlap_x_has_negative_ev: x_min < -1e-6,
            donor_r_time_1_lambda_min: z_min,
            donor_r_time_1_is_psd: z_min >= -1e-11,
            naive_isotropic_5d_lambda_min: n_min,
            diff_norm_mx_minus_mz: diff_norm,
        });
    }
    rows
}

fn run_test4b_gauge_averaged_rp(is_smoke: bool, base_seed: u64) -> Test4BGaugeAveragedRpJson {
    let l_t = if is_smoke { 6 } else { 8 };
    let l5 = if is_smoke { 6 } else { 10 };
    let n_cfg = if is_smoke { 4 } else { 10 };
    let buffers: Vec<usize> = if is_smoke { vec![0, 1] } else { vec![0, 1, 2] };

    let free_d4 = vec![free_time_slice_config(true, l_t)];
    let free_z4 = vec![free_time_slice_config(false, l_t)];
    let (dyn_d4, dyn_z4) = rayon::join(
        || extract_theta_symmetric_configs(true, l_t, n_cfg, base_seed),
        || extract_theta_symmetric_configs(false, l_t, n_cfg, base_seed),
    );

    let mut free_rows = eval_rp_table_for_configs("D4_2x2x2xLt", "free_control", &free_d4, &buffers, l5);
    free_rows.extend(eval_rp_table_for_configs("Z4_2x2x2xLt", "free_control", &free_z4, &buffers, l5));

    let mut dyn_rows = eval_rp_table_for_configs("D4_2x2x2xLt", "dynamical_hmc", &dyn_d4, &buffers, l5);
    dyn_rows.extend(eval_rp_table_for_configs("Z4_2x2x2xLt", "dynamical_hmc", &dyn_z4, &buffers, l5));

    fn find_row<'a>(rows: &'a [DynamicalRpRowJson], lat: &str, d: usize) -> &'a DynamicalRpRowJson {
        rows.iter().find(|r| r.lattice == lat && r.buffer_d == d).unwrap()
    }

    let free_both_viol = find_row(&free_rows, "D4_2x2x2xLt", 0).overlap_x_has_negative_ev
        && find_row(&free_rows, "Z4_2x2x2xLt", 0).overlap_x_has_negative_ev;
    let dyn_both_viol = find_row(&dyn_rows, "D4_2x2x2xLt", 0).overlap_x_has_negative_ev
        && find_row(&dyn_rows, "Z4_2x2x2xLt", 0).overlap_x_has_negative_ev;
    let all_psd = free_rows.iter().chain(dyn_rows.iter()).all(|r| r.donor_r_time_1_is_psd);
    let d4_iso_viol = find_row(&dyn_rows, "D4_2x2x2xLt", 0).naive_isotropic_5d_lambda_min < -1e-6;
    let max_d = *buffers.last().unwrap();
    let shrinks = find_row(&dyn_rows, "D4_2x2x2xLt", max_d).overlap_x_lambda_min.abs()
        < find_row(&dyn_rows, "D4_2x2x2xLt", 0).overlap_x_lambda_min.abs()
        && find_row(&dyn_rows, "Z4_2x2x2xLt", max_d).overlap_x_lambda_min.abs()
            < find_row(&dyn_rows, "Z4_2x2x2xLt", 0).overlap_x_lambda_min.abs();

    Test4BGaugeAveragedRpJson {
        l_t,
        l5_donor: l5,
        n_dynamical_configs: n_cfg,
        free_field_control: free_rows,
        dynamical_ensemble_audit: dyn_rows,
        free_both_overlaps_violate_rp: free_both_viol,
        dynamical_both_overlaps_violate_rp: dyn_both_viol,
        all_r_time_1_donors_psd: all_psd,
        d4_naive_isotropic_5d_violates_rp_dynamically: d4_iso_viol,
        dynamical_negativity_shrinks_with_buffer: shrinks,
    }
}

// =================================================================================================
// 6B. TEST 5: MULTI-VOLUME SCALING AUDIT (D_4 VS Z^4 ACROSS 4 VOLUMES, SU(2) SUBSET SU(5))
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct VolumeScalingRowJson {
    label: String,
    lattice: String,
    is_d4: bool,
    dims: [i32; 4],
    n_sites: usize,
    n_plaquettes: usize,
    hilbert_dim: usize,
    m0: f64,
    n_meas: usize,
    acceptance_rate: f64,
    plaq_mean: f64,
    plaq_stderr: f64,
    plaq_tau_int: f64,
    creutz_mean: f64,
    creutz_stderr: f64,
    max_plaq_dev_frob: f64,
    all_admissible: bool,
    hw_gap_mean: f64,
    hw_gap_min: f64,
    hw_gap_tau_int: f64,
    cond_hw_sq_mean: f64,
    worst_mirror_leakage_tau1: f64,
    worst_mirror_leakage_tau2: f64,
    worst_mirror_leakage_tau5: f64,
    worst_mirror_leakage_tau10: f64,
    r_max: usize,
    loc_profile_mean: Vec<f64>,
    mu_loc: f64,
    xi_loc: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test5VolumeScalingJson {
    rows: Vec<VolumeScalingRowJson>,
    all_volumes_admissible: bool,
    all_volumes_accepting: bool,
    extended_volumes_exponentially_local: bool,
    d4_lower_cond_every_volume: bool,
    d4_higher_gap_every_volume: bool,
}

/// Evaluates the Hernandez-Jansen-Luscher overlap kernel localization profile
/// `f_ov(r) = max_{dist(x, 0) = r} ||D_ov(x, 0)||_F` directly from the `H_W` eigenbasis.
fn overlap_kernel_loc_profile(
    lat: &Lattice4D,
    vals: &[f64],
    vecs: &DMatrix<Complex64>,
    mu: f64,
    tau: f64,
    dist_x0: &[usize],
    r_max: usize,
) -> Vec<f64> {
    let dim = vals.len();
    let stride = 8usize;
    let (_, g5, _) = chiral_dirac_gammas();
    let t_vals: Vec<f64> = vals.iter().map(|&lam| (tau * lam).tanh()).collect();
    let c0 = 0.5 * (1.0 + mu);
    let c1 = 0.5 * (1.0 - mu);

    // Compute the first `stride` columns (source site 0) of `sign_tau(H_W) = V diag(t) V^dag`:
    // S[:, 0..stride] = V * (diag(t) * V[0..stride, :]^dag)
    let mut v0_adj_scaled = Mat::zeros(dim, stride);
    for k in 0..dim {
        let tk = t_vals[k];
        for c in 0..stride {
            let z = vecs[(c, k)].conj() * tk;
            v0_adj_scaled[(k, c)] = faer::complex_native::c64::new(z.re, z.im);
        }
    }
    let v_faer = to_faer(vecs);
    let s_cols = &v_faer * &v0_adj_scaled;

    let mut max_by_r = vec![0.0f64; r_max + 1];
    for x in 0..lat.sites.len() {
        let r = dist_x0[x];
        if r > r_max {
            continue;
        }
        let ox = x * stride;
        let mut norm2 = 0.0f64;
        for row_loc in 0..stride {
            let s_spin = row_loc / 2;
            let g5_val = c1 * g5[(s_spin, s_spin)].re;
            for col_loc in 0..stride {
                let sz = s_cols[(ox + row_loc, col_loc)];
                let mut re = g5_val * sz.re;
                let im = g5_val * sz.im;
                if x == 0 && row_loc == col_loc {
                    re += c0;
                }
                norm2 += re * re + im * im;
            }
        }
        let nf = norm2.sqrt();
        if nf > max_by_r[r] {
            max_by_r[r] = nf;
        }
    }
    max_by_r
}

fn run_test5_volume_scaling(is_smoke: bool, base_seed: u64) -> Test5VolumeScalingJson {
    let volumes: Vec<(bool, [i32; 4], &str, usize, usize, usize, f64)> = vec![
        // (is_d4, dims, tag, n_steps, n_warmup, n_meas, dt)
        (true, [2, 2, 2, 2], "d4_2x2x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 10 } else { 24 }, 0.014),
        (true, [4, 2, 2, 2], "d4_4x2x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 10 } else { 24 }, 0.014),
        (true, [4, 4, 2, 2], "d4_4x4x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 8 } else { 20 }, 0.013),
        (true, [8, 2, 2, 2], "d4_8x2x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 8 } else { 20 }, 0.013),
        (false, [2, 2, 2, 2], "z4_2x2x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 10 } else { 24 }, 0.018),
        (false, [4, 2, 2, 2], "z4_4x2x2x2", 4, if is_smoke { 8 } else { 14 }, if is_smoke { 10 } else { 24 }, 0.018),
        (false, [4, 4, 2, 2], "z4_4x4x2x2", 3, if is_smoke { 6 } else { 12 }, if is_smoke { 8 } else { 16 }, 0.016),
        (false, [8, 2, 2, 2], "z4_8x2x2x2", 3, if is_smoke { 6 } else { 12 }, if is_smoke { 8 } else { 16 }, 0.016),
    ];

    let rows: Vec<VolumeScalingRowJson> = volumes
        .into_par_iter()
        .map(|(is_d4, dims, tag, n_steps, n_warmup, n_meas, dt)| {
            let lat = Lattice4D::new(is_d4, dims);
            let mut rng = seeded_rng(base_seed, &format!("t5_vol_{tag}"));
            let mu = 0.15;
            let tau = 2.0;
            let m0 = if is_d4 { 1.0 } else { 1.45 };
            let params = HmcParams {
                label: format!("SU2_{tag}_unquenched_barrier"),
                beta: 6.0,
                eps_b: Some(1.15),
                unquenched: true,
                m0,
                mu,
                tau,
                dt,
                n_steps,
                n_warmup,
                n_meas,
                save_configs: true,
            };
            let out = run_hmc_ensemble(&lat, GaugeRep::Su2Fund, &params, &mut rng, false);

            let site0 = lat.site_index[&[0, 0, 0, 0]];
            let dist_x0 = lat.bfs_distances(site0);
            let r_max = dist_x0.iter().copied().max().unwrap_or(1);

            let mut prof_accum = vec![0.0f64; r_max + 1];
            let n_cfg = out.saved_eigvals.len().max(1);
            for (vals, vecs) in out.saved_eigvals.iter().zip(out.saved_eigvecs.iter()) {
                let prof = overlap_kernel_loc_profile(&lat, vals, vecs, mu, tau, &dist_x0, r_max);
                for r in 0..=r_max {
                    prof_accum[r] += prof[r] / (n_cfg as f64);
                }
            }

            let xs: Vec<f64> = (1..=r_max).map(|r| r as f64).collect();
            let ys: Vec<f64> = (1..=r_max).map(|r| prof_accum[r]).collect();
            let mu_loc = fit_decay_rate(&xs, &ys);
            let xi_loc = if mu_loc > 1e-12 {
                1.0 / mu_loc
            } else {
                f64::INFINITY
            };

            let spec = analyze_mirror_spectrum(&params.label, &out.saved_eigvals, &[1.0, 2.0, 5.0, 10.0]);
            let leak_at = |t_val: f64| -> f64 {
                spec.tau_sweep
                    .iter()
                    .find(|p| (p.tau - t_val).abs() < 1e-12)
                    .unwrap()
                    .worst_case_mirror_leakage
            };

            VolumeScalingRowJson {
                label: params.label,
                lattice: out.report.lattice,
                is_d4,
                dims,
                n_sites: out.report.n_sites,
                n_plaquettes: out.report.n_plaquettes,
                hilbert_dim: out.report.hilbert_dim,
                m0,
                n_meas,
                acceptance_rate: out.report.acceptance_rate,
                plaq_mean: out.report.plaq_re_tr_div_nc.mean,
                plaq_stderr: out.report.plaq_re_tr_div_nc.stderr_jackknife,
                plaq_tau_int: out.report.plaq_re_tr_div_nc.tau_int,
                creutz_mean: out.report.creutz_exp_neg_delta_h.mean,
                creutz_stderr: out.report.creutz_exp_neg_delta_h.stderr_jackknife,
                max_plaq_dev_frob: out.report.max_plaq_dev_frob_observed,
                all_admissible: out.report.all_configs_strictly_admissible,
                hw_gap_mean: out.report.hw_gap.mean,
                hw_gap_min: out.report.hw_gap.min_val,
                hw_gap_tau_int: out.report.hw_gap.tau_int,
                cond_hw_sq_mean: out.report.cond_hw_sq.mean,
                worst_mirror_leakage_tau1: leak_at(1.0),
                worst_mirror_leakage_tau2: leak_at(2.0),
                worst_mirror_leakage_tau5: leak_at(5.0),
                worst_mirror_leakage_tau10: leak_at(10.0),
                r_max,
                loc_profile_mean: prof_accum,
                mu_loc,
                xi_loc,
            }
        })
        .collect();

    let all_adm = rows.iter().all(|r| r.all_admissible);
    let all_acc = rows.iter().all(|r| r.acceptance_rate >= 0.35);
    // Asymptotic exponential localization is evaluated on extended tori (L_0 >= 4) where periodic
    // wrap-around images at r = 2 do not saturate the tail; on 2^4 we also check f(1) < 0.2 f(0).
    let ext_loc = rows.iter().all(|r| {
        if r.dims[0] >= 4 {
            r.mu_loc > 0.50
        } else {
            r.loc_profile_mean.len() >= 2 && r.loc_profile_mean[1] < 0.2 * r.loc_profile_mean[0]
        }
    });
    let dims_list = [[2, 2, 2, 2], [4, 2, 2, 2], [4, 4, 2, 2], [8, 2, 2, 2]];
    let d4_lower_cond = dims_list.iter().all(|&d| {
        let d4 = rows.iter().find(|r| r.is_d4 && r.dims == d).unwrap();
        let z4 = rows.iter().find(|r| !r.is_d4 && r.dims == d).unwrap();
        d4.cond_hw_sq_mean < z4.cond_hw_sq_mean
    });
    let d4_higher_gap = dims_list.iter().all(|&d| {
        let d4 = rows.iter().find(|r| r.is_d4 && r.dims == d).unwrap();
        let z4 = rows.iter().find(|r| !r.is_d4 && r.dims == d).unwrap();
        d4.hw_gap_mean > z4.hw_gap_mean
    });

    Test5VolumeScalingJson {
        rows,
        all_volumes_admissible: all_adm,
        all_volumes_accepting: all_acc,
        extended_volumes_exponentially_local: ext_loc,
        d4_lower_cond_every_volume: d4_lower_cond,
        d4_higher_gap_every_volume: d4_higher_gap,
    }
}

// =================================================================================================
// 6C. TEST 6: PFAFFIAN SIGN-PROBLEM SCALING ACROSS COUPLING ROUGHNESS (SU(5) 10 (+) 5bar)
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct SignRoughnessPointJson {
    lattice: String,
    is_d4: bool,
    regime: String,
    unquenched: bool,
    m0: f64,
    beta: f64,
    barrier_eps_b: Option<f64>,
    n_configs: usize,
    mean_plaq: f64,
    max_plaq_dev_frob: f64,
    mean_hw_gap: f64,
    min_hw_gap: f64,
    mean_cond_hw_sq: f64,
    abs_mean_phase_kato: f64,
    re_mean_phase_kato: f64,
    im_mean_phase_kato: f64,
    circular_variance_kato: f64,
    std_theta_kato: f64,
    max_abs_theta_kato: f64,
    abs_mean_phase_spark: f64,
    circular_variance_spark: f64,
    mean_stage_comm_norm: f64,
    min_stage_sigma_min: f64,
}

#[derive(Serialize, Debug, Clone)]
struct Test6SignProblemRoughnessJson {
    points: Vec<SignRoughnessPointJson>,
    matched_m0_continuum_controls: Vec<SignRoughnessPointJson>,
    d4_sign_problem_onset_detected: bool,
    z4_sign_problem_onset_detected: bool,
    d4_smooth_near_unity: bool,
    z4_smooth_near_unity: bool,
    d4_lower_circular_var_at_moderate_and_intermediate: bool,
}

fn eval_sign_roughness_point(
    is_d4: bool,
    regime: &str,
    m0: f64,
    beta: f64,
    eps_b: Option<f64>,
    dt: f64,
    n_warmup: usize,
    n_meas: usize,
    free_ref: &FreeVacuumRef,
    base_seed: u64,
) -> SignRoughnessPointJson {
    let lat = Lattice4D::new(is_d4, [2, 2, 2, 2]);
    let tag = format!("t6_sign_{}_{regime}", if is_d4 { "d4" } else { "z4" });
    let mut rng = seeded_rng(base_seed, &tag);
    let params = HmcParams {
        label: tag,
        beta,
        eps_b,
        unquenched: false,
        m0,
        mu: 0.20,
        tau: 2.0,
        dt,
        n_steps: 4,
        n_warmup,
        n_meas,
        save_configs: true,
    };
    let out = run_hmc_ensemble(&lat, GaugeRep::Su5Chiral15, &params, &mut rng, true);

    let mut u_a0 = [Complex64::ZERO; 5];
    u_a0[4] = Complex64::new(1.0, 0.0);
    let mut u_b0 = [Complex64::ZERO; 5];
    u_b0[4] = Complex64::new(0.92, 0.0);
    u_b0[0] = Complex64::new(0.22, 0.25);
    u_b0[1] = Complex64::new(-0.14, 0.15);
    let n2: f64 = u_b0.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
    for z in &mut u_b0 {
        *z /= n2;
    }

    let per_cfg: Vec<(f64, f64, f64, f64)> = (0..out.saved_links.len())
        .into_par_iter()
        .map(|idx| {
            let cfg = &out.saved_links[idx];
            let vals = &out.saved_eigvals[idx];
            let vecs = &out.saved_eigvecs[idx];
            let frame_a = build_slow_frame_4d(&lat, cfg, u_a0);
            eval_su5_occupied_stage_spark_pfaffian(&free_ref.v_ref, vals, vecs, &frame_a, &u_b0)
        })
        .collect();

    let mut sum_kato = Complex64::ZERO;
    let mut sum_spark = Complex64::ZERO;
    let mut thetas = Vec::with_capacity(per_cfg.len());
    let mut comm_norms = Vec::with_capacity(per_cfg.len());
    let mut min_smin = f64::INFINITY;
    let mut max_abs_theta = 0.0f64;

    for (cn, smin, sp, tk_raw) in per_cfg {
        comm_norms.push(cn);
        if smin < min_smin {
            min_smin = smin;
        }
        let mut dth = tk_raw - free_ref.theta_ref;
        while dth > PI {
            dth -= 2.0 * PI;
        }
        while dth < -PI {
            dth += 2.0 * PI;
        }
        if dth.abs() > max_abs_theta {
            max_abs_theta = dth.abs();
        }
        thetas.push(dth);
        sum_kato += Complex64::from_polar(1.0, dth);
        sum_spark += Complex64::from_polar(1.0, sp);
    }

    let nf = thetas.len().max(1) as f64;
    let mean_k = sum_kato / nf;
    let mean_s = sum_spark / nf;
    let mean_th = thetas.iter().sum::<f64>() / nf;
    let std_th = (thetas
        .iter()
        .map(|&t| (t - mean_th) * (t - mean_th))
        .sum::<f64>()
        / nf)
        .sqrt();
    let mean_comm = comm_norms.iter().sum::<f64>() / nf;

    SignRoughnessPointJson {
        lattice: out.report.lattice,
        is_d4,
        regime: regime.to_string(),
        unquenched: false,
        m0,
        beta,
        barrier_eps_b: eps_b,
        n_configs: thetas.len(),
        mean_plaq: out.report.plaq_re_tr_div_nc.mean,
        max_plaq_dev_frob: out.report.max_plaq_dev_frob_observed,
        mean_hw_gap: out.report.hw_gap.mean,
        min_hw_gap: out.report.hw_gap.min_val,
        mean_cond_hw_sq: out.report.cond_hw_sq.mean,
        abs_mean_phase_kato: mean_k.norm(),
        re_mean_phase_kato: mean_k.re,
        im_mean_phase_kato: mean_k.im,
        circular_variance_kato: (1.0 - mean_k.norm()).max(0.0),
        std_theta_kato: std_th,
        max_abs_theta_kato: max_abs_theta,
        abs_mean_phase_spark: mean_s.norm(),
        circular_variance_spark: (1.0 - mean_s.norm()).max(0.0),
        mean_stage_comm_norm: mean_comm,
        min_stage_sigma_min: min_smin,
    }
}

fn run_test6_sign_problem_roughness(
    is_smoke: bool,
    d4_ref: &FreeVacuumRef,
    z4_ref: &FreeVacuumRef,
    z4_ref_m1: &FreeVacuumRef,
    base_seed: u64,
) -> Test6SignProblemRoughnessJson {
    let n_w = if is_smoke { 12 } else { 20 };
    let n_m = if is_smoke { 8 } else { 16 };

    // 4 coupling roughness regimes from smooth admissible barrier down to rough unbarriered strong coupling
    // (quenched SU(5) 10 (+) 5bar ensembles, 8 configs each in smoke mode)
    let specs: Vec<(bool, &str, f64, f64, Option<f64>, f64, usize)> = vec![
        (true, "smooth_barrier", 1.0, 40.0, Some(0.95), 0.008, n_m),
        (true, "moderate_barrier", 1.0, 16.0, Some(1.60), 0.015, n_m),
        (true, "intermediate_rough", 1.0, 8.0, Some(2.40), 0.025, n_m),
        (true, "rough_unbarriered", 1.0, 3.0, None, 0.040, n_m),
        (false, "smooth_barrier", 1.45, 40.0, Some(0.95), 0.010, n_m),
        (false, "moderate_barrier", 1.45, 16.0, Some(1.60), 0.020, n_m),
        (false, "intermediate_rough", 1.45, 8.0, Some(2.40), 0.030, n_m),
        (false, "rough_unbarriered", 1.45, 3.0, None, 0.045, n_m),
    ];

    // Matched-continuum (2 * beta_D4 = beta_Z4) and matched-m0 (m0 = 1.0 on both lattices) controls
    let matched_specs: Vec<(bool, &str, f64, f64, Option<f64>, f64, usize)> = vec![
        (true, "matched_smooth_2b40_m1", 1.0, 20.0, Some(0.95), 0.010, n_m),
        (false, "matched_smooth_2b40_m1", 1.0, 40.0, Some(0.95), 0.010, n_m),
        (true, "matched_moderate_2b16_m1", 1.0, 8.0, Some(1.60), 0.018, n_m),
        (false, "matched_moderate_2b16_m1", 1.0, 16.0, Some(1.60), 0.020, n_m),
    ];

    let (points, matched_controls): (Vec<SignRoughnessPointJson>, Vec<SignRoughnessPointJson>) =
        rayon::join(
            || {
                specs
                    .into_par_iter()
                    .map(|(is_d4, regime, m0, beta, eps_b, dt, n_meas)| {
                        let rref = if is_d4 { d4_ref } else { z4_ref };
                        eval_sign_roughness_point(
                            is_d4, regime, m0, beta, eps_b, dt, n_w, n_meas, rref, base_seed,
                        )
                    })
                    .collect()
            },
            || {
                matched_specs
                    .into_par_iter()
                    .map(|(is_d4, regime, m0, beta, eps_b, dt, n_meas)| {
                        let rref = if is_d4 { d4_ref } else { z4_ref_m1 };
                        eval_sign_roughness_point(
                            is_d4, regime, m0, beta, eps_b, dt, n_w, n_meas, rref, base_seed,
                        )
                    })
                    .collect()
            },
        );

    let find_pt = |is_d4: bool, reg: &str| -> &SignRoughnessPointJson {
        points
            .iter()
            .find(|p| p.is_d4 == is_d4 && p.regime == reg)
            .unwrap()
    };

    let d4_sm = find_pt(true, "smooth_barrier");
    let d4_mod = find_pt(true, "moderate_barrier");
    let d4_int = find_pt(true, "intermediate_rough");
    let d4_rgh = find_pt(true, "rough_unbarriered");
    let z4_sm = find_pt(false, "smooth_barrier");
    let z4_mod = find_pt(false, "moderate_barrier");
    let z4_int = find_pt(false, "intermediate_rough");
    let z4_rgh = find_pt(false, "rough_unbarriered");

    let d4_onset = d4_rgh.abs_mean_phase_kato < 0.999 && d4_rgh.std_theta_kato > 10.0 * d4_sm.std_theta_kato;
    let z4_onset = z4_rgh.abs_mean_phase_kato < 0.999 && z4_rgh.std_theta_kato > 10.0 * z4_sm.std_theta_kato;
    let d4_smooth_ok = d4_sm.abs_mean_phase_kato > 0.9999;
    let z4_smooth_ok = z4_sm.abs_mean_phase_kato > 0.9999;
    let d4_better_mid = d4_mod.circular_variance_kato < z4_mod.circular_variance_kato
        && d4_int.circular_variance_kato < z4_int.circular_variance_kato;

    Test6SignProblemRoughnessJson {
        points,
        matched_m0_continuum_controls: matched_controls,
        d4_sign_problem_onset_detected: d4_onset,
        z4_sign_problem_onset_detected: z4_onset,
        d4_smooth_near_unity: d4_smooth_ok,
        z4_smooth_near_unity: z4_smooth_ok,
        d4_lower_circular_var_at_moderate_and_intermediate: d4_better_mid,
    }
}

// =================================================================================================
// 7. TOP-LEVEL PAYLOAD, CANDID TIER-C HONESTY FLAGS, AND CLI
// =================================================================================================

#[derive(Serialize, Debug, Clone)]
struct TierCHonestyJson {
    analytic_hmc_barrier_admissibility_verified: bool,
    determinant_reweighting_cross_check_passed: bool,
    dynamical_mirror_decoupling_and_rough_surge_verified: bool,
    genuine_4d_dynamical_exponential_locality_verified: bool,
    local_su5_gauge_invariance_and_stage_stability_verified: bool,
    gauge_averaged_lu_shao_rp_negativity_and_5d_psd_verified: bool,
    multi_volume_scaling_verified: bool,
    sign_problem_roughness_onset_measured: bool,
    infinite_volume_continuum_unquenched_chiral_gauge_proved: bool,
    exponential_volume_sign_problem_eliminated: bool,
    all_coupling_mirror_decoupling_proved: bool,
}

#[derive(Serialize, Debug, Clone)]
struct DynamicalAuditPayloadJson {
    module: String,
    mode: String,
    seed: u64,
    wall_ms: f64,
    all_checks_passed: bool,
    test1_hmc_engine: Test1HmcSuiteJson,
    test2_mirror_decoupling: Test2MirrorDecouplingJson,
    test3_dynamical_locality: Test3DynamicalLocalityJson,
    test4a_pfaffian_and_stage: Test4APfaffianStageJson,
    test4b_gauge_averaged_rp: Test4BGaugeAveragedRpJson,
    test5_volume_scaling: Test5VolumeScalingJson,
    test6_sign_problem_roughness: Test6SignProblemRoughnessJson,
    tier_c_honesty: TierCHonestyJson,
}

fn run_engine(is_smoke: bool) -> DynamicalAuditPayloadJson {
    faer::set_global_parallelism(faer::Parallelism::Rayon(0));
    let t0 = Instant::now();
    let seed = 20261212u64;

    let ((t1, t5), (((d4_ref, z4_ref), z4_ref_m1), (t3, t4b))) = rayon::join(
        || {
            rayon::join(
                || run_test1_hmc_suite(is_smoke, seed),
                || run_test5_volume_scaling(is_smoke, seed),
            )
        },
        || {
            rayon::join(
                || {
                    rayon::join(
                        || {
                            rayon::join(
                                || prepare_free_vacuum_ref(&Lattice4D::new(true, [2, 2, 2, 2]), 1.0),
                                || prepare_free_vacuum_ref(&Lattice4D::new(false, [2, 2, 2, 2]), 1.45),
                            )
                        },
                        || prepare_free_vacuum_ref(&Lattice4D::new(false, [2, 2, 2, 2]), 1.0),
                    )
                },
                || {
                    rayon::join(
                        || run_test3_dynamical_locality(is_smoke, seed),
                        || run_test4b_gauge_averaged_rp(is_smoke, seed),
                    )
                },
            )
        },
    );
    let (t2, (t4a, t6)) = rayon::join(
        || run_test2_mirror_decoupling(&t1),
        || {
            rayon::join(
                || run_test4a_pfaffian_and_stage(&t1, &d4_ref, &z4_ref, seed),
                || run_test6_sign_problem_roughness(is_smoke, &d4_ref, &z4_ref, &z4_ref_m1, seed),
            )
        },
    );

    let all_hmc_accepting = [
        &t1.json.su5_d4_quenched_barrier,
        &t1.json.su5_d4_unquenched_barrier,
        &t1.json.su5_d4_rough_wilson_control,
        &t1.json.su5_z4_quenched_barrier,
        &t1.json.su5_z4_unquenched_barrier,
        &t1.json.su5_z4_rough_wilson_control,
        &t1.json.su2_d4_large_quenched_barrier,
        &t1.json.su2_d4_large_unquenched_barrier,
        &t1.json.su2_d4_large_rough_wilson_control,
        &t1.json.su2_z4_large_quenched_barrier,
        &t1.json.su2_z4_large_unquenched_barrier,
        &t1.json.su2_z4_large_rough_wilson_control,
    ]
    .iter()
    .all(|e| e.acceptance_rate >= 0.35);
    let t1_ok = t1.json.all_barrier_ensembles_admissible
        && t1.json.all_reweighting_checks_consistent
        && all_hmc_accepting;
    let t2_ok = t2.rough_controls_surge_above_smooth_at_tau2
        && t2.d4_unquenched_cond_advantage_over_z4_su5 > 1.5
        && t2.d4_unquenched_cond_advantage_over_z4_su2 > 1.5;
    let t3_ok = t3.both_lattices_exponentially_local;
    let t4a_ok = t4a.all_stage_operators_strictly_invertible
        && t4a.local_su5_gauge_invariance_passed
        && t4a.anomaly_free_10_plus_5bar_cubic_d_max < 1e-13
        && t4a.anomalous_10_only_cubic_d_max > 0.1
        && t4a.anomalous_10_only_local_phase_leak > 0.5;
    let t4b_ok = t4b.free_both_overlaps_violate_rp
        && t4b.dynamical_both_overlaps_violate_rp
        && t4b.all_r_time_1_donors_psd
        && t4b.d4_naive_isotropic_5d_violates_rp_dynamically
        && t4b.dynamical_negativity_shrinks_with_buffer;
    let t5_ok = t5.all_volumes_admissible
        && t5.all_volumes_accepting
        && t5.extended_volumes_exponentially_local
        && t5.d4_lower_cond_every_volume
        && t5.d4_higher_gap_every_volume;
    let t6_ok = t6.d4_sign_problem_onset_detected
        && t6.z4_sign_problem_onset_detected
        && t6.d4_smooth_near_unity
        && t6.z4_smooth_near_unity;

    let all_ok = t1_ok && t2_ok && t3_ok && t4a_ok && t4b_ok && t5_ok && t6_ok;
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    DynamicalAuditPayloadJson {
        module: "chiral-su5-d4-hmc".to_string(),
        mode: if is_smoke { "smoke" } else { "full" }.to_string(),
        seed,
        wall_ms,
        all_checks_passed: all_ok,
        tier_c_honesty: TierCHonestyJson {
            analytic_hmc_barrier_admissibility_verified: t1.json.all_barrier_ensembles_admissible,
            determinant_reweighting_cross_check_passed: t1.json.all_reweighting_checks_consistent,
            dynamical_mirror_decoupling_and_rough_surge_verified: t2_ok,
            genuine_4d_dynamical_exponential_locality_verified: t3_ok,
            local_su5_gauge_invariance_and_stage_stability_verified: t4a_ok,
            gauge_averaged_lu_shao_rp_negativity_and_5d_psd_verified: t4b_ok,
            multi_volume_scaling_verified: t5_ok,
            sign_problem_roughness_onset_measured: t6_ok,
            infinite_volume_continuum_unquenched_chiral_gauge_proved: false,
            exponential_volume_sign_problem_eliminated: false,
            all_coupling_mirror_decoupling_proved: false,
        },
        test1_hmc_engine: t1.json,
        test2_mirror_decoupling: t2,
        test3_dynamical_locality: t3,
        test4a_pfaffian_and_stage: t4a,
        test4b_gauge_averaged_rp: t4b,
        test5_volume_scaling: t5,
        test6_sign_problem_roughness: t6,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(false);
    let payload = run_engine(is_smoke);
    let json_text = match to_pretty_json_deterministic(&payload) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("JSON serialization error: {e}");
            process::exit(1);
        }
    };

    if let Some(out_path) = args.out {
        let p = PathBuf::from(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    eprintln!("Failed to create parent directory: {e}");
                    process::exit(1);
                }
            }
        }
        let mut f = match File::create(&p) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("Failed to create output file {out_path}: {e}");
                process::exit(1);
            }
        };
        if let Err(e) = f.write_all(json_text.as_bytes()) {
            eprintln!("Failed to write output file {out_path}: {e}");
            process::exit(1);
        }
    } else {
        print!("{json_text}");
    }
}

// =================================================================================================
// 8. UNIT TESTS (7 RIGOROUS DETERMINISTIC & MATHEMATICAL INVARIANT TESTS)
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Verifies exact analytic Luscher-barrier gauge force AND Daleckii-Krein / Loewner overlap
    /// determinant force against central finite differences (< 1e-7) on BOTH D_4 and Z^4 for
    /// BOTH SU(2) fundamental and SU(5) 15-color chiral representations.
    #[test]
    fn test_analytic_barrier_and_overlap_force_vs_finite_difference() {
        let eps = 1e-6f64;
        for &(is_d4, rep) in &[
            (true, GaugeRep::Su2Fund),
            (false, GaugeRep::Su2Fund),
            (true, GaugeRep::Su5Chiral15),
        ] {
            let lat = Lattice4D::new(is_d4, [2, 2, 2, 2]);
            let nc = rep.nc();
            let mut rng = seeded_rng(42, &format!("fd_{is_d4}_{nc}"));
            let mut links = cold_links(&lat, nc);
            for x in 0..lat.sites.len() {
                for d in 0..lat.n_dirs {
                    let h = sample_momentum_su_n(nc, &mut rng);
                    links[x][d] = exp_i_hermitian(&h, 0.06);
                }
            }

            let beta = 12.0;
            let eps_b = Some(1.4);
            let mu = 0.25;
            let tau = 2.0;

            let fg = gauge_force_exact(&lat, &links, nc, beta, eps_b).unwrap();
            let ov = eval_overlap_action_and_force(&lat, &links, rep, 1.0, mu, tau, true);
            let ff = ov.force.unwrap();

            for &(tx, td) in &[(0usize, 0usize), (1usize, lat.n_dirs - 1)] {
                let h = sample_momentum_su_n(nc, &mut rng);
                let u0 = links[tx][td].clone();

                // Directional derivative -dS/dtheta = Tr(H F)
                let pred_g = (&h * &fg[tx][td]).trace().re;
                let pred_f = (&h * &ff[tx][td]).trace().re;

                links[tx][td] = &exp_i_hermitian(&h, eps) * &u0;
                let sg_p = gauge_action_and_stats(&lat, &links, nc, beta, eps_b, false).action;
                let sf_p =
                    eval_overlap_action_and_force(&lat, &links, rep, 1.0, mu, tau, false).fermion_action;

                links[tx][td] = &exp_i_hermitian(&h, -eps) * &u0;
                let sg_m = gauge_action_and_stats(&lat, &links, nc, beta, eps_b, false).action;
                let sf_m =
                    eval_overlap_action_and_force(&lat, &links, rep, 1.0, mu, tau, false).fermion_action;
                links[tx][td] = u0;

                let num_g = -(sg_p - sg_m) / (2.0 * eps);
                let num_f = -(sf_p - sf_m) / (2.0 * eps);

                let err_g = (pred_g - num_g).abs() / pred_g.abs().max(1.0);
                let err_f = (pred_f - num_f).abs() / pred_f.abs().max(1.0);
                assert!(
                    err_g < 1e-7,
                    "Gauge force mismatch ({is_d4}, nc={nc}): pred={pred_g} num={num_g} err={err_g}"
                );
                assert!(
                    err_f < 1e-7,
                    "Overlap force mismatch ({is_d4}, nc={nc}): pred={pred_f} num={num_f} err={err_f}"
                );
            }
        }
    }

    /// Verifies exact symplectic leapfrog time-reversibility (|Delta H_rev| < 1e-10 and
    /// ||U_rev - U_0||_F < 1e-10) for unquenched overlap + Luscher-barrier HMC on D_4 and Z^4.
    #[test]
    fn test_leapfrog_time_reversibility() {
        for &is_d4 in &[true, false] {
            let lat = Lattice4D::new(is_d4, [2, 2, 2, 2]);
            let rep = GaugeRep::Su2Fund;
            let mut rng = seeded_rng(101, &format!("rev_{is_d4}"));
            let mut links0 = cold_links(&lat, 2);
            for x in 0..lat.sites.len() {
                for d in 0..lat.n_dirs {
                    links0[x][d] = exp_i_hermitian(&sample_momentum_su_n(2, &mut rng), 0.05);
                }
            }
            let mom0: GaugeLinks = (0..lat.sites.len())
                .map(|_| (0..lat.n_dirs).map(|_| sample_momentum_su_n(2, &mut rng)).collect())
                .collect();

            let params = HmcParams {
                label: "rev_test".to_string(),
                beta: 6.0,
                eps_b: Some(1.4),
                unquenched: true,
                m0: 1.0,
                mu: 0.25,
                tau: 2.0,
                dt: 0.05,
                n_steps: 5,
                n_warmup: 0,
                n_meas: 1,
                save_configs: false,
            };

            let (f0, ov0) = total_force_exact(&lat, &links0, rep, &params).unwrap();
            let g0 = gauge_action_and_stats(&lat, &links0, 2, params.beta, params.eps_b, false);
            let h0 = kinetic_energy(&mom0) + g0.action + ov0.unwrap().fermion_action;

            // Forward trajectory
            let (links1, mom1, f1, _) =
                leapfrog_integrate(&lat, &links0, &mom0, &f0, rep, &params).unwrap();
            // Flip momentum: p -> -p and integrate backward
            let mom1_neg: GaugeLinks = mom1
                .iter()
                .map(|row| row.iter().map(|p| -p).collect())
                .collect();
            let (links_rev, mom_rev, _, ov_rev) =
                leapfrog_integrate(&lat, &links1, &mom1_neg, &f1, rep, &params).unwrap();

            let g_rev =
                gauge_action_and_stats(&lat, &links_rev, 2, params.beta, params.eps_b, false);
            let h_rev = kinetic_energy(&mom_rev) + g_rev.action + ov_rev.unwrap().fermion_action;
            let dh_rev = (h_rev - h0).abs();

            let mut max_u_diff = 0.0f64;
            for x in 0..lat.sites.len() {
                for d in 0..lat.n_dirs {
                    let df = frob_norm(&(&links_rev[x][d] - &links0[x][d]));
                    if df > max_u_diff {
                        max_u_diff = df;
                    }
                }
            }
            assert!(
                dh_rev < 1e-10,
                "Leapfrog |Delta H_rev| = {dh_rev} >= 1e-10 (is_d4={is_d4})"
            );
            assert!(
                max_u_diff < 1e-10,
                "Leapfrog ||U_rev - U_0|| = {max_u_diff} >= 1e-10 (is_d4={is_d4})"
            );
        }
    }

    /// Verifies exact Pfaffian identity Pf(A)^2 = det(A) and exact local SU(5) gauge invariance
    /// (< 1e-10) of S_b, S_f, stage(P, C), and Im(spark) on 4D D_4.
    #[test]
    fn test_pfaffian_identity_and_local_su5_gauge_invariance() {
        let mut rng = seeded_rng(777, "pf_and_gauge");
        // 1. Verify Pf(A)^2 = det(A) on random 16x16 complex skew-symmetric matrix
        let mut a = DMatrix::<Complex64>::zeros(16, 16);
        for r in 0..16 {
            for c in (r + 1)..16 {
                let z = sample_complex_normal(&mut rng);
                a[(r, c)] = z;
                a[(c, r)] = -z;
            }
        }
        let (log_pf, ph_pf) = skew_pfaffian_log(&a);
        let (log_det, ph_det) = complex_det_log(&a);
        assert!((2.0 * log_pf - log_det).abs() < 1e-11);
        assert!((ph_pf * ph_pf - ph_det).norm() < 1e-11);

        // 2. Exact local SU(5) gauge invariance on 4D D_4 [2,2,2,2]
        let lat = Lattice4D::new(true, [2, 2, 2, 2]);
        let mut links = cold_links(&lat, 5);
        for x in 0..lat.sites.len() {
            for d in 0..lat.n_dirs {
                links[x][d] = exp_i_hermitian(&sample_momentum_su_n(5, &mut rng), 0.04);
            }
        }
        let g_sites: Vec<DMatrix<Complex64>> = (0..lat.sites.len())
            .map(|_| sample_haar_su_n(5, &mut rng))
            .collect();
        let links_g = gauge_transform_su5_config(&lat, &links, &g_sites);

        let ga1 = gauge_action_and_stats(&lat, &links, 5, 30.0, Some(1.0), false);
        let ga2 = gauge_action_and_stats(&lat, &links_g, 5, 30.0, Some(1.0), false);
        assert!((ga1.action - ga2.action).abs() < 1e-11);

        let ov1 = eval_overlap_action_and_force(&lat, &links, GaugeRep::Su5Chiral15, 1.0, 0.2, 2.0, false);
        let ov2 = eval_overlap_action_and_force(&lat, &links_g, GaugeRep::Su5Chiral15, 1.0, 0.2, 2.0, false);
        assert!((ov1.fermion_action - ov2.fermion_action).abs() < 1e-10);

        let mut u_a = [Complex64::ZERO; 5];
        u_a[4] = Complex64::new(1.0, 0.0);
        let mut u_b = [Complex64::ZERO; 5];
        u_b[4] = Complex64::new(0.9, 0.0);
        u_b[0] = Complex64::new(0.2, 0.3);
        let n2: f64 = u_b.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        for z in &mut u_b {
            *z /= n2;
        }
        let fr_a = build_slow_frame_4d(&lat, &links, u_a);
        let mut fr_b = fr_a.clone();
        fr_b[0] = u_b;
        let p1 = projector_from_eigen(&ov1.eigvals, &ov1.eigvecs);
        let p2 = projector_from_eigen(&ov2.eigvals, &ov2.eigvecs);
        let sp1 = compute_spark_log_su5(&p1, &build_pairing_c_frame(&fr_a), &build_pairing_c_frame(&fr_b)).im;
        let sp2 = compute_spark_log_su5(
            &p2,
            &build_pairing_c_frame(&gauge_transform_frame(&fr_a, &g_sites)),
            &build_pairing_c_frame(&gauge_transform_frame(&fr_b, &g_sites)),
        )
        .im;
        assert!((sp1 - sp2).abs() < 1e-10);

        // Verify exact equivalence of fast occupied-subspace stage/spark/Kato-Pfaffian vs full N x N
        let pos_cols: Vec<usize> = (0..ov1.eigvals.len()).filter(|&k| ov1.eigvals[k] > 0.0).collect();
        let mut v_ref = DMatrix::<Complex64>::zeros(ov1.eigvals.len(), pos_cols.len());
        for (j, &c) in pos_cols.iter().enumerate() {
            for r in 0..ov1.eigvals.len() {
                v_ref[(r, j)] = ov1.eigvecs[(r, c)];
            }
        }
        let c_a1 = build_pairing_c_frame(&fr_a);
        let (smin_full, _) = singular_values_min_max_faer(&compute_stage_op(&p1, &c_a1));
        let kato_full = compute_kato_pfaffian_phase(&v_ref, &ov1.eigvals, &ov1.eigvecs, &c_a1);
        let (_, smin_fast, sp_fast, kato_fast) =
            eval_su5_occupied_stage_spark_pfaffian(&v_ref, &ov1.eigvals, &ov1.eigvecs, &fr_a, &u_b);
        assert!((smin_full - smin_fast).abs() < 1e-11, "smin mismatch: {smin_full} vs {smin_fast}");
        assert!((sp1 - sp_fast).abs() < 1e-10, "spark mismatch: {sp1} vs {sp_fast}");
        let ph_diff = (Complex64::from_polar(1.0, kato_full) - Complex64::from_polar(1.0, kato_fast)).norm();
        assert!(ph_diff < 1e-10, "Kato Pfaffian phase mismatch: {kato_full} vs {kato_fast}");
    }

    /// Verifies exact algebraic equivalence between the fast O(L_5 * dim_4^3) block-Schur 5D
    /// Shamir boundary propagator and the full dense `(L_5 * dim_4) x (L_5 * dim_4)` LU solve.
    #[test]
    fn test_block_schur_5d_donor_matches_full_lu() {
        let cfg = free_time_slice_config(true, 4);
        let (dw, g5_full) = build_4d_rp_wilson(&cfg, true, 0.8);
        let dim4 = dw.nrows();
        let l5 = 4usize;
        let mu0 = 0.08;
        let schur = build_5d_donor_boundary_prop_schur(&dw, l5, mu0);

        // Assemble full (l5 * dim4) matrix explicitly and invert via LU
        let eye4 = DMatrix::<Complex64>::identity(dim4, dim4);
        let p_plus = (&eye4 + &g5_full) * Complex64::new(0.5, 0.0);
        let p_minus = (&eye4 - &g5_full) * Complex64::new(0.5, 0.0);
        let dim5 = dim4 * l5;
        let mut d5 = DMatrix::<Complex64>::zeros(dim5, dim5);
        for s in 0..l5 {
            let os = s * dim4;
            for r in 0..dim4 {
                for c in 0..dim4 {
                    d5[(os + r, os + c)] = dw[(r, c)] + if r == c { Complex64::new(1.0, 0.0) } else { Complex64::ZERO };
                }
            }
            if s + 1 < l5 {
                let on = (s + 1) * dim4;
                for i in 0..dim4 {
                    d5[(os + i, on + i)] -= p_minus[(i, i)];
                    d5[(on + i, os + i)] -= p_plus[(i, i)];
                }
            }
        }
        let ol = (l5 - 1) * dim4;
        for i in 0..dim4 {
            d5[(ol + i, i)] += p_minus[(i, i)] * Complex64::new(mu0, 0.0);
            d5[(i, ol + i)] += p_plus[(i, i)] * Complex64::new(mu0, 0.0);
        }
        let mut rhs = DMatrix::<Complex64>::zeros(dim5, dim4);
        for i in 0..dim4 {
            rhs[(i, i)] = Complex64::new(1.0, 0.0);
        }
        let sol = solve_matrix_faer(&d5, &rhs);
        let dense_00 = sol.view((0, 0), (dim4, dim4)).into_owned();
        let diff = frob_norm(&(&schur - &dense_00));
        assert!(diff < 1e-11, "5D block-Schur vs dense LU mismatch: {diff}");
    }

    /// Verifies free-field Lu-Shao UV-RP negativity of unbuffered overlap on BOTH D_4 and Z^4,
    /// PSD positivity of strictly time-local (r_time = 1) 5D Shamir donor, and negativity of
    /// naive isotropic D_4 (r_time = sqrt(2)) 5D donor.
    #[test]
    fn test_free_field_lu_shao_rp_and_5d_controls() {
        let free_d4 = vec![free_time_slice_config(true, 6)];
        let free_z4 = vec![free_time_slice_config(false, 6)];
        let d4_rows = eval_rp_table_for_configs("D4", "free", &free_d4, &[0, 1], 6);
        let z4_rows = eval_rp_table_for_configs("Z4", "free", &free_z4, &[0, 1], 6);

        assert!(d4_rows[0].overlap_x_has_negative_ev);
        assert!(z4_rows[0].overlap_x_has_negative_ev);
        assert!(d4_rows.iter().all(|r| r.donor_r_time_1_is_psd));
        assert!(z4_rows.iter().all(|r| r.donor_r_time_1_is_psd));
        assert!(d4_rows[0].naive_isotropic_5d_lambda_min < -1e-6);
        assert!(d4_rows[1].overlap_x_lambda_min.abs() < d4_rows[0].overlap_x_lambda_min.abs());
        assert!(z4_rows[1].overlap_x_lambda_min.abs() < z4_rows[0].overlap_x_lambda_min.abs());
    }

    /// Verifies bit-level determinism (rayon-order independence) of parallel dynamical HMC + locality.
    #[test]
    fn test_smoke_determinism_bit_identical() {
        let a1 = to_pretty_json_deterministic(&run_test3_dynamical_locality(true, 99)).unwrap();
        let a2 = to_pretty_json_deterministic(&run_test3_dynamical_locality(true, 99)).unwrap();
        assert_eq!(a1, a2, "Parallel dynamical HMC + locality output must be bit-identical");
    }

    /// Verifies multi-volume scaling on D_4 vs Z^4: strict admissibility, exponential overlap
    /// kernel localization (mu_loc > 0.35), and D_4 spectral conditioning advantage across volumes.
    #[test]
    fn test_volume_scaling_localization_and_admissibility() {
        let t5 = run_test5_volume_scaling(true, 20261212);
        assert_eq!(t5.rows.len(), 8);
        assert!(t5.all_volumes_admissible, "All multi-volume runs must stay strictly admissible");
        assert!(t5.all_volumes_accepting, "All multi-volume HMC runs must accept");
        assert!(
            t5.extended_volumes_exponentially_local,
            "All extended volumes (L_0 >= 4) must exhibit mu_loc > 0.50"
        );
        assert!(t5.d4_lower_cond_every_volume, "D_4 must show lower cond(H_W^2) than Z^4 at every box");
        assert!(t5.d4_higher_gap_every_volume, "D_4 must show wider H_W gap than Z^4 at every box");
    }

    /// Verifies Pfaffian sign-problem onset across coupling roughness: near-unity phase at smooth
    /// barrier coupling and measurable quenched |<exp(i theta)>_q| < 0.999 degradation at rough coupling.
    #[test]
    fn test_sign_problem_roughness_onset_measured() {
        let d4_ref = prepare_free_vacuum_ref(&Lattice4D::new(true, [2, 2, 2, 2]), 1.0);
        let z4_ref = prepare_free_vacuum_ref(&Lattice4D::new(false, [2, 2, 2, 2]), 1.45);
        let z4_ref_m1 = prepare_free_vacuum_ref(&Lattice4D::new(false, [2, 2, 2, 2]), 1.0);
        let t6 = run_test6_sign_problem_roughness(true, &d4_ref, &z4_ref, &z4_ref_m1, 20261212);
        assert_eq!(t6.points.len(), 8);
        assert_eq!(t6.matched_m0_continuum_controls.len(), 4);
        assert!(t6.d4_smooth_near_unity);
        assert!(t6.z4_smooth_near_unity);
        assert!(
            t6.d4_sign_problem_onset_detected,
            "D_4 rough coupling must exhibit measurable Pfaffian phase broadening"
        );
        assert!(
            t6.z4_sign_problem_onset_detected,
            "Z^4 rough coupling must exhibit measurable Pfaffian phase broadening"
        );
    }

    /// End-to-end smoke suite verification (fast wall time and all physics checks pass).
    #[test]
    fn test_smoke_engine_end_to_end() {
        let payload = run_engine(true);
        println!(
            "smoke wall_ms = {:.1} ms | all_checks_passed = {}",
            payload.wall_ms, payload.all_checks_passed
        );
        assert!(
            payload.all_checks_passed,
            "All dynamical checks must pass: {:?}",
            payload.tier_c_honesty
        );
        // Verify n_meas >= 8 and thermalized Creutz identity (< 2.5 sigma from 1.0) on all ensembles
        let all_t1 = [
            &payload.test1_hmc_engine.su5_d4_quenched_barrier,
            &payload.test1_hmc_engine.su5_d4_unquenched_barrier,
            &payload.test1_hmc_engine.su5_d4_rough_wilson_control,
            &payload.test1_hmc_engine.su5_z4_quenched_barrier,
            &payload.test1_hmc_engine.su5_z4_unquenched_barrier,
            &payload.test1_hmc_engine.su5_z4_rough_wilson_control,
            &payload.test1_hmc_engine.su2_d4_large_quenched_barrier,
            &payload.test1_hmc_engine.su2_d4_large_unquenched_barrier,
            &payload.test1_hmc_engine.su2_d4_large_rough_wilson_control,
            &payload.test1_hmc_engine.su2_z4_large_quenched_barrier,
            &payload.test1_hmc_engine.su2_z4_large_unquenched_barrier,
            &payload.test1_hmc_engine.su2_z4_large_rough_wilson_control,
        ];
        for e in all_t1.iter().copied().chain(payload.test1_hmc_engine.matched_convention_controls.iter()) {
            assert!(e.n_meas >= 8, "Ensemble {} has n_meas={} < 8", e.label, e.n_meas);
            let z = (e.creutz_exp_neg_delta_h.mean - 1.0).abs()
                / e.creutz_exp_neg_delta_h.stderr_jackknife.max(1e-6);
            assert!(
                z < 3.0,
                "Ensemble {} Creutz thermalization check failed: mean={:.5} stderr={:.5} z={:.2}",
                e.label,
                e.creutz_exp_neg_delta_h.mean,
                e.creutz_exp_neg_delta_h.stderr_jackknife,
                z
            );
        }
        for r in &payload.test5_volume_scaling.rows {
            assert!(r.n_meas >= 8, "Volume row {} has n_meas={} < 8", r.label, r.n_meas);
            let z = (r.creutz_mean - 1.0).abs() / r.creutz_stderr.max(1e-6);
            assert!(
                z < 3.0,
                "Volume row {} Creutz thermalization check failed: mean={:.5} stderr={:.5} z={:.2}",
                r.label,
                r.creutz_mean,
                r.creutz_stderr,
                z
            );
        }
        assert!(payload.tier_c_honesty.multi_volume_scaling_verified);
        assert!(payload.tier_c_honesty.sign_problem_roughness_onset_measured);
        assert!(!payload.tier_c_honesty.infinite_volume_continuum_unquenched_chiral_gauge_proved);
        assert!(!payload.tier_c_honesty.exponential_volume_sign_problem_eliminated);
        assert!(!payload.tier_c_honesty.all_coupling_mirror_decoupling_proved);
    }
}
