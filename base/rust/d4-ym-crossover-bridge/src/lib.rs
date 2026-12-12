#![forbid(unsafe_code)]
#![deny(warnings)]

//! `D_4` Yang-Mills Crossover Bridge via Hurwitz Prime Blocking.
//!
//! Pure-Rust, deterministic (`ChaCha20Rng`) verification and head-to-head comparison of:
//! 1. Gauge-covariant `SU(2)` and `SU(3)` link blocking on a 4D `D_4` torus along the norm-5
//!    Hurwitz sublattice `M_{q_5} D_4` (`q_5 = 1 + 2i`, `det = 25 = 1 + 24`, scale `sqrt(5)`,
//!    irrational `SO(4)` rotation angle `atan(2)`).
//! 2. Exact strong-coupling Kotecky-Preiss / Dobrushin thresholds `beta_strong` (via the exact
//!    `SU(2)` character ratio `u_1(beta) = I_2(beta) / I_1(beta)` and character excess
//!    `Phi(beta)`) vs weak-coupling Balaban small-field Peierls thresholds `beta_weak` on
//!    3-edge `D_4` triangle plaquettes versus 4-edge `Z^4` square plaquettes.
//! 3. Matched-continuum-coupling `SU(2)` Kennedy-Pendleton heat-bath + over-relaxation Monte Carlo
//!    across the crossover band on `D_4` (`625 -> 25` via Hurwitz norm-5 blocking) versus `Z^4`
//!    (`1296 -> 81` via factor-2 Swendsen blocking), measuring plaquette expectations, specific
//!    heat, RG-blocked effective couplings `beta_eff(beta)`, thin-vortex density, Creutz string
//!    tension proxies, and equal-area Wilson-loop rotational isotropy.
//! 4. Candid `tier_c_honesty` scope boundaries explicitly marking that neither the continuum 4D
//!    Yang-Mills mass gap nor the analytic intermediate crossover window `[beta_strong, beta_weak]`
//!    is closed here.

use base::cli::RunArgs;
use base::d4::d4_pos_roots_12;
use base::json::to_pretty_json_deterministic;
use base::quat::Quat;
use base::rng::DetRng;
use clap::Parser;
use nalgebra::{Matrix3, Matrix4};
use num_complex::Complex64;
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::{E, PI};
use std::fs::{self, File};
use std::io::Write;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

// =================================================================================================
// 1. QUATERNION / SU(2) AND MATRIX3 / SU(3) LINEAR ALGEBRA & SAMPLING
// =================================================================================================

#[inline]
fn q_zero() -> Quat {
    Quat::new(0.0, 0.0, 0.0, 0.0)
}

#[inline]
fn q_add(a: Quat, b: Quat) -> Quat {
    Quat::new(a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z)
}

#[inline]
fn q_sub(a: Quat, b: Quat) -> Quat {
    Quat::new(a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z)
}

#[inline]
fn q_scale(a: Quat, s: f64) -> Quat {
    Quat::new(a.w * s, a.x * s, a.y * s, a.z * s)
}

#[inline]
fn q_frob_dist(a: Quat, b: Quat) -> f64 {
    // Frobenius distance of 2x2 SU(2) matrices is sqrt(2) * quaternion Euclidean distance.
    let d = q_sub(a, b);
    (2.0 * d.norm_sq()).sqrt()
}

#[inline]
fn uniform_open(rng: &mut DetRng) -> f64 {
    let u = rng.next_f64();
    u.clamp(1e-15, 1.0 - 1e-15)
}

fn random_haar_su2(rng: &mut DetRng) -> Quat {
    loop {
        let x1 = 2.0 * uniform_open(rng) - 1.0;
        let x2 = 2.0 * uniform_open(rng) - 1.0;
        let s1 = x1 * x1 + x2 * x2;
        if s1 >= 1.0 {
            continue;
        }
        let x3 = 2.0 * uniform_open(rng) - 1.0;
        let x4 = 2.0 * uniform_open(rng) - 1.0;
        let s2 = x3 * x3 + x4 * x4;
        if s2 >= 1.0 {
            continue;
        }
        let f = ((1.0 - s1) / s2).sqrt();
        return Quat::new(x1, x2, x3 * f, x4 * f).normalized();
    }
}

/// Exact Kennedy-Pendleton `SU(2)` heat-bath sampler for `P(R) ~ exp(alpha * R.w) dR`.
fn sample_su2_kp(alpha: f64, rng: &mut DetRng) -> Quat {
    let x0 = if alpha < 0.05 {
        loop {
            let cand = 2.0 * uniform_open(rng) - 1.0;
            let w = (1.0 - cand * cand).max(0.0).sqrt() * (alpha * (cand - 1.0)).exp();
            if uniform_open(rng) <= w {
                break cand;
            }
        }
    } else {
        loop {
            let r1 = uniform_open(rng);
            let r2 = uniform_open(rng);
            let r3 = uniform_open(rng);
            let c = (2.0 * PI * r2).cos();
            let lam_sq = -(r1.ln() + c * c * r3.ln()) / (2.0 * alpha);
            if lam_sq > 1.0 {
                continue;
            }
            let r4 = uniform_open(rng);
            if r4 * r4 <= 1.0 - lam_sq {
                break 1.0 - 2.0 * lam_sq;
            }
        }
    };
    let r = (1.0 - x0 * x0).max(0.0).sqrt();
    let cos_th = 2.0 * uniform_open(rng) - 1.0;
    let sin_th = (1.0 - cos_th * cos_th).max(0.0).sqrt();
    let phi = 2.0 * PI * uniform_open(rng);
    Quat::new(x0, r * sin_th * phi.cos(), r * sin_th * phi.sin(), r * cos_th).normalized()
}

fn box_muller_complex(rng: &mut DetRng) -> Complex64 {
    let u1 = uniform_open(rng);
    let u2 = uniform_open(rng);
    let r = (-2.0 * u1.ln()).sqrt();
    let th = 2.0 * PI * u2;
    Complex64::new(r * th.cos(), r * th.sin())
}

fn mat3_det(m: &Matrix3<Complex64>) -> Complex64 {
    m[(0, 0)] * (m[(1, 1)] * m[(2, 2)] - m[(1, 2)] * m[(2, 1)])
        - m[(0, 1)] * (m[(1, 0)] * m[(2, 2)] - m[(1, 2)] * m[(2, 0)])
        + m[(0, 2)] * (m[(1, 0)] * m[(2, 1)] - m[(1, 1)] * m[(2, 0)])
}

/// Gauge-covariant polar projection `Pi_{SU(3)}(W) = (det V)^{-1/3} V`, where `V = W (W^dagger W)^{-1/2}`
/// is computed via scaled Newton-Schulz polar iteration `V_{k+1} = (1/2) V_k (3 I - V_k^dagger V_k)`.
/// Since `||Omega_0 W Omega_1^dagger||_F = ||W||_F` and every iteration commutes with left/right
/// unitary multiplication while `det(Omega_0 V Omega_1^dagger) = det(V)` for `Omega_0, Omega_1 in SU(3)`,
/// the projection is strictly gauge-covariant to machine precision.
fn project_su3_covariant(w: &Matrix3<Complex64>) -> Matrix3<Complex64> {
    let norm = w.norm();
    let eye = Matrix3::<Complex64>::identity();
    let mut v = if norm > 1e-15 {
        *w / Complex64::new(norm, 0.0)
    } else {
        eye
    };
    for _ in 0..32 {
        let vdv = v.adjoint() * v;
        let step = v * (eye * Complex64::new(3.0, 0.0) - vdv) * Complex64::new(0.5, 0.0);
        let diff = (step - v).norm();
        v = step;
        if diff < 1e-15 {
            break;
        }
    }
    let d = mat3_det(&v);
    let angle = d.im.atan2(d.re);
    let phase = Complex64::from_polar(1.0, -angle / 3.0);
    v * phase
}

/// Random Haar-distributed `SU(3)` matrix via Gram-Schmidt on complex Ginibre columns.
fn random_haar_su3(rng: &mut DetRng) -> Matrix3<Complex64> {
    let mut cols = [[Complex64::new(0.0, 0.0); 3]; 3];
    for c in 0..3 {
        for r in 0..3 {
            cols[c][r] = box_muller_complex(rng);
        }
    }
    let m = Matrix3::from_fn(|r, c| cols[c][r]);
    project_su3_covariant(&m)
}

#[inline]
fn su3_re_tr_div3(m: &Matrix3<Complex64>) -> f64 {
    (m[(0, 0)].re + m[(1, 1)].re + m[(2, 2)].re) / 3.0
}

#[inline]
fn extract_su2_subblock(w: &Matrix3<Complex64>, i: usize, j: usize) -> Quat {
    let w00 = w[(i, i)];
    let w01 = w[(i, j)];
    let w10 = w[(j, i)];
    let w11 = w[(j, j)];
    Quat::new(
        0.5 * (w00.re + w11.re),
        0.5 * (w10.im + w01.im),
        0.5 * (w01.re - w10.re),
        0.5 * (w00.im - w11.im),
    )
}

#[inline]
fn apply_left_su2_subblock(u: &mut Matrix3<Complex64>, r: Quat, i: usize, j: usize) {
    let r00 = Complex64::new(r.w, r.z);
    let r01 = Complex64::new(r.y, r.x);
    let r10 = Complex64::new(-r.y, r.x);
    let r11 = Complex64::new(r.w, -r.z);
    for col in 0..3 {
        let a = u[(i, col)];
        let b = u[(j, col)];
        u[(i, col)] = r00 * a + r01 * b;
        u[(j, col)] = r10 * a + r11 * b;
    }
}

/// Cabibbo-Marinari pseudo-heat-bath update for `SU(3)` link `u` with staple sum `staple`
/// under Wilson action `S = -(beta / 3) Re Tr(u * staple^dagger)`.
fn cabibbo_marinari_heatbath_su3(
    mut u: Matrix3<Complex64>,
    staple: &Matrix3<Complex64>,
    beta: f64,
    rng: &mut DetRng,
) -> Matrix3<Complex64> {
    let s_adj = staple.adjoint();
    for &(i, j) in &[(0usize, 1usize), (0, 2), (1, 2)] {
        let w = u * s_adj;
        let q = extract_su2_subblock(&w, i, j);
        let qn = q.norm();
        let r = if qn > 1e-12 {
            let qhat = q_scale(q, 1.0 / qn);
            let x = sample_su2_kp((2.0 / 3.0) * beta * qn, rng);
            x.mul(qhat.conj()).normalized()
        } else {
            random_haar_su2(rng)
        };
        apply_left_su2_subblock(&mut u, r, i, j);
    }
    project_su3_covariant(&u)
}

/// Cabibbo-Marinari microcanonical over-relaxation update for `SU(3)` link `u` with staple sum `staple`.
fn cabibbo_marinari_or_su3(
    mut u: Matrix3<Complex64>,
    staple: &Matrix3<Complex64>,
) -> Matrix3<Complex64> {
    let s_adj = staple.adjoint();
    for &(i, j) in &[(0usize, 1usize), (0, 2), (1, 2)] {
        let w = u * s_adj;
        let q = extract_su2_subblock(&w, i, j);
        let qn = q.norm();
        if qn > 1e-12 {
            let qhat_c = q_scale(q, 1.0 / qn).conj();
            let r = qhat_c.mul(qhat_c).normalized();
            apply_left_su2_subblock(&mut u, r, i, j);
        }
    }
    project_su3_covariant(&u)
}

// =================================================================================================
// 2. EXACT SU(2) BESSEL CHARACTER RATIO u_1(beta) = I_2(beta) / I_1(beta) & CROSSOVER THRESHOLDS
// =================================================================================================

/// Modified Bessel function of the first kind `I_n(x)` via convergent power series
/// (accurate to `< 1e-15` for `0 <= x <= 40`).
pub fn bessel_i(n: u32, x: f64) -> f64 {
    if x == 0.0 {
        return if n == 0 { 1.0 } else { 0.0 };
    }
    let half = 0.5 * x;
    let half_sq = half * half;
    let mut term = half.powi(n as i32);
    let mut fact = 1.0f64;
    for j in 2..=n {
        fact *= j as f64;
    }
    term /= fact;
    let mut sum = term;
    for k in 1..120u32 {
        term *= half_sq / ((k as f64) * ((n + k) as f64));
        sum += term;
        if term.abs() <= sum.abs() * 1e-16 {
            break;
        }
    }
    sum
}

/// Exact `SU(2)` fundamental-to-trivial character ratio `u_1(beta) = I_2(beta) / I_1(beta)`.
pub fn su2_u1(beta: f64) -> f64 {
    if beta <= 0.0 {
        return 0.0;
    }
    bessel_i(2, beta) / bessel_i(1, beta)
}

/// Exact `SU(2)` non-trivial character sum norm
/// `Phi(beta) = sum_{j >= 1/2} (2j + 1)^2 I_{2j+1}(beta) / I_1(beta) = beta * exp(beta) / (2 I_1(beta)) - 1`.
pub fn su2_character_excess(beta: f64) -> f64 {
    if beta <= 0.0 {
        return 0.0;
    }
    (beta * beta.exp()) / (2.0 * bessel_i(1, beta)) - 1.0
}

/// Inverse of `u_1(beta) = target` for `target in [0, 1)` via monotone bisection.
pub fn invert_su2_u1(target: f64) -> f64 {
    if target <= 0.0 {
        return 0.0;
    }
    if target >= 0.9999 {
        return 1.5 / (1.0 - target).max(1e-6);
    }
    let mut lo = 0.0f64;
    let mut hi = 40.0f64;
    while su2_u1(hi) < target && hi < 200.0 {
        hi *= 2.0;
    }
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if su2_u1(mid) < target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Solves `Phi(beta) = threshold` for `beta > 0` via monotone bisection.
fn solve_char_excess_threshold(threshold: f64) -> f64 {
    let mut lo = 0.0f64;
    let mut hi = 1.0f64;
    while su2_character_excess(hi) < threshold {
        hi *= 2.0;
    }
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if su2_character_excess(mid) < threshold {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Exact single-plaquette `SU(3)` expectation `u_1^{SU(3)}(beta) = <(1/3) Re Tr U>`
/// under `exp((beta/3) Re Tr U) dU`, computed via spectrally convergent 2D Weyl integration
/// on the `SU(3)` maximal torus `(theta_1, theta_2) in [0, 2pi)^2`.
pub fn su3_u1(beta: f64) -> f64 {
    if beta <= 0.0 {
        return 0.0;
    }
    let n = 36usize;
    let step = 2.0 * PI / (n as f64);
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        let t1 = (i as f64 + 0.5) * step;
        let c1 = t1.cos();
        for j in 0..n {
            let t2 = (j as f64 + 0.5) * step;
            let c2 = t2.cos();
            let c3 = (t1 + t2).cos();
            let tr_div3 = (c1 + c2 + c3) / 3.0;
            let vand = (2.0 - 2.0 * (t1 - t2).cos())
                * (2.0 - 2.0 * (2.0 * t1 + t2).cos())
                * (2.0 - 2.0 * (t1 + 2.0 * t2).cos());
            // Shift exponent by -beta (since tr_div3 <= 1) to prevent overflow at large beta.
            let w = vand * (beta * (tr_div3 - 1.0)).exp();
            num += w * tr_div3;
            den += w;
        }
    }
    if den > 0.0 {
        num / den
    } else {
        0.0
    }
}

/// Inverse of `su3_u1(beta) = target` for `target in [0, 1)` via monotone bisection.
pub fn invert_su3_u1(target: f64) -> f64 {
    if target <= 0.0 {
        return 0.0;
    }
    if target >= 0.999 {
        return 4.0 / (1.0 - target).max(1e-6);
    }
    let mut lo = 0.0f64;
    let mut hi = 40.0f64;
    while su3_u1(hi) < target && hi < 240.0 {
        hi *= 2.0;
    }
    for _ in 0..64 {
        let mid = 0.5 * (lo + hi);
        if su3_u1(mid) < target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

// =================================================================================================
// 3. EXACT HURWITZ NORM-5 MATRIX M_{q_5}, 625-SITE D_4 TORUS T_{625}, AND 25-SITE COARSE TORUS
// =================================================================================================

/// Exact norm-5 Hurwitz blocking matrix `M_{q_5}` for `q_5 = 1 + 2i`.
pub const MAT_Q5: [[i32; 4]; 4] = [
    [1, -2, 0, 0],
    [2, 1, 0, 0],
    [0, 0, 1, -2],
    [0, 0, 2, 1],
];

#[inline]
pub fn apply_mat_q5(v: [i32; 4]) -> [i32; 4] {
    [
        MAT_Q5[0][0] * v[0] + MAT_Q5[0][1] * v[1],
        MAT_Q5[1][0] * v[0] + MAT_Q5[1][1] * v[1],
        MAT_Q5[2][2] * v[2] + MAT_Q5[2][3] * v[3],
        MAT_Q5[3][2] * v[2] + MAT_Q5[3][3] * v[3],
    ]
}

/// Exact group isomorphism `phi : D_4 / M_{q_5}^2 D_4 -> (Z / 25 Z)^2`
/// defined by `phi(x) = ((x_0 + 7 x_1) mod 25, (x_2 + 7 x_3) mod 25)`.
/// Since `7 - i = (-3 + 4i)(-1 - i) = q_5^2 (-1 - i)`, `ker(phi) cap D_4 = M_{q_5}^2 D_4`,
/// and the coarse sublattice `M_{q_5} D_4 / M_{q_5}^2 D_4` is `(5 Z / 25 Z)^2`.
#[inline]
fn phi_mod25(x: [i32; 4]) -> (usize, usize) {
    let u = (x[0] + 7 * x[1]).rem_euclid(25) as usize;
    let v = (x[2] + 7 * x[3]).rem_euclid(25) as usize;
    (u, v)
}

#[inline]
fn site_id_625(u: usize, v: usize) -> usize {
    u * 25 + v
}

#[inline]
fn site_uv_625(id: usize) -> (usize, usize) {
    (id / 25, id % 25)
}

#[inline]
fn add_uv_mod25(a: (usize, usize), b: (usize, usize)) -> (usize, usize) {
    ((a.0 + b.0) % 25, (a.1 + b.1) % 25)
}

#[derive(Clone)]
struct D4TrianglePlaquette {
    /// Oriented 3 edges `(site, dir24)` forming `a -> b -> c -> a`.
    steps: [(usize, usize); 3],
}

#[derive(Clone)]
struct D4Staple {
    /// Two directed steps `(site, dir24)` forming `x -> z -> y` completing edge `x -> y`.
    step1: (usize, usize),
    step2: (usize, usize),
}

struct D4Torus625 {
    roots24: [[i32; 4]; 24],
    /// `neighbor[site * 24 + dir24] = next_site`.
    neighbor: Vec<usize>,
    /// All 20,000 fine equilateral triangles.
    triangles: Vec<D4TrianglePlaquette>,
    /// For each of the 7,500 fine undirected links `site * 12 + dir12`, its 8 triangle staples.
    staples: Vec<[D4Staple; 8]>,
    /// All 25 coarse centers in `T_625`: `coarse_fine_site[c] = (5*U, 5*V)`.
    coarse_fine_site: [usize; 25],
    /// Coarse neighbor table `coarse_neighbor[c * 24 + dir24] = next_coarse_site`.
    coarse_neighbor: Vec<usize>,
    /// For each of the 12 positive coarse roots `R_k`, the exact 15 shortest 3-step fine paths
    /// `[dir24_1, dir24_2, dir24_3]` summing to `R_k`.
    hurwitz_paths_15: Vec<Vec<[usize; 3]>>,
    /// All 800 coarse equilateral triangles on `T_25`.
    coarse_triangles: Vec<[(usize, usize); 3]>,
    /// Precomputed `(r1, r2)` pairs of positive/directed roots with `r1 . r2 = 1` for planar
    /// parallelogram Wilson loops `W(1,1), W(1,2), W(2,2)`.
    rhombus_pairs: Vec<(usize, usize)>,
}

impl D4Torus625 {
    fn build() -> Self {
        let pos_vec = d4_pos_roots_12();
        let mut pos_roots = [[0i32; 4]; 12];
        let mut roots24 = [[0i32; 4]; 24];
        let mut root_shift = [(0usize, 0usize); 24];
        for k in 0..12 {
            pos_roots[k] = pos_vec[k];
            roots24[k] = pos_vec[k];
            roots24[k + 12] = [-pos_vec[k][0], -pos_vec[k][1], -pos_vec[k][2], -pos_vec[k][3]];
            root_shift[k] = phi_mod25(roots24[k]);
            root_shift[k + 12] = phi_mod25(roots24[k + 12]);
        }

        // Verify all 24 shifts are distinct and nonzero in (Z/25Z)^2.
        let mut shift_set = BTreeSet::new();
        for &sh in &root_shift {
            assert_ne!(sh, (0, 0));
            assert!(shift_set.insert(sh));
        }

        let mut neighbor = vec![0usize; 625 * 24];
        for s in 0..625 {
            let uv = site_uv_625(s);
            for d in 0..24 {
                let nuv = add_uv_mod25(uv, root_shift[d]);
                neighbor[s * 24 + d] = site_id_625(nuv.0, nuv.1);
            }
        }

        // Precompute root-to-index map for differences.
        let mut root_to_dir = BTreeMap::new();
        for (d, &r) in roots24.iter().enumerate() {
            root_to_dir.insert(r, d);
        }

        // Build all 20,000 unique equilateral triangles (canonicalized by a < b < c).
        let mut triangles = Vec::with_capacity(625 * 32);
        for a in 0..625 {
            for d1 in 0..24 {
                let b = neighbor[a * 24 + d1];
                if b <= a {
                    continue;
                }
                for d2 in 0..24 {
                    let dot = roots24[d1][0] * roots24[d2][0]
                        + roots24[d1][1] * roots24[d2][1]
                        + roots24[d1][2] * roots24[d2][2]
                        + roots24[d1][3] * roots24[d2][3];
                    if dot != 1 {
                        continue;
                    }
                    let c = neighbor[a * 24 + d2];
                    if c <= b {
                        continue;
                    }
                    let diff_bc = [
                        roots24[d2][0] - roots24[d1][0],
                        roots24[d2][1] - roots24[d1][1],
                        roots24[d2][2] - roots24[d1][2],
                        roots24[d2][3] - roots24[d1][3],
                    ];
                    let d_bc = *root_to_dir.get(&diff_bc).expect("D4 triangle edge b->c");
                    let d_ca = (d2 + 12) % 24;
                    debug_assert_eq!(neighbor[b * 24 + d_bc], c);
                    debug_assert_eq!(neighbor[c * 24 + d_ca], a);
                    triangles.push(D4TrianglePlaquette {
                        steps: [(a, d1), (b, d_bc), (c, d_ca)],
                    });
                }
            }
        }
        assert_eq!(triangles.len(), 625 * 32);

        // Build exact 8 triangle staples per positive fine link (x, k) connecting x -> y = x + r_k.
        let mut staples = Vec::with_capacity(625 * 12);
        for x in 0..625 {
            for k in 0..12 {
                let mut list = Vec::with_capacity(8);
                for d_xz in 0..24 {
                    let dot = roots24[k][0] * roots24[d_xz][0]
                        + roots24[k][1] * roots24[d_xz][1]
                        + roots24[k][2] * roots24[d_xz][2]
                        + roots24[k][3] * roots24[d_xz][3];
                    if dot == 1 {
                        let z = neighbor[x * 24 + d_xz];
                        let diff_zy = [
                            roots24[k][0] - roots24[d_xz][0],
                            roots24[k][1] - roots24[d_xz][1],
                            roots24[k][2] - roots24[d_xz][2],
                            roots24[k][3] - roots24[d_xz][3],
                        ];
                        let d_zy = *root_to_dir.get(&diff_zy).expect("D4 staple edge z->y");
                        list.push(D4Staple {
                            step1: (x, d_xz),
                            step2: (z, d_zy),
                        });
                    }
                }
                assert_eq!(list.len(), 8);
                staples.push(list.try_into().ok().expect("exactly 8 staples"));
            }
        }

        // Coarse centers: (5*U, 5*V) for U, V in 0..5.
        let mut coarse_fine_site = [0usize; 25];
        for u in 0..5 {
            for v in 0..5 {
                coarse_fine_site[u * 5 + v] = site_id_625(u * 5, v * 5);
            }
        }

        // Coarse roots R_k = M_{q_5} r_k and coarse neighbor table on T_25.
        let mut coarse_pos_roots = [[0i32; 4]; 12];
        let mut coarse_roots24 = [[0i32; 4]; 24];
        for k in 0..12 {
            let rk = apply_mat_q5(pos_roots[k]);
            coarse_pos_roots[k] = rk;
            coarse_roots24[k] = rk;
            coarse_roots24[k + 12] = [-rk[0], -rk[1], -rk[2], -rk[3]];
        }

        let mut coarse_neighbor = vec![0usize; 25 * 24];
        for c in 0..25 {
            let cu = c / 5;
            let cv = c % 5;
            for d in 0..24 {
                let sh = phi_mod25(coarse_roots24[d]);
                assert_eq!(sh.0 % 5, 0);
                assert_eq!(sh.1 % 5, 0);
                let nu = (cu + sh.0 / 5) % 5;
                let nv = (cv + sh.1 / 5) % 5;
                coarse_neighbor[c * 24 + d] = nu * 5 + nv;
            }
        }

        // Enumerate all exact shortest 3-step fine paths summing to each coarse positive root R_k.
        let mut hurwitz_paths_15 = Vec::with_capacity(12);
        for k in 0..12 {
            let target = coarse_pos_roots[k];
            let mut paths = Vec::new();
            for d1 in 0..24 {
                for d2 in 0..24 {
                    let rem = [
                        target[0] - roots24[d1][0] - roots24[d2][0],
                        target[1] - roots24[d1][1] - roots24[d2][1],
                        target[2] - roots24[d1][2] - roots24[d2][2],
                        target[3] - roots24[d1][3] - roots24[d2][3],
                    ];
                    if let Some(&d3) = root_to_dir.get(&rem) {
                        paths.push([d1, d2, d3]);
                    }
                }
            }
            assert_eq!(paths.len(), 15, "Every Hurwitz norm-5 coarse root has 15 3-step paths");
            hurwitz_paths_15.push(paths);
        }

        // Build all 800 coarse equilateral triangles on T_25 (canonicalized by a < b < c).
        let mut coarse_triangles = Vec::with_capacity(25 * 32);
        for a in 0..25 {
            for d1 in 0..24 {
                let b = coarse_neighbor[a * 24 + d1];
                if b <= a {
                    continue;
                }
                for d2 in 0..24 {
                    let dot = roots24[d1][0] * roots24[d2][0]
                        + roots24[d1][1] * roots24[d2][1]
                        + roots24[d1][2] * roots24[d2][2]
                        + roots24[d1][3] * roots24[d2][3];
                    if dot != 1 {
                        continue;
                    }
                    let c = coarse_neighbor[a * 24 + d2];
                    if c <= b {
                        continue;
                    }
                    let diff_bc = [
                        roots24[d2][0] - roots24[d1][0],
                        roots24[d2][1] - roots24[d1][1],
                        roots24[d2][2] - roots24[d1][2],
                        roots24[d2][3] - roots24[d1][3],
                    ];
                    let d_bc = *root_to_dir.get(&diff_bc).expect("coarse triangle edge b->c");
                    let d_ca = (d2 + 12) % 24;
                    coarse_triangles.push([(a, d1), (b, d_bc), (c, d_ca)]);
                }
            }
        }
        assert_eq!(coarse_triangles.len(), 25 * 32);

        // Select canonical rhombus pairs (d1, d2) with d1 < d2 < 12 and r[d1].r[d2] == 1.
        let mut rhombus_pairs = Vec::new();
        for d1 in 0..12 {
            for d2 in (d1 + 1)..12 {
                let dot = roots24[d1][0] * roots24[d2][0]
                    + roots24[d1][1] * roots24[d2][1]
                    + roots24[d1][2] * roots24[d2][2]
                    + roots24[d1][3] * roots24[d2][3];
                if dot == 1 {
                    rhombus_pairs.push((d1, d2));
                }
            }
        }

        Self {
            roots24,
            neighbor,
            triangles,
            staples,
            coarse_fine_site,
            coarse_neighbor,
            hurwitz_paths_15,
            coarse_triangles,
            rhombus_pairs,
        }
    }

    #[inline]
    fn link_su2(&self, links: &[Quat], site: usize, dir24: usize) -> Quat {
        if dir24 < 12 {
            links[site * 12 + dir24]
        } else {
            let prev = self.neighbor[site * 24 + dir24];
            links[prev * 12 + (dir24 - 12)].conj()
        }
    }

    #[inline]
    fn coarse_link_su2(&self, coarse: &[Quat], site: usize, dir24: usize) -> Quat {
        if dir24 < 12 {
            coarse[site * 12 + dir24]
        } else {
            let prev = self.coarse_neighbor[site * 24 + dir24];
            coarse[prev * 12 + (dir24 - 12)].conj()
        }
    }

    #[inline]
    fn link_su3(&self, links: &[Matrix3<Complex64>], site: usize, dir24: usize) -> Matrix3<Complex64> {
        if dir24 < 12 {
            links[site * 12 + dir24]
        } else {
            let prev = self.neighbor[site * 24 + dir24];
            links[prev * 12 + (dir24 - 12)].adjoint()
        }
    }

    /// Hurwitz norm-5 gauge-covariant `SU(2)` link blocking across all 300 coarse links.
    fn block_hurwitz_su2(&self, fine: &[Quat]) -> Vec<Quat> {
        let mut coarse = vec![Quat::identity(); 25 * 12];
        for c in 0..25 {
            let x0 = self.coarse_fine_site[c];
            for k in 0..12 {
                let mut sum = q_zero();
                for &[d1, d2, d3] in &self.hurwitz_paths_15[k] {
                    let x1 = self.neighbor[x0 * 24 + d1];
                    let x2 = self.neighbor[x1 * 24 + d2];
                    let u1 = self.link_su2(fine, x0, d1);
                    let u2 = self.link_su2(fine, x1, d2);
                    let u3 = self.link_su2(fine, x2, d3);
                    sum = q_add(sum, u1.mul(u2).mul(u3));
                }
                coarse[c * 12 + k] = sum.normalized();
            }
        }
        coarse
    }

    /// Hurwitz norm-5 gauge-covariant `SU(3)` link blocking across all 300 coarse links.
    fn block_hurwitz_su3(&self, fine: &[Matrix3<Complex64>]) -> Vec<Matrix3<Complex64>> {
        let mut coarse = vec![Matrix3::<Complex64>::identity(); 25 * 12];
        for c in 0..25 {
            let x0 = self.coarse_fine_site[c];
            for k in 0..12 {
                let mut sum = Matrix3::<Complex64>::zeros();
                for &[d1, d2, d3] in &self.hurwitz_paths_15[k] {
                    let x1 = self.neighbor[x0 * 24 + d1];
                    let x2 = self.neighbor[x1 * 24 + d2];
                    let u1 = self.link_su3(fine, x0, d1);
                    let u2 = self.link_su3(fine, x1, d2);
                    let u3 = self.link_su3(fine, x2, d3);
                    sum += u1 * u2 * u3;
                }
                coarse[c * 12 + k] = project_su3_covariant(&sum);
            }
        }
        coarse
    }

    fn sweep_heatbath_and_or(&self, links: &mut [Quat], beta: f64, rng: &mut DetRng) {
        // Kennedy-Pendleton heat-bath sweep.
        for x in 0..625 {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = q_zero();
                for st in &self.staples[idx] {
                    let u1 = self.link_su2(links, st.step1.0, st.step1.1);
                    let u2 = self.link_su2(links, st.step2.0, st.step2.1);
                    staple = q_add(staple, u1.mul(u2));
                }
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    let r = sample_su2_kp(beta * a, rng);
                    links[idx] = r.mul(vhat).normalized();
                } else {
                    links[idx] = random_haar_su2(rng);
                }
            }
        }
        // Microcanonical over-relaxation sweep.
        for x in 0..625 {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = q_zero();
                for st in &self.staples[idx] {
                    let u1 = self.link_su2(links, st.step1.0, st.step1.1);
                    let u2 = self.link_su2(links, st.step2.0, st.step2.1);
                    staple = q_add(staple, u1.mul(u2));
                }
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    links[idx] = vhat.mul(links[idx].conj()).mul(vhat).normalized();
                }
            }
        }
    }

    /// Returns `(mean_plaquette, negative_plaquette_fraction)`.
    fn measure_fine_plaquettes(&self, links: &[Quat]) -> (f64, f64) {
        let mut sum = 0.0;
        let mut neg = 0usize;
        for tri in &self.triangles {
            let u0 = self.link_su2(links, tri.steps[0].0, tri.steps[0].1);
            let u1 = self.link_su2(links, tri.steps[1].0, tri.steps[1].1);
            let u2 = self.link_su2(links, tri.steps[2].0, tri.steps[2].1);
            let tr = u0.mul(u1).mul(u2).w;
            sum += tr;
            if tr < 0.0 {
                neg += 1;
            }
        }
        let n = self.triangles.len() as f64;
        (sum / n, (neg as f64) / n)
    }

    /// Returns `(mean_coarse_plaq, neg_frac, axial_type_mean, mixed_type_mean)`.
    fn measure_coarse_plaquettes(&self, coarse: &[Quat]) -> (f64, f64, f64, f64) {
        let mut sum = 0.0;
        let mut neg = 0usize;
        let mut sum_ax = 0.0;
        let mut cnt_ax = 0usize;
        let mut sum_mix = 0.0;
        let mut cnt_mix = 0usize;
        for tri in &self.coarse_triangles {
            let u0 = self.coarse_link_su2(coarse, tri[0].0, tri[0].1);
            let u1 = self.coarse_link_su2(coarse, tri[1].0, tri[1].1);
            let u2 = self.coarse_link_su2(coarse, tri[2].0, tri[2].1);
            let tr = u0.mul(u1).mul(u2).w;
            sum += tr;
            if tr < 0.0 {
                neg += 1;
            }
            // Split the 800 coarse triangles into two balanced symmetry classes (400 each):
            // class A involves a coarse root in the (0,1)-pair block, class B involves a (2,3)-pair root.
            let r0 = self.roots24[tri[0].1];
            let r1 = self.roots24[tri[1].1];
            let r2 = self.roots24[tri[2].1];
            let has_01 = (r0[0] != 0 && r0[1] != 0)
                || (r1[0] != 0 && r1[1] != 0)
                || (r2[0] != 0 && r2[1] != 0);
            if has_01 {
                sum_ax += tr;
                cnt_ax += 1;
            } else {
                sum_mix += tr;
                cnt_mix += 1;
            }
        }
        let n = self.coarse_triangles.len() as f64;
        (
            sum / n,
            (neg as f64) / n,
            sum_ax / (cnt_ax.max(1) as f64),
            sum_mix / (cnt_mix.max(1) as f64),
        )
    }

    /// Measures planar parallelogram Wilson loops `W(1,1), W(1,2), W(2,2)` (spanned by two roots
    /// `r1 . r2 = 1`, elementary rhombus area `2 A_triangle = sqrt(3)`).
    fn measure_wilson_loops(&self, links: &[Quat]) -> (f64, f64, f64) {
        let mut w11 = 0.0;
        let mut w12 = 0.0;
        let mut w22 = 0.0;
        let mut cnt = 0usize;
        for &(d1, d2) in &self.rhombus_pairs {
            let d1n = d1 + 12;
            let d2n = d2 + 12;
            for x in 0..625 {
                // W(1,1): x -> x+d1 -> x+d1+d2 -> x+d2 -> x
                let x10 = self.neighbor[x * 24 + d1];
                let x11 = self.neighbor[x10 * 24 + d2];
                let x01 = self.neighbor[x * 24 + d2];
                let u_a = self.link_su2(links, x, d1);
                let u_b = self.link_su2(links, x10, d2);
                let u_c = self.link_su2(links, x11, d1n);
                let u_d = self.link_su2(links, x01, d2n);
                w11 += u_a.mul(u_b).mul(u_c).mul(u_d).w;

                // W(1,2): 1 step along d1, 2 steps along d2
                let x12 = self.neighbor[x11 * 24 + d2];
                let x02 = self.neighbor[x01 * 24 + d2];
                let u_b2 = u_b.mul(self.link_su2(links, x11, d2));
                let u_c2 = self.link_su2(links, x12, d1n);
                let u_d2 = self.link_su2(links, x02, d2n).mul(u_d);
                w12 += u_a.mul(u_b2).mul(u_c2).mul(u_d2).w;

                // W(2,2): 2 steps along d1, 2 steps along d2
                let x20 = self.neighbor[x10 * 24 + d1];
                let x21 = self.neighbor[x20 * 24 + d2];
                let x22 = self.neighbor[x21 * 24 + d2];
                let top_a = u_a.mul(self.link_su2(links, x10, d1));
                let right_b = self
                    .link_su2(links, x20, d2)
                    .mul(self.link_su2(links, x21, d2));
                let bot_c = self
                    .link_su2(links, x22, d1n)
                    .mul(self.link_su2(links, x12, d1n));
                w22 += top_a.mul(right_b).mul(bot_c).mul(u_d2).w;
                cnt += 1;
            }
        }
        let n = cnt as f64;
        (w11 / n, w12 / n, w22 / n)
    }

    /// Measures strictly orthogonal equal-Euclidean-area, equal-perimeter 6-link Wilson loops on `D_4`:
    /// - Coordinate-axis loop: `R_ax = (2,0,0,0) = (1,1,0,0) + (1,-1,0,0)` (`||R_ax|| = 2`) with
    ///   orthogonal `T_ax = (0,0,1,1)` (`||T_ax|| = sqrt(2)`, all pairwise dot products 0, area `2*sqrt(2)`).
    /// - 4D body-diagonal loop: `R_diag = (1,1,1,1) = (1,1,0,0) + (0,0,1,1)` (`||R_diag|| = 2`) with
    ///   orthogonal `T_diag = (1,-1,0,0)` (`||T_diag|| = sqrt(2)`, all pairwise dot products 0, area `2*sqrt(2)`).
    fn measure_isotropy_loops(&self, links: &[Quat]) -> (f64, f64) {
        let find_dir = |v: [i32; 4]| -> usize {
            self.roots24
                .iter()
                .position(|&r| r == v)
                .expect("D4 root present")
        };
        let dt_ax = find_dir([0, 0, 1, 1]);
        let dt_axn = (dt_ax + 12) % 24;
        let ax1 = find_dir([1, 1, 0, 0]);
        let ax2 = find_dir([1, -1, 0, 0]);
        let ax1n = (ax1 + 12) % 24;
        let ax2n = (ax2 + 12) % 24;

        let dt_dg = find_dir([1, -1, 0, 0]);
        let dt_dgn = (dt_dg + 12) % 24;
        let dg1 = find_dir([1, 1, 0, 0]);
        let dg2 = find_dir([0, 0, 1, 1]);
        let dg1n = (dg1 + 12) % 24;
        let dg2n = (dg2 + 12) % 24;

        let mut sum_ax = 0.0;
        let mut sum_dg = 0.0;
        for x in 0..625 {
            // Axial loop: R_ax = (2,0,0,0) x T_ax = (0,0,1,1)
            let x1 = self.neighbor[x * 24 + ax1];
            let x2 = self.neighbor[x1 * 24 + ax2];
            let x2t = self.neighbor[x2 * 24 + dt_ax];
            let x1t = self.neighbor[x2t * 24 + ax2n];
            let xt = self.neighbor[x1t * 24 + ax1n];
            let w_ax = self
                .link_su2(links, x, ax1)
                .mul(self.link_su2(links, x1, ax2))
                .mul(self.link_su2(links, x2, dt_ax))
                .mul(self.link_su2(links, x2t, ax2n))
                .mul(self.link_su2(links, x1t, ax1n))
                .mul(self.link_su2(links, xt, dt_axn))
                .w;
            sum_ax += w_ax;

            // Body-diagonal loop: R_diag = (1,1,1,1) x T_diag = (1,-1,0,0)
            let y1 = self.neighbor[x * 24 + dg1];
            let y2 = self.neighbor[y1 * 24 + dg2];
            let y2t = self.neighbor[y2 * 24 + dt_dg];
            let y1t = self.neighbor[y2t * 24 + dg2n];
            let yt = self.neighbor[y1t * 24 + dg1n];
            let w_dg = self
                .link_su2(links, x, dg1)
                .mul(self.link_su2(links, y1, dg2))
                .mul(self.link_su2(links, y2, dt_dg))
                .mul(self.link_su2(links, y2t, dg2n))
                .mul(self.link_su2(links, y1t, dg1n))
                .mul(self.link_su2(links, yt, dt_dgn))
                .w;
            sum_dg += w_dg;
        }
        (sum_ax / 625.0, sum_dg / 625.0)
    }

    #[inline]
    fn coarse_link_su3(
        &self,
        coarse: &[Matrix3<Complex64>],
        site: usize,
        dir24: usize,
    ) -> Matrix3<Complex64> {
        if dir24 < 12 {
            coarse[site * 12 + dir24]
        } else {
            let prev = self.coarse_neighbor[site * 24 + dir24];
            coarse[prev * 12 + (dir24 - 12)].adjoint()
        }
    }

    fn sweep_su3_heatbath_and_or(
        &self,
        links: &mut [Matrix3<Complex64>],
        beta: f64,
        rng: &mut DetRng,
    ) {
        for x in 0..625 {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = Matrix3::<Complex64>::zeros();
                for st in &self.staples[idx] {
                    let u1 = self.link_su3(links, st.step1.0, st.step1.1);
                    let u2 = self.link_su3(links, st.step2.0, st.step2.1);
                    staple += u1 * u2;
                }
                links[idx] = cabibbo_marinari_heatbath_su3(links[idx], &staple, beta, rng);
            }
        }
        for x in 0..625 {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = Matrix3::<Complex64>::zeros();
                for st in &self.staples[idx] {
                    let u1 = self.link_su3(links, st.step1.0, st.step1.1);
                    let u2 = self.link_su3(links, st.step2.0, st.step2.1);
                    staple += u1 * u2;
                }
                links[idx] = cabibbo_marinari_or_su3(links[idx], &staple);
            }
        }
    }

    fn measure_fine_plaquettes_su3(&self, links: &[Matrix3<Complex64>]) -> f64 {
        let mut sum = 0.0;
        for tri in &self.triangles {
            let u0 = self.link_su3(links, tri.steps[0].0, tri.steps[0].1);
            let u1 = self.link_su3(links, tri.steps[1].0, tri.steps[1].1);
            let u2 = self.link_su3(links, tri.steps[2].0, tri.steps[2].1);
            sum += su3_re_tr_div3(&(u0 * u1 * u2));
        }
        sum / (self.triangles.len() as f64)
    }

    fn measure_coarse_plaquettes_su3(&self, coarse: &[Matrix3<Complex64>]) -> f64 {
        let mut sum = 0.0;
        for tri in &self.coarse_triangles {
            let u0 = self.coarse_link_su3(coarse, tri[0].0, tri[0].1);
            let u1 = self.coarse_link_su3(coarse, tri[1].0, tri[1].1);
            let u2 = self.coarse_link_su3(coarse, tri[2].0, tri[2].1);
            sum += su3_re_tr_div3(&(u0 * u1 * u2));
        }
        sum / (self.coarse_triangles.len() as f64)
    }

    fn measure_isotropy_loops_su3(&self, links: &[Matrix3<Complex64>]) -> (f64, f64) {
        let find_dir = |v: [i32; 4]| -> usize {
            self.roots24
                .iter()
                .position(|&r| r == v)
                .expect("D4 root present")
        };
        let dt_ax = find_dir([0, 0, 1, 1]);
        let dt_axn = (dt_ax + 12) % 24;
        let ax1 = find_dir([1, 1, 0, 0]);
        let ax2 = find_dir([1, -1, 0, 0]);
        let ax1n = (ax1 + 12) % 24;
        let ax2n = (ax2 + 12) % 24;

        let dt_dg = find_dir([1, -1, 0, 0]);
        let dt_dgn = (dt_dg + 12) % 24;
        let dg1 = find_dir([1, 1, 0, 0]);
        let dg2 = find_dir([0, 0, 1, 1]);
        let dg1n = (dg1 + 12) % 24;
        let dg2n = (dg2 + 12) % 24;

        let mut sum_ax = 0.0;
        let mut sum_dg = 0.0;
        for x in 0..625 {
            let x1 = self.neighbor[x * 24 + ax1];
            let x2 = self.neighbor[x1 * 24 + ax2];
            let x2t = self.neighbor[x2 * 24 + dt_ax];
            let x1t = self.neighbor[x2t * 24 + ax2n];
            let xt = self.neighbor[x1t * 24 + ax1n];
            let w_ax = self.link_su3(links, x, ax1)
                * self.link_su3(links, x1, ax2)
                * self.link_su3(links, x2, dt_ax)
                * self.link_su3(links, x2t, ax2n)
                * self.link_su3(links, x1t, ax1n)
                * self.link_su3(links, xt, dt_axn);
            sum_ax += su3_re_tr_div3(&w_ax);

            let y1 = self.neighbor[x * 24 + dg1];
            let y2 = self.neighbor[y1 * 24 + dg2];
            let y2t = self.neighbor[y2 * 24 + dt_dg];
            let y1t = self.neighbor[y2t * 24 + dg2n];
            let yt = self.neighbor[y1t * 24 + dg1n];
            let w_dg = self.link_su3(links, x, dg1)
                * self.link_su3(links, y1, dg2)
                * self.link_su3(links, y2, dt_dg)
                * self.link_su3(links, y2t, dg2n)
                * self.link_su3(links, y1t, dg1n)
                * self.link_su3(links, yt, dt_dgn);
            sum_dg += su3_re_tr_div3(&w_dg);
        }
        (sum_ax / 625.0, sum_dg / 625.0)
    }
}

// =================================================================================================
// 3b. THREE-LEVEL NESTED HURWITZ TORUS T_{15625} -> T_{625} -> T_{25} (D_4 / M_{q_5}^3 D_4)
// =================================================================================================

/// Exact group isomorphism `phi_125 : D_4 / M_{q_5}^3 D_4 -> (Z / 125 Z)^2`
/// defined by `phi_125(x) = ((x_0 + 57 x_1) mod 125, (x_2 + 57 x_3) mod 125)`.
/// Since `q_5^3 = -11 - 2i` and `-11 - 2 * 57 = -125`, `ker(phi_125) cap D_4 = M_{q_5}^3 D_4`,
/// `M_{q_5} D_4 / M_{q_5}^3 D_4 = (5 Z / 125 Z)^2` (625 sites), and
/// `M_{q_5}^2 D_4 / M_{q_5}^3 D_4 = (25 Z / 125 Z)^2` (25 sites).
#[inline]
fn phi_mod125(x: [i32; 4]) -> (usize, usize) {
    let u = (x[0] + 57 * x[1]).rem_euclid(125) as usize;
    let v = (x[2] + 57 * x[3]).rem_euclid(125) as usize;
    (u, v)
}

struct D4Torus15625 {
    /// Fine root shifts in `(Z/125Z)^2` for level 0 (`15,625` sites).
    shift_l0: [(usize, usize); 24],
    /// Step-1 coarse root shifts (`M_{q_5} r_d / 5`) in `(Z/25Z)^2` for level 1 (`625` sites).
    shift_l1: [(usize, usize); 24],
    /// Step-2 coarse root shifts (`M_{q_5}^2 r_d / 25`) in `(Z/5Z)^2` for level 2 (`25` sites).
    shift_l2: [(usize, usize); 24],
    /// For each positive root `k in 0..12`, the 8 local triangle staples `(d_xz, d_zy)`.
    local_staples: [[(usize, usize); 8]; 12],
    /// All 96 vertex-anchored unordered triangles `(d1, d_bc, d_ca)` at the origin (each unique
    /// triangle appears exactly 3 times across all sites, preserving exact plaquette averages).
    local_triangles_96: Vec<(usize, usize, usize)>,
    /// Exact 15 shortest 3-step paths per positive coarse root (identical for L0->L1 and L1->L2).
    hurwitz_paths_15: Vec<Vec<[usize; 3]>>,
    /// Isotropy loop direction indices `(ax1, ax2, dt_ax, ax1n, ax2n, dt_axn, dg1, dg2, dt_dg, dg1n, dg2n, dt_dgn)`.
    iso_dirs: [usize; 12],
}

impl D4Torus15625 {
    fn build(torus625: &D4Torus625) -> Self {
        let roots24 = torus625.roots24;
        let mut root_to_dir = BTreeMap::new();
        for (d, &r) in roots24.iter().enumerate() {
            root_to_dir.insert(r, d);
        }

        let mut shift_l0 = [(0usize, 0usize); 24];
        let mut shift_l1 = [(0usize, 0usize); 24];
        let mut shift_l2 = [(0usize, 0usize); 24];
        let mut s0_set = BTreeSet::new();
        let mut s1_set = BTreeSet::new();
        let mut s2_set = BTreeSet::new();

        for d in 0..24 {
            let r0 = roots24[d];
            let sh0 = phi_mod125(r0);
            assert_ne!(sh0, (0, 0));
            assert!(s0_set.insert(sh0));
            shift_l0[d] = sh0;

            let r1 = apply_mat_q5(r0);
            let sh1_raw = phi_mod125(r1);
            assert_eq!(sh1_raw.0 % 5, 0);
            assert_eq!(sh1_raw.1 % 5, 0);
            let sh1 = (sh1_raw.0 / 5, sh1_raw.1 / 5);
            assert_ne!(sh1, (0, 0));
            assert!(s1_set.insert(sh1));
            shift_l1[d] = sh1;

            let r2 = apply_mat_q5(r1);
            let sh2_raw = phi_mod125(r2);
            assert_eq!(sh2_raw.0 % 25, 0);
            assert_eq!(sh2_raw.1 % 25, 0);
            let sh2 = (sh2_raw.0 / 25, sh2_raw.1 / 25);
            assert_ne!(sh2, (0, 0));
            assert!(s2_set.insert(sh2));
            shift_l2[d] = sh2;
        }

        let mut local_staples = [[(0usize, 0usize); 8]; 12];
        for k in 0..12 {
            let mut list = Vec::with_capacity(8);
            for d_xz in 0..24 {
                let dot = roots24[k][0] * roots24[d_xz][0]
                    + roots24[k][1] * roots24[d_xz][1]
                    + roots24[k][2] * roots24[d_xz][2]
                    + roots24[k][3] * roots24[d_xz][3];
                if dot == 1 {
                    let diff_zy = [
                        roots24[k][0] - roots24[d_xz][0],
                        roots24[k][1] - roots24[d_xz][1],
                        roots24[k][2] - roots24[d_xz][2],
                        roots24[k][3] - roots24[d_xz][3],
                    ];
                    let d_zy = *root_to_dir.get(&diff_zy).expect("D4 staple");
                    list.push((d_xz, d_zy));
                }
            }
            assert_eq!(list.len(), 8);
            local_staples[k] = list.try_into().ok().expect("8 local staples");
        }

        let mut local_triangles_96 = Vec::with_capacity(96);
        for d1 in 0..24 {
            for d2 in (d1 + 1)..24 {
                let dot = roots24[d1][0] * roots24[d2][0]
                    + roots24[d1][1] * roots24[d2][1]
                    + roots24[d1][2] * roots24[d2][2]
                    + roots24[d1][3] * roots24[d2][3];
                if dot == 1 {
                    let diff_bc = [
                        roots24[d2][0] - roots24[d1][0],
                        roots24[d2][1] - roots24[d1][1],
                        roots24[d2][2] - roots24[d1][2],
                        roots24[d2][3] - roots24[d1][3],
                    ];
                    let d_bc = *root_to_dir.get(&diff_bc).expect("D4 tri edge");
                    let d_ca = (d2 + 12) % 24;
                    local_triangles_96.push((d1, d_bc, d_ca));
                }
            }
        }
        assert_eq!(local_triangles_96.len(), 96);

        let find_dir = |v: [i32; 4]| -> usize {
            roots24.iter().position(|&r| r == v).expect("D4 root present")
        };
        let dt_ax = find_dir([0, 0, 1, 1]);
        let ax1 = find_dir([1, 1, 0, 0]);
        let ax2 = find_dir([1, -1, 0, 0]);
        let dt_dg = find_dir([1, -1, 0, 0]);
        let dg1 = find_dir([1, 1, 0, 0]);
        let dg2 = find_dir([0, 0, 1, 1]);
        let iso_dirs = [
            ax1,
            ax2,
            dt_ax,
            (ax1 + 12) % 24,
            (ax2 + 12) % 24,
            (dt_ax + 12) % 24,
            dg1,
            dg2,
            dt_dg,
            (dg1 + 12) % 24,
            (dg2 + 12) % 24,
            (dt_dg + 12) % 24,
        ];

        Self {
            shift_l0,
            shift_l1,
            shift_l2,
            local_staples,
            local_triangles_96,
            hurwitz_paths_15: torus625.hurwitz_paths_15.clone(),
            iso_dirs,
        }
    }

    #[inline]
    fn step_level(&self, site: usize, dir24: usize, m: usize, shifts: &[(usize, usize); 24]) -> usize {
        let u = site / m;
        let v = site % m;
        let (du, dv) = shifts[dir24];
        let nu = (u + du) % m;
        let nv = (v + dv) % m;
        nu * m + nv
    }

    #[inline]
    fn link_at_level(
        &self,
        links: &[Quat],
        site: usize,
        dir24: usize,
        m: usize,
        shifts: &[(usize, usize); 24],
    ) -> Quat {
        if dir24 < 12 {
            links[site * 12 + dir24]
        } else {
            let prev = self.step_level(site, dir24, m, shifts);
            links[prev * 12 + (dir24 - 12)].conj()
        }
    }

    fn sweep_l0_heatbath_and_or(&self, links: &mut [Quat], beta: f64, rng: &mut DetRng) {
        let m = 125usize;
        let n_sites = 15625usize;
        for x in 0..n_sites {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = q_zero();
                for &(d_xz, d_zy) in &self.local_staples[k] {
                    let z = self.step_level(x, d_xz, m, &self.shift_l0);
                    let u1 = self.link_at_level(links, x, d_xz, m, &self.shift_l0);
                    let u2 = self.link_at_level(links, z, d_zy, m, &self.shift_l0);
                    staple = q_add(staple, u1.mul(u2));
                }
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    let r = sample_su2_kp(beta * a, rng);
                    links[idx] = r.mul(vhat).normalized();
                } else {
                    links[idx] = random_haar_su2(rng);
                }
            }
        }
        for x in 0..n_sites {
            for k in 0..12 {
                let idx = x * 12 + k;
                let mut staple = q_zero();
                for &(d_xz, d_zy) in &self.local_staples[k] {
                    let z = self.step_level(x, d_xz, m, &self.shift_l0);
                    let u1 = self.link_at_level(links, x, d_xz, m, &self.shift_l0);
                    let u2 = self.link_at_level(links, z, d_zy, m, &self.shift_l0);
                    staple = q_add(staple, u1.mul(u2));
                }
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    links[idx] = vhat.mul(links[idx].conj()).mul(vhat).normalized();
                }
            }
        }
    }

    fn block_l0_to_l1(&self, l0: &[Quat]) -> Vec<Quat> {
        let mut l1 = vec![Quat::identity(); 625 * 12];
        for cu in 0..25 {
            for cv in 0..25 {
                let c = cu * 25 + cv;
                let x0 = (cu * 5) * 125 + (cv * 5);
                for k in 0..12 {
                    let mut sum = q_zero();
                    for &[d1, d2, d3] in &self.hurwitz_paths_15[k] {
                        let x1 = self.step_level(x0, d1, 125, &self.shift_l0);
                        let x2 = self.step_level(x1, d2, 125, &self.shift_l0);
                        let u1 = self.link_at_level(l0, x0, d1, 125, &self.shift_l0);
                        let u2 = self.link_at_level(l0, x1, d2, 125, &self.shift_l0);
                        let u3 = self.link_at_level(l0, x2, d3, 125, &self.shift_l0);
                        sum = q_add(sum, u1.mul(u2).mul(u3));
                    }
                    l1[c * 12 + k] = sum.normalized();
                }
            }
        }
        l1
    }

    fn block_l1_to_l2(&self, l1: &[Quat]) -> Vec<Quat> {
        let mut l2 = vec![Quat::identity(); 25 * 12];
        for cu in 0..5 {
            for cv in 0..5 {
                let c = cu * 5 + cv;
                let x0 = (cu * 5) * 25 + (cv * 5);
                for k in 0..12 {
                    let mut sum = q_zero();
                    for &[d1, d2, d3] in &self.hurwitz_paths_15[k] {
                        let x1 = self.step_level(x0, d1, 25, &self.shift_l1);
                        let x2 = self.step_level(x1, d2, 25, &self.shift_l1);
                        let u1 = self.link_at_level(l1, x0, d1, 25, &self.shift_l1);
                        let u2 = self.link_at_level(l1, x1, d2, 25, &self.shift_l1);
                        let u3 = self.link_at_level(l1, x2, d3, 25, &self.shift_l1);
                        sum = q_add(sum, u1.mul(u2).mul(u3));
                    }
                    l2[c * 12 + k] = sum.normalized();
                }
            }
        }
        l2
    }

    fn measure_plaquettes_level(
        &self,
        links: &[Quat],
        m: usize,
        shifts: &[(usize, usize); 24],
    ) -> f64 {
        let n_sites = m * m;
        let mut sum = 0.0;
        for a in 0..n_sites {
            for &(d1, d_bc, d_ca) in &self.local_triangles_96 {
                let b = self.step_level(a, d1, m, shifts);
                let c = self.step_level(b, d_bc, m, shifts);
                let u0 = self.link_at_level(links, a, d1, m, shifts);
                let u1 = self.link_at_level(links, b, d_bc, m, shifts);
                let u2 = self.link_at_level(links, c, d_ca, m, shifts);
                sum += u0.mul(u1).mul(u2).w;
            }
        }
        sum / ((n_sites * self.local_triangles_96.len()) as f64)
    }

    fn measure_isotropy_level(
        &self,
        links: &[Quat],
        m: usize,
        shifts: &[(usize, usize); 24],
    ) -> (f64, f64) {
        let n_sites = m * m;
        let [ax1, ax2, dt_ax, ax1n, ax2n, dt_axn, dg1, dg2, dt_dg, dg1n, dg2n, dt_dgn] =
            self.iso_dirs;
        let mut sum_ax = 0.0;
        let mut sum_dg = 0.0;
        for x in 0..n_sites {
            let x1 = self.step_level(x, ax1, m, shifts);
            let x2 = self.step_level(x1, ax2, m, shifts);
            let x2t = self.step_level(x2, dt_ax, m, shifts);
            let x1t = self.step_level(x2t, ax2n, m, shifts);
            let xt = self.step_level(x1t, ax1n, m, shifts);
            sum_ax += self
                .link_at_level(links, x, ax1, m, shifts)
                .mul(self.link_at_level(links, x1, ax2, m, shifts))
                .mul(self.link_at_level(links, x2, dt_ax, m, shifts))
                .mul(self.link_at_level(links, x2t, ax2n, m, shifts))
                .mul(self.link_at_level(links, x1t, ax1n, m, shifts))
                .mul(self.link_at_level(links, xt, dt_axn, m, shifts))
                .w;

            let y1 = self.step_level(x, dg1, m, shifts);
            let y2 = self.step_level(y1, dg2, m, shifts);
            let y2t = self.step_level(y2, dt_dg, m, shifts);
            let y1t = self.step_level(y2t, dg2n, m, shifts);
            let yt = self.step_level(y1t, dg1n, m, shifts);
            sum_dg += self
                .link_at_level(links, x, dg1, m, shifts)
                .mul(self.link_at_level(links, y1, dg2, m, shifts))
                .mul(self.link_at_level(links, y2, dt_dg, m, shifts))
                .mul(self.link_at_level(links, y2t, dg2n, m, shifts))
                .mul(self.link_at_level(links, y1t, dg1n, m, shifts))
                .mul(self.link_at_level(links, yt, dt_dgn, m, shifts))
                .w;
        }
        let n = n_sites as f64;
        (sum_ax / n, sum_dg / n)
    }
}

// =================================================================================================
// 4. MATCHED 4D Z^4 HYPERCUBIC TORUS (L = 6 -> L_c = 3 FACTOR-2 SWENDSEN BLOCKING)
// =================================================================================================

struct Z4Torus {
    l: usize,
    n_sites: usize,
    lc: usize,
    nc_sites: usize,
}

impl Z4Torus {
    fn new(l: usize) -> Self {
        assert_eq!(l % 2, 0);
        let lc = l / 2;
        Self {
            l,
            n_sites: l * l * l * l,
            lc,
            nc_sites: lc * lc * lc * lc,
        }
    }

    #[inline]
    fn idx(&self, c: [usize; 4]) -> usize {
        (((c[0] * self.l + c[1]) * self.l + c[2]) * self.l) + c[3]
    }

    #[inline]
    fn coords(&self, mut id: usize) -> [usize; 4] {
        let x3 = id % self.l;
        id /= self.l;
        let x2 = id % self.l;
        id /= self.l;
        let x1 = id % self.l;
        id /= self.l;
        let x0 = id;
        [x0, x1, x2, x3]
    }

    #[inline]
    fn step_pos(&self, id: usize, mu: usize) -> usize {
        let mut c = self.coords(id);
        c[mu] = (c[mu] + 1) % self.l;
        self.idx(c)
    }

    #[inline]
    fn step_neg(&self, id: usize, mu: usize) -> usize {
        let mut c = self.coords(id);
        c[mu] = (c[mu] + self.l - 1) % self.l;
        self.idx(c)
    }

    #[inline]
    fn c_idx(&self, c: [usize; 4]) -> usize {
        (((c[0] * self.lc + c[1]) * self.lc + c[2]) * self.lc) + c[3]
    }

    #[inline]
    fn c_coords(&self, mut id: usize) -> [usize; 4] {
        let x3 = id % self.lc;
        id /= self.lc;
        let x2 = id % self.lc;
        id /= self.lc;
        let x1 = id % self.lc;
        id /= self.lc;
        let x0 = id;
        [x0, x1, x2, x3]
    }

    #[inline]
    fn c_step_pos(&self, id: usize, mu: usize) -> usize {
        let mut c = self.c_coords(id);
        c[mu] = (c[mu] + 1) % self.lc;
        self.c_idx(c)
    }

    fn staple_sum(&self, links: &[Quat], x: usize, mu: usize) -> Quat {
        let x_pmu = self.step_pos(x, mu);
        let mut sum = q_zero();
        for nu in 0..4 {
            if nu == mu {
                continue;
            }
            let x_pnu = self.step_pos(x, nu);
            let fwd = links[x * 4 + nu]
                .mul(links[x_pnu * 4 + mu])
                .mul(links[x_pmu * 4 + nu].conj());
            sum = q_add(sum, fwd);

            let x_mnu = self.step_neg(x, nu);
            let y_mnu = self.step_neg(x_pmu, nu);
            let bwd = links[x_mnu * 4 + nu]
                .conj()
                .mul(links[x_mnu * 4 + mu])
                .mul(links[y_mnu * 4 + nu]);
            sum = q_add(sum, bwd);
        }
        sum
    }

    fn sweep_heatbath_and_or(&self, links: &mut [Quat], beta: f64, rng: &mut DetRng) {
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let staple = self.staple_sum(links, x, mu);
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    let r = sample_su2_kp(beta * a, rng);
                    links[x * 4 + mu] = r.mul(vhat).normalized();
                } else {
                    links[x * 4 + mu] = random_haar_su2(rng);
                }
            }
        }
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let staple = self.staple_sum(links, x, mu);
                let a = staple.norm();
                if a > 1e-12 {
                    let vhat = q_scale(staple, 1.0 / a);
                    let u = links[x * 4 + mu];
                    links[x * 4 + mu] = vhat.mul(u.conj()).mul(vhat).normalized();
                }
            }
        }
    }

    fn measure_fine_plaquettes(&self, links: &[Quat]) -> (f64, f64) {
        let mut sum = 0.0;
        let mut neg = 0usize;
        let mut cnt = 0usize;
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let x_mu = self.step_pos(x, mu);
                for nu in (mu + 1)..4 {
                    let x_nu = self.step_pos(x, nu);
                    let tr = links[x * 4 + mu]
                        .mul(links[x_mu * 4 + nu])
                        .mul(links[x_nu * 4 + mu].conj())
                        .mul(links[x * 4 + nu].conj())
                        .w;
                    sum += tr;
                    if tr < 0.0 {
                        neg += 1;
                    }
                    cnt += 1;
                }
            }
        }
        (sum / (cnt as f64), (neg as f64) / (cnt as f64))
    }

    /// Standard factor-2 Swendsen gauge-covariant link blocking on `Z^4`:
    /// straight 2-step link plus 6 symmetric length-4 1-step detours (`w_detour = 0.25`).
    fn block_factor2_su2(&self, fine: &[Quat]) -> Vec<Quat> {
        let mut coarse = vec![Quat::identity(); self.nc_sites * 4];
        let w_detour = 0.25;
        for c in 0..self.nc_sites {
            let cc = self.c_coords(c);
            let x0 = self.idx([cc[0] * 2, cc[1] * 2, cc[2] * 2, cc[3] * 2]);
            for mu in 0..4 {
                let x1 = self.step_pos(x0, mu);
                let x2 = self.step_pos(x1, mu);
                let mut sum = fine[x0 * 4 + mu].mul(fine[x1 * 4 + mu]);
                for nu in 0..4 {
                    if nu == mu {
                        continue;
                    }
                    // +nu detour
                    let a0 = self.step_pos(x0, nu);
                    let a1 = self.step_pos(a0, mu);
                    let p_fwd = fine[x0 * 4 + nu]
                        .mul(fine[a0 * 4 + mu])
                        .mul(fine[a1 * 4 + mu])
                        .mul(fine[x2 * 4 + nu].conj());
                    sum = q_add(sum, q_scale(p_fwd, w_detour));

                    // -nu detour
                    let b0 = self.step_neg(x0, nu);
                    let b1 = self.step_pos(b0, mu);
                    let b2 = self.step_neg(x2, nu);
                    let p_bwd = fine[b0 * 4 + nu]
                        .conj()
                        .mul(fine[b0 * 4 + mu])
                        .mul(fine[b1 * 4 + mu])
                        .mul(fine[b2 * 4 + nu]);
                    sum = q_add(sum, q_scale(p_bwd, w_detour));
                }
                coarse[c * 4 + mu] = sum.normalized();
            }
        }
        coarse
    }

    fn measure_coarse_plaquettes(&self, coarse: &[Quat]) -> (f64, f64) {
        let mut sum = 0.0;
        let mut neg = 0usize;
        let mut cnt = 0usize;
        for c in 0..self.nc_sites {
            for mu in 0..4 {
                let c_mu = self.c_step_pos(c, mu);
                for nu in (mu + 1)..4 {
                    let c_nu = self.c_step_pos(c, nu);
                    let tr = coarse[c * 4 + mu]
                        .mul(coarse[c_mu * 4 + nu])
                        .mul(coarse[c_nu * 4 + mu].conj())
                        .mul(coarse[c * 4 + nu].conj())
                        .w;
                    sum += tr;
                    if tr < 0.0 {
                        neg += 1;
                    }
                    cnt += 1;
                }
            }
        }
        (sum / (cnt as f64), (neg as f64) / (cnt as f64))
    }

    /// Measures planar rectangular Wilson loops `W(1,1), W(1,2), W(2,2)` on `Z^4`.
    fn measure_wilson_loops(&self, links: &[Quat]) -> (f64, f64, f64) {
        let mut w11 = 0.0;
        let mut w12 = 0.0;
        let mut w22 = 0.0;
        let mut cnt = 0usize;
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let x10 = self.step_pos(x, mu);
                let x20 = self.step_pos(x10, mu);
                for nu in (mu + 1)..4 {
                    let x01 = self.step_pos(x, nu);
                    let x02 = self.step_pos(x01, nu);
                    let x11 = self.step_pos(x10, nu);
                    let x12 = self.step_pos(x11, nu);
                    let x21 = self.step_pos(x20, nu);

                    let u_m0 = links[x * 4 + mu];
                    let u_m1 = links[x10 * 4 + mu];
                    let u_n0 = links[x * 4 + nu];
                    let u_n1 = links[x01 * 4 + nu];

                    w11 += u_m0
                        .mul(links[x10 * 4 + nu])
                        .mul(links[x01 * 4 + mu].conj())
                        .mul(u_n0.conj())
                        .w;

                    w12 += u_m0
                        .mul(links[x10 * 4 + nu])
                        .mul(links[x11 * 4 + nu])
                        .mul(links[x02 * 4 + mu].conj())
                        .mul(u_n1.conj())
                        .mul(u_n0.conj())
                        .w;

                    w22 += u_m0
                        .mul(u_m1)
                        .mul(links[x20 * 4 + nu])
                        .mul(links[x21 * 4 + nu])
                        .mul(links[x12 * 4 + mu].conj())
                        .mul(links[x02 * 4 + mu].conj())
                        .mul(u_n1.conj())
                        .mul(u_n0.conj())
                        .w;

                    cnt += 1;
                }
            }
        }
        let n = cnt as f64;
        (w11 / n, w12 / n, w22 / n)
    }

    /// Measures 6-link Wilson loops orthogonal to `T = (0,0,0,1)` on `Z^4`:
    /// - Axial `R_ax = (2,0,0,0)` (Euclidean area `2.0`, perimeter 6),
    /// - Face-diagonal `R_diag = (1,1,0,0)` (Euclidean area `sqrt(2) ~ 1.4142`, perimeter 6),
    /// - Body-diagonal `R_body = (1,1,1,0)` (Euclidean length `sqrt(3) ~ 1.732 < 2.0`, perimeter 8).
    fn measure_isotropy_loops(&self, links: &[Quat]) -> (f64, f64, f64) {
        let mut sum_ax = 0.0;
        let mut sum_face = 0.0;
        let mut sum_body = 0.0;
        for x in 0..self.n_sites {
            // Axial (2,0,0,0) x (0,0,0,1)
            let x1 = self.step_pos(x, 0);
            let x2 = self.step_pos(x1, 0);
            let xt = self.step_pos(x, 3);
            let x1t = self.step_pos(xt, 0);
            sum_ax += links[x * 4]
                .mul(links[x1 * 4])
                .mul(links[x2 * 4 + 3])
                .mul(links[x1t * 4].conj())
                .mul(links[xt * 4].conj())
                .mul(links[x * 4 + 3].conj())
                .w;

            // Face-diagonal (1,1,0,0) x (0,0,0,1)
            let f1 = self.step_pos(x, 0);
            let f2 = self.step_pos(f1, 1);
            let f1t = self.step_pos(xt, 0);
            sum_face += links[x * 4]
                .mul(links[f1 * 4 + 1])
                .mul(links[f2 * 4 + 3])
                .mul(links[f1t * 4 + 1].conj())
                .mul(links[xt * 4].conj())
                .mul(links[x * 4 + 3].conj())
                .w;

            // Body-diagonal (1,1,1,0) x (0,0,0,1)
            let b3 = self.step_pos(f2, 2);
            let f2t = self.step_pos(f1t, 1);
            sum_body += links[x * 4]
                .mul(links[f1 * 4 + 1])
                .mul(links[f2 * 4 + 2])
                .mul(links[b3 * 4 + 3])
                .mul(links[f2t * 4 + 2].conj())
                .mul(links[f1t * 4 + 1].conj())
                .mul(links[xt * 4].conj())
                .mul(links[x * 4 + 3].conj())
                .w;
        }
        let n = self.n_sites as f64;
        (sum_ax / n, sum_face / n, sum_body / n)
    }

    fn staple_sum_su3(
        &self,
        links: &[Matrix3<Complex64>],
        x: usize,
        mu: usize,
    ) -> Matrix3<Complex64> {
        let x_pmu = self.step_pos(x, mu);
        let mut sum = Matrix3::<Complex64>::zeros();
        for nu in 0..4 {
            if nu == mu {
                continue;
            }
            let x_pnu = self.step_pos(x, nu);
            sum += links[x * 4 + nu] * links[x_pnu * 4 + mu] * links[x_pmu * 4 + nu].adjoint();

            let x_mnu = self.step_neg(x, nu);
            let y_mnu = self.step_neg(x_pmu, nu);
            sum += links[x_mnu * 4 + nu].adjoint() * links[x_mnu * 4 + mu] * links[y_mnu * 4 + nu];
        }
        sum
    }

    fn sweep_su3_heatbath_and_or(
        &self,
        links: &mut [Matrix3<Complex64>],
        beta: f64,
        rng: &mut DetRng,
    ) {
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let staple = self.staple_sum_su3(links, x, mu);
                links[x * 4 + mu] =
                    cabibbo_marinari_heatbath_su3(links[x * 4 + mu], &staple, beta, rng);
            }
        }
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let staple = self.staple_sum_su3(links, x, mu);
                links[x * 4 + mu] = cabibbo_marinari_or_su3(links[x * 4 + mu], &staple);
            }
        }
    }

    fn measure_fine_plaquettes_su3(&self, links: &[Matrix3<Complex64>]) -> f64 {
        let mut sum = 0.0;
        let mut cnt = 0usize;
        for x in 0..self.n_sites {
            for mu in 0..4 {
                let x_mu = self.step_pos(x, mu);
                for nu in (mu + 1)..4 {
                    let x_nu = self.step_pos(x, nu);
                    let p = links[x * 4 + mu]
                        * links[x_mu * 4 + nu]
                        * links[x_nu * 4 + mu].adjoint()
                        * links[x * 4 + nu].adjoint();
                    sum += su3_re_tr_div3(&p);
                    cnt += 1;
                }
            }
        }
        sum / (cnt as f64)
    }

    fn block_factor2_su3(&self, fine: &[Matrix3<Complex64>]) -> Vec<Matrix3<Complex64>> {
        let mut coarse = vec![Matrix3::<Complex64>::identity(); self.nc_sites * 4];
        let w_detour = Complex64::new(0.25, 0.0);
        for c in 0..self.nc_sites {
            let cc = self.c_coords(c);
            let x0 = self.idx([cc[0] * 2, cc[1] * 2, cc[2] * 2, cc[3] * 2]);
            for mu in 0..4 {
                let x1 = self.step_pos(x0, mu);
                let x2 = self.step_pos(x1, mu);
                let mut sum = fine[x0 * 4 + mu] * fine[x1 * 4 + mu];
                for nu in 0..4 {
                    if nu == mu {
                        continue;
                    }
                    let a0 = self.step_pos(x0, nu);
                    let a1 = self.step_pos(a0, mu);
                    let p_fwd = fine[x0 * 4 + nu]
                        * fine[a0 * 4 + mu]
                        * fine[a1 * 4 + mu]
                        * fine[x2 * 4 + nu].adjoint();
                    sum += p_fwd * w_detour;

                    let b0 = self.step_neg(x0, nu);
                    let b1 = self.step_pos(b0, mu);
                    let b2 = self.step_neg(x2, nu);
                    let p_bwd = fine[b0 * 4 + nu].adjoint()
                        * fine[b0 * 4 + mu]
                        * fine[b1 * 4 + mu]
                        * fine[b2 * 4 + nu];
                    sum += p_bwd * w_detour;
                }
                coarse[c * 4 + mu] = project_su3_covariant(&sum);
            }
        }
        coarse
    }

    fn measure_coarse_plaquettes_su3(&self, coarse: &[Matrix3<Complex64>]) -> f64 {
        let mut sum = 0.0;
        let mut cnt = 0usize;
        for c in 0..self.nc_sites {
            for mu in 0..4 {
                let c_mu = self.c_step_pos(c, mu);
                for nu in (mu + 1)..4 {
                    let c_nu = self.c_step_pos(c, nu);
                    let p = coarse[c * 4 + mu]
                        * coarse[c_mu * 4 + nu]
                        * coarse[c_nu * 4 + mu].adjoint()
                        * coarse[c * 4 + nu].adjoint();
                    sum += su3_re_tr_div3(&p);
                    cnt += 1;
                }
            }
        }
        sum / (cnt as f64)
    }

    fn measure_isotropy_loops_su3(&self, links: &[Matrix3<Complex64>]) -> (f64, f64) {
        let mut sum_ax = 0.0;
        let mut sum_face = 0.0;
        for x in 0..self.n_sites {
            let x1 = self.step_pos(x, 0);
            let x2 = self.step_pos(x1, 0);
            let xt = self.step_pos(x, 3);
            let x1t = self.step_pos(xt, 0);
            let w_ax = links[x * 4]
                * links[x1 * 4]
                * links[x2 * 4 + 3]
                * links[x1t * 4].adjoint()
                * links[xt * 4].adjoint()
                * links[x * 4 + 3].adjoint();
            sum_ax += su3_re_tr_div3(&w_ax);

            let f1 = self.step_pos(x, 0);
            let f2 = self.step_pos(f1, 1);
            let f1t = self.step_pos(xt, 0);
            let w_face = links[x * 4]
                * links[f1 * 4 + 1]
                * links[f2 * 4 + 3]
                * links[f1t * 4 + 1].adjoint()
                * links[xt * 4].adjoint()
                * links[x * 4 + 3].adjoint();
            sum_face += su3_re_tr_div3(&w_face);
        }
        let n = self.n_sites as f64;
        (sum_ax / n, sum_face / n)
    }
}

// =================================================================================================
// 5. SERIALIZABLE OUTPUT STRUCTURES & VERIFICATION ROUTINES
// =================================================================================================

#[derive(Serialize, Clone, Debug)]
pub struct HurwitzBlockingVerification {
    pub mat_q5_det_exact: i32,
    pub mat_q5_transpose_mul_max_err: f64,
    pub scale_factor: f64,
    pub block_volume: usize,
    pub center_plus_2t_orbit_decomposition: [usize; 2],
    pub irrational_rotation_angle_rad: f64,
    pub irrational_rotation_angle_deg: f64,
    pub fine_torus_sites: usize,
    pub coarse_torus_sites: usize,
    pub voronoi_partition_exact: bool,
    pub voronoi_unique_sites_covered: usize,
    pub paths_per_coarse_link: usize,
    pub all_paths_single_voronoi_crossing: bool,
    pub su2_gauge_covariance_max_err: f64,
    pub su3_gauge_covariance_max_err: f64,
    pub su3_unitarity_max_err: f64,
    pub su3_det_one_max_err: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct CrossoverWindowAnalytics {
    pub d4_bivector_isotropy_max_err: f64,
    pub d4_continuum_beta_factor: f64,
    pub z4_continuum_beta_factor: f64,
    pub d4_edges_per_plaquette: usize,
    pub z4_edges_per_plaquette: usize,
    pub d4_plaquettes_per_edge: usize,
    pub z4_plaquettes_per_edge: usize,
    pub d4_edge_adjacent_plaquettes: usize,
    pub z4_edge_adjacent_plaquettes: usize,
    pub d4_minimal_closed_cell_faces: usize,
    pub z4_minimal_closed_cell_faces: usize,
    pub d4_beta_strong_kp: f64,
    pub z4_beta_strong_kp: f64,
    pub d4_beta_strong_rational_lower: f64,
    pub z4_beta_strong_rational_lower: f64,
    pub d4_continuum_4_over_g0sq_strong: f64,
    pub z4_continuum_4_over_g0sq_strong: f64,
    pub strong_continuum_extension_ratio_d4_over_z4: f64,
    pub d4_beta_weak_peierls: f64,
    pub z4_beta_weak_peierls: f64,
    pub d4_raw_window_ratio_weak_over_strong: f64,
    pub z4_raw_window_ratio_weak_over_strong: f64,
    pub d4_fixed_continuum_weak12_window_ratio: f64,
    pub z4_fixed_continuum_weak12_window_ratio: f64,
    pub fixed_continuum_window_narrowing_factor: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct CouplingScanPoint {
    pub continuum_4_over_g0sq: f64,
    pub beta_lattice: f64,
    pub fine_plaquette_mean: f64,
    pub specific_heat_per_site: f64,
    pub fine_neg_plaquette_frac: f64,
    pub blocked_plaquette_mean: f64,
    pub blocked_neg_plaquette_frac: f64,
    pub beta_eff_blocked: f64,
    pub wilson_1x1: f64,
    pub wilson_1x2: f64,
    pub wilson_2x2: f64,
    pub creutz_sigma_phys_area: f64,
    pub plaquette_area_law_proxy: f64,
    pub isotropy_loop_axial: f64,
    pub isotropy_loop_off_axis: f64,
    pub isotropy_area_norm_rel_diff: f64,
    pub extra_directional_metric: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct LatticeCrossoverScan {
    pub lattice: String,
    pub blocking_scheme: String,
    pub fine_sites: usize,
    pub coarse_sites: usize,
    pub therm_sweeps: usize,
    pub meas_sweeps: usize,
    pub plaquette_monotone_increasing: bool,
    pub peak_specific_heat_per_site: f64,
    pub peak_specific_heat_beta: f64,
    pub hot_vs_cold_peak_plaq_diff: f64,
    pub mean_isotropy_rel_diff_across_crossover: f64,
    pub points: Vec<CouplingScanPoint>,
}

#[derive(Serialize, Clone, Debug)]
pub struct TwoStepHurwitzRgPoint {
    pub continuum_4_over_g0sq: f64,
    pub beta_step0: f64,
    pub plaquette_step0: f64,
    pub plaquette_step1: f64,
    pub plaquette_step2: f64,
    pub beta_eff_step0: f64,
    pub beta_eff_step1: f64,
    pub beta_eff_step2: f64,
    pub iso_rel_diff_step0: f64,
    pub iso_rel_diff_step1: f64,
    pub iso_rel_diff_step2: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct TwoStepHurwitzRgReport {
    pub torus_hierarchy: String,
    pub sites_per_step: [usize; 3],
    pub scale_per_step: [f64; 3],
    pub cumulative_rotation_deg: [f64; 3],
    pub two_step_su2_gauge_cov_max_err: f64,
    pub therm_sweeps: usize,
    pub meas_sweeps: usize,
    pub mean_iso_rel_diff_step0: f64,
    pub mean_iso_rel_diff_step1: f64,
    pub mean_iso_rel_diff_step2: f64,
    pub points: Vec<TwoStepHurwitzRgPoint>,
}

#[derive(Serialize, Clone, Debug)]
pub struct Su3ScanPoint {
    pub continuum_6_over_g0sq: f64,
    pub beta_lattice: f64,
    pub fine_plaquette_mean: f64,
    pub blocked_plaquette_mean: f64,
    pub beta_eff_blocked: f64,
    pub isotropy_loop_axial: f64,
    pub isotropy_loop_off_axis: f64,
    pub isotropy_area_norm_rel_diff: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct Su3LatticeScan {
    pub gauge_group: String,
    pub lattice: String,
    pub blocking_scheme: String,
    pub fine_sites: usize,
    pub coarse_sites: usize,
    pub therm_sweeps: usize,
    pub meas_sweeps: usize,
    pub plaquette_monotone_increasing: bool,
    pub mean_isotropy_rel_diff: f64,
    pub points: Vec<Su3ScanPoint>,
}

#[derive(Serialize, Clone, Debug)]
pub struct FiniteSizePoint {
    pub continuum_4_over_g0sq: f64,
    pub beta_lattice: f64,
    pub plaquette_mean: f64,
    pub cv_per_plaquette: f64,
    pub cv_per_site: f64,
}

#[derive(Serialize, Clone, Debug)]
pub struct FiniteSizeVolumeScan {
    pub label: String,
    pub n_sites: usize,
    pub n_plaquettes: usize,
    pub peak_cv_per_plaquette: f64,
    pub peak_cv_per_site: f64,
    pub peak_beta: f64,
    pub points: Vec<FiniteSizePoint>,
}

#[derive(Serialize, Clone, Debug)]
pub struct FiniteSizeSpecificHeatReport {
    pub d4_small: FiniteSizeVolumeScan,
    pub d4_large: FiniteSizeVolumeScan,
    pub d4_volume_ratio: f64,
    pub d4_peak_cv_ratio_large_over_small: f64,
    pub z4_small: FiniteSizeVolumeScan,
    pub z4_large: FiniteSizeVolumeScan,
    pub z4_volume_ratio: f64,
    pub z4_peak_cv_ratio_large_over_small: f64,
    pub smooth_crossover_no_first_order_divergence: bool,
}

#[derive(Serialize, Clone, Debug)]
pub struct TierCHonesty {
    pub continuum_4d_ym_mass_gap_proved: bool,
    pub rigorous_crossover_window_closed_analytically: bool,
    pub hurwitz_norm5_gauge_covariance_exact: bool,
    pub finite_volume_mc_smooth_crossover_observed: bool,
    pub unbridged_analytic_gap_d4_beta: [f64; 2],
    pub unbridged_analytic_gap_z4_beta: [f64; 2],
    pub remaining_analytic_obstruction: String,
}

#[derive(Serialize, Clone, Debug)]
pub struct CrossoverBridgeReport {
    pub title: String,
    pub mode: String,
    pub seed: u64,
    pub elapsed_ms: u128,
    pub hurwitz_blocking: HurwitzBlockingVerification,
    pub crossover_window: CrossoverWindowAnalytics,
    pub d4_scan: LatticeCrossoverScan,
    pub z4_scan: LatticeCrossoverScan,
    pub two_step_hurwitz_rg: TwoStepHurwitzRgReport,
    pub su3_d4_scan: Su3LatticeScan,
    pub su3_z4_scan: Su3LatticeScan,
    pub finite_size_cv: FiniteSizeSpecificHeatReport,
    pub comparison_summary: BTreeMap<String, f64>,
    pub tier_c_honesty: TierCHonesty,
    pub report_sha256: String,
}

fn verify_hurwitz_blocking(torus: &D4Torus625, seed: u64) -> HurwitzBlockingVerification {
    let m = Matrix4::from_fn(|i, j| MAT_Q5[i][j] as f64);
    let mtm = m.transpose() * m;
    let target = Matrix4::identity() * 5.0;
    let mut mtm_err = 0.0f64;
    for i in 0..4 {
        for j in 0..4 {
            mtm_err = mtm_err.max((mtm[(i, j)] - target[(i, j)]).abs());
        }
    }
    let det_exact = (MAT_Q5[0][0] * MAT_Q5[1][1] - MAT_Q5[0][1] * MAT_Q5[1][0])
        * (MAT_Q5[2][2] * MAT_Q5[3][3] - MAT_Q5[2][3] * MAT_Q5[3][2]);

    // Verify exact 25-site Voronoi partition of T_625 and single-crossing property of all 15 paths.
    let mut site_owner: BTreeMap<usize, usize> = BTreeMap::new();
    let mut voronoi_exact = true;
    for c in 0..25 {
        let center = torus.coarse_fine_site[c];
        if site_owner.insert(center, c).is_some() {
            voronoi_exact = false;
        }
        for d in 0..24 {
            let nb = torus.neighbor[center * 24 + d];
            if site_owner.insert(nb, c).is_some() {
                voronoi_exact = false;
            }
        }
    }
    if site_owner.len() != 625 {
        voronoi_exact = false;
    }

    let mut all_paths_single_crossing = true;
    for c in 0..25 {
        let x0 = torus.coarse_fine_site[c];
        for k in 0..12 {
            let c_dst = torus.coarse_neighbor[c * 24 + k];
            let x_dst = torus.coarse_fine_site[c_dst];
            for &[d1, d2, d3] in &torus.hurwitz_paths_15[k] {
                let x1 = torus.neighbor[x0 * 24 + d1];
                let x2 = torus.neighbor[x1 * 24 + d2];
                let x3 = torus.neighbor[x2 * 24 + d3];
                if x3 != x_dst
                    || site_owner.get(&x0) != Some(&c)
                    || site_owner.get(&x1) != Some(&c)
                    || site_owner.get(&x2) != Some(&c_dst)
                    || site_owner.get(&x3) != Some(&c_dst)
                {
                    all_paths_single_crossing = false;
                }
            }
        }
    }

    // Verify exact SU(2) gauge covariance on all 300 coarse links under random local Omega(x).
    let mut rng = DetRng::from_seed_u64(seed);
    let fine_su2: Vec<Quat> = (0..625 * 12).map(|_| random_haar_su2(&mut rng)).collect();
    let omega_su2: Vec<Quat> = (0..625).map(|_| random_haar_su2(&mut rng)).collect();
    let mut fine_su2_g = vec![Quat::identity(); 625 * 12];
    for x in 0..625 {
        for k in 0..12 {
            let y = torus.neighbor[x * 24 + k];
            fine_su2_g[x * 12 + k] = omega_su2[x]
                .mul(fine_su2[x * 12 + k])
                .mul(omega_su2[y].conj())
                .normalized();
        }
    }
    let blocked_su2 = torus.block_hurwitz_su2(&fine_su2);
    let blocked_su2_g = torus.block_hurwitz_su2(&fine_su2_g);
    let mut su2_cov_err = 0.0f64;
    for c in 0..25 {
        let x_src = torus.coarse_fine_site[c];
        for k in 0..12 {
            let c_dst = torus.coarse_neighbor[c * 24 + k];
            let x_dst = torus.coarse_fine_site[c_dst];
            let expected = omega_su2[x_src]
                .mul(blocked_su2[c * 12 + k])
                .mul(omega_su2[x_dst].conj());
            let got = blocked_su2_g[c * 12 + k];
            su2_cov_err = su2_cov_err.max(q_frob_dist(got, expected));
        }
    }

    // Verify exact SU(3) gauge covariance on all 300 coarse links under random local Omega(x) in SU(3).
    // Use near-identity smoothed Haar configurations so path sums are well-conditioned (non-singular).
    let mut rng3 = DetRng::from_seed_u64(seed ^ 0x517c_c1b7_2722_0a95);
    let mut fine_su3 = Vec::with_capacity(625 * 12);
    for _ in 0..(625 * 12) {
        let r = random_haar_su3(&mut rng3);
        let blended = Matrix3::<Complex64>::identity() * Complex64::new(1.5, 0.0) + r;
        fine_su3.push(project_su3_covariant(&blended));
    }
    let omega_su3: Vec<Matrix3<Complex64>> = (0..625).map(|_| random_haar_su3(&mut rng3)).collect();
    let mut fine_su3_g = vec![Matrix3::<Complex64>::identity(); 625 * 12];
    for x in 0..625 {
        for k in 0..12 {
            let y = torus.neighbor[x * 24 + k];
            fine_su3_g[x * 12 + k] = omega_su3[x] * fine_su3[x * 12 + k] * omega_su3[y].adjoint();
        }
    }
    let blocked_su3 = torus.block_hurwitz_su3(&fine_su3);
    let blocked_su3_g = torus.block_hurwitz_su3(&fine_su3_g);
    let mut su3_cov_err = 0.0f64;
    let mut su3_unit_err = 0.0f64;
    let mut su3_det_err = 0.0f64;
    for c in 0..25 {
        let x_src = torus.coarse_fine_site[c];
        for k in 0..12 {
            let c_dst = torus.coarse_neighbor[c * 24 + k];
            let x_dst = torus.coarse_fine_site[c_dst];
            let u_b = blocked_su3[c * 12 + k];
            let expected = omega_su3[x_src] * u_b * omega_su3[x_dst].adjoint();
            let got = blocked_su3_g[c * 12 + k];
            su3_cov_err = su3_cov_err.max((got - expected).norm());
            su3_unit_err =
                su3_unit_err.max((u_b.adjoint() * u_b - Matrix3::<Complex64>::identity()).norm());
            su3_det_err = su3_det_err.max((mat3_det(&u_b) - Complex64::new(1.0, 0.0)).norm());
        }
    }

    let angle_rad = 2.0f64.atan();
    HurwitzBlockingVerification {
        mat_q5_det_exact: det_exact,
        mat_q5_transpose_mul_max_err: mtm_err,
        scale_factor: 5.0f64.sqrt(),
        block_volume: 25,
        center_plus_2t_orbit_decomposition: [1, 24],
        irrational_rotation_angle_rad: angle_rad,
        irrational_rotation_angle_deg: angle_rad * 180.0 / PI,
        fine_torus_sites: 625,
        coarse_torus_sites: 25,
        voronoi_partition_exact: voronoi_exact,
        voronoi_unique_sites_covered: site_owner.len(),
        paths_per_coarse_link: torus.hurwitz_paths_15[0].len(),
        all_paths_single_voronoi_crossing: all_paths_single_crossing,
        su2_gauge_covariance_max_err: su2_cov_err,
        su3_gauge_covariance_max_err: su3_cov_err,
        su3_unitarity_max_err: su3_unit_err,
        su3_det_one_max_err: su3_det_err,
    }
}

fn verify_bivector_continuum_isotropy(torus: &D4Torus625) -> f64 {
    // Compute sum_{tri per site} B_{mu nu} B_{rho sigma} over the 32 triangles incident to site 0
    // (weighted by 1/3 per vertex, i.e., summing all 96 vertex-anchored unordered triangles at 0
    // and dividing by 3). Verify it equals 4 * (delta_{mu rho} delta_{nu sigma} - delta_{mu sigma} delta_{nu rho}).
    let mut tensor = [[[[0.0f64; 4]; 4]; 4]; 4];
    let mut tri_at_origin = 0usize;
    for d1 in 0..24 {
        for d2 in (d1 + 1)..24 {
            let r1 = torus.roots24[d1];
            let r2 = torus.roots24[d2];
            let dot = r1[0] * r2[0] + r1[1] * r2[1] + r1[2] * r2[2] + r1[3] * r2[3];
            if dot != 1 {
                continue;
            }
            tri_at_origin += 1;
            let mut b = [[0.0f64; 4]; 4];
            for mu in 0..4 {
                for nu in 0..4 {
                    b[mu][nu] = 0.5 * ((r1[mu] * r2[nu] - r1[nu] * r2[mu]) as f64);
                }
            }
            for mu in 0..4 {
                for nu in 0..4 {
                    for rho in 0..4 {
                        for sig in 0..4 {
                            tensor[mu][nu][rho][sig] += b[mu][nu] * b[rho][sig] / 3.0;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(tri_at_origin, 96);
    let mut max_err = 0.0f64;
    for mu in 0..4 {
        for nu in 0..4 {
            for rho in 0..4 {
                for sig in 0..4 {
                    let d_mr = if mu == rho { 1.0 } else { 0.0 };
                    let d_ns = if nu == sig { 1.0 } else { 0.0 };
                    let d_ms = if mu == sig { 1.0 } else { 0.0 };
                    let d_nr = if nu == rho { 1.0 } else { 0.0 };
                    let target = 4.0 * (d_mr * d_ns - d_ms * d_nr);
                    max_err = max_err.max((tensor[mu][nu][rho][sig] - target).abs());
                }
            }
        }
    }
    max_err
}

fn compute_crossover_window_analytics(torus: &D4Torus625) -> CrossoverWindowAnalytics {
    let bivec_err = verify_bivector_continuum_isotropy(torus);
    let d4_delta_p = 3usize * (8 - 1); // 21
    let z4_delta_p = 4usize * (6 - 1); // 20

    // Exact Kotecky-Preiss strong-coupling polymer threshold: Phi(beta_strong) = 1 / (e * (1 + Delta_p))
    let d4_beta_strong = solve_char_excess_threshold(1.0 / (E * ((1 + d4_delta_p) as f64)));
    let z4_beta_strong = solve_char_excess_threshold(1.0 / (E * ((1 + z4_delta_p) as f64)));

    // Conservative rational lower bounds matching the Lean theorem (1/66 and 1/63).
    let d4_beta_strong_rat = 1.0 / 66.0;
    let z4_beta_strong_rat = 1.0 / 63.0;

    // Matched continuum coupling 4 / g_0^2 = 2 * beta_{D_4} = beta_{Z^4}.
    let d4_g_strong = 2.0 * d4_beta_strong;
    let z4_g_strong = z4_beta_strong;

    // Balaban small-field Peierls threshold at geodesic hemisphere cutoff eps_SF = 1/4:
    // beta_weak = 4 * ln(1 + Delta_p).
    let d4_beta_weak = 4.0 * ((1 + d4_delta_p) as f64).ln();
    let z4_beta_weak = 4.0 * ((1 + z4_delta_p) as f64).ln();

    let fixed_cont_weak = 12.0;
    let d4_fixed_ratio = fixed_cont_weak / d4_g_strong;
    let z4_fixed_ratio = fixed_cont_weak / z4_g_strong;

    CrossoverWindowAnalytics {
        d4_bivector_isotropy_max_err: bivec_err,
        d4_continuum_beta_factor: 2.0,
        z4_continuum_beta_factor: 1.0,
        d4_edges_per_plaquette: 3,
        z4_edges_per_plaquette: 4,
        d4_plaquettes_per_edge: 8,
        z4_plaquettes_per_edge: 6,
        d4_edge_adjacent_plaquettes: d4_delta_p,
        z4_edge_adjacent_plaquettes: z4_delta_p,
        d4_minimal_closed_cell_faces: 4,
        z4_minimal_closed_cell_faces: 6,
        d4_beta_strong_kp: d4_beta_strong,
        z4_beta_strong_kp: z4_beta_strong,
        d4_beta_strong_rational_lower: d4_beta_strong_rat,
        z4_beta_strong_rational_lower: z4_beta_strong_rat,
        d4_continuum_4_over_g0sq_strong: d4_g_strong,
        z4_continuum_4_over_g0sq_strong: z4_g_strong,
        strong_continuum_extension_ratio_d4_over_z4: d4_g_strong / z4_g_strong,
        d4_beta_weak_peierls: d4_beta_weak,
        z4_beta_weak_peierls: z4_beta_weak,
        d4_raw_window_ratio_weak_over_strong: d4_beta_weak / d4_beta_strong,
        z4_raw_window_ratio_weak_over_strong: z4_beta_weak / z4_beta_strong,
        d4_fixed_continuum_weak12_window_ratio: d4_fixed_ratio,
        z4_fixed_continuum_weak12_window_ratio: z4_fixed_ratio,
        fixed_continuum_window_narrowing_factor: z4_fixed_ratio / d4_fixed_ratio,
    }
}

fn run_d4_scan(
    torus: &D4Torus625,
    cont_grid: &[f64],
    therm: usize,
    meas: usize,
    seed: u64,
) -> LatticeCrossoverScan {
    let a_tri = 0.5 * 3.0f64.sqrt(); // Equilateral triangle area with edge sqrt(2)
    let a_rhombus = 2.0 * a_tri; // sqrt(3)

    let indexed: BTreeMap<usize, CouplingScanPoint> = cont_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = 0.5 * g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x9E37_79B9));
            let mut links = vec![Quat::identity(); 625 * 12];
            for _ in 0..therm {
                torus.sweep_heatbath_and_or(&mut links, beta, &mut rng);
            }

            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            let mut neg_sum = 0.0;
            let mut bp_sum = 0.0;
            let mut bneg_sum = 0.0;
            let mut b_ax_sum = 0.0;
            let mut b_mix_sum = 0.0;
            let mut w11_sum = 0.0;
            let mut w12_sum = 0.0;
            let mut w22_sum = 0.0;
            let mut iso_ax_sum = 0.0;
            let mut iso_dg_sum = 0.0;

            for _ in 0..meas {
                torus.sweep_heatbath_and_or(&mut links, beta, &mut rng);
                let (p, neg) = torus.measure_fine_plaquettes(&links);
                p_sum += p;
                p2_sum += p * p;
                neg_sum += neg;

                let coarse = torus.block_hurwitz_su2(&links);
                let (bp, bneg, bax, bmix) = torus.measure_coarse_plaquettes(&coarse);
                bp_sum += bp;
                bneg_sum += bneg;
                b_ax_sum += bax;
                b_mix_sum += bmix;

                let (w11, w12, w22) = torus.measure_wilson_loops(&links);
                w11_sum += w11;
                w12_sum += w12;
                w22_sum += w22;

                let (iax, idg) = torus.measure_isotropy_loops(&links);
                iso_ax_sum += iax;
                iso_dg_sum += idg;
            }

            let n = meas as f64;
            let p_mean = p_sum / n;
            let p_var = (p2_sum / n - p_mean * p_mean).max(0.0);
            let n_plaq = torus.triangles.len() as f64;
            let cv_per_site = beta * beta * n_plaq * n_plaq * p_var / 625.0;
            let bp_mean = bp_sum / n;
            let beta_eff = invert_su2_u1(bp_mean.max(0.0));

            let w11 = w11_sum / n;
            let w12 = w12_sum / n;
            let w22 = w22_sum / n;
            let creutz_phys = if w11 > 1e-9 && w22 > 1e-9 && w12.abs() > 1e-9 {
                let ratio = (w22 * w11) / (w12 * w12);
                if ratio > 1e-12 {
                    -ratio.ln() / a_rhombus
                } else {
                    0.0
                }
            } else {
                -p_mean.max(1e-9).ln() / a_tri
            };

            let iso_ax = iso_ax_sum / n;
            let iso_dg = iso_dg_sum / n;
            let area_iso = 2.0 * 2.0f64.sqrt();
            let v_ax = -iso_ax.max(1e-9).ln() / area_iso;
            let v_dg = -iso_dg.max(1e-9).ln() / area_iso;
            let iso_rel = if v_ax.abs() > 1e-9 {
                (v_ax - v_dg).abs() / v_ax.abs()
            } else {
                0.0
            };
            let coarse_orient_diff = ((b_ax_sum - b_mix_sum) / n).abs();

            (
                idx,
                CouplingScanPoint {
                    continuum_4_over_g0sq: g_inv,
                    beta_lattice: beta,
                    fine_plaquette_mean: p_mean,
                    specific_heat_per_site: cv_per_site,
                    fine_neg_plaquette_frac: neg_sum / n,
                    blocked_plaquette_mean: bp_mean,
                    blocked_neg_plaquette_frac: bneg_sum / n,
                    beta_eff_blocked: beta_eff,
                    wilson_1x1: w11,
                    wilson_1x2: w12,
                    wilson_2x2: w22,
                    creutz_sigma_phys_area: creutz_phys,
                    plaquette_area_law_proxy: -p_mean.max(1e-9).ln() / a_tri,
                    isotropy_loop_axial: iso_ax,
                    isotropy_loop_off_axis: iso_dg,
                    isotropy_area_norm_rel_diff: iso_rel,
                    extra_directional_metric: coarse_orient_diff,
                },
            )
        })
        .collect();

    let points: Vec<CouplingScanPoint> = indexed.into_values().collect();
    let monotone = points
        .windows(2)
        .all(|w| w[1].fine_plaquette_mean >= w[0].fine_plaquette_mean - 1e-3);
    let mut peak_cv = -1.0;
    let mut peak_beta = 0.0;
    for pt in &points {
        if pt.specific_heat_per_site > peak_cv {
            peak_cv = pt.specific_heat_per_site;
            peak_beta = pt.beta_lattice;
        }
    }

    // Hot-vs-cold thermalization parity check at peak_beta (no first-order hysteresis).
    let mut rng_hot = DetRng::from_seed_u64(seed ^ 0xA5A5_1234);
    let mut links_hot: Vec<Quat> = (0..625 * 12).map(|_| random_haar_su2(&mut rng_hot)).collect();
    let mut rng_cold = DetRng::from_seed_u64(seed ^ 0x5A5A_4321);
    let mut links_cold = vec![Quat::identity(); 625 * 12];
    for _ in 0..(therm + meas / 2) {
        torus.sweep_heatbath_and_or(&mut links_hot, peak_beta, &mut rng_hot);
        torus.sweep_heatbath_and_or(&mut links_cold, peak_beta, &mut rng_cold);
    }
    let (p_hot, _) = torus.measure_fine_plaquettes(&links_hot);
    let (p_cold, _) = torus.measure_fine_plaquettes(&links_cold);

    // Mean rotational isotropy relative diff across intermediate/weak couplings where loops > 0.02.
    let valid_iso: Vec<f64> = points
        .iter()
        .filter(|pt| pt.isotropy_loop_axial > 0.02 && pt.isotropy_loop_off_axis > 0.02)
        .map(|pt| pt.isotropy_area_norm_rel_diff)
        .collect();
    let mean_iso = if valid_iso.is_empty() {
        0.0
    } else {
        valid_iso.iter().sum::<f64>() / (valid_iso.len() as f64)
    };

    LatticeCrossoverScan {
        lattice: "D4_T625".to_string(),
        blocking_scheme: "hurwitz_norm5_15paths".to_string(),
        fine_sites: 625,
        coarse_sites: 25,
        therm_sweeps: therm,
        meas_sweeps: meas,
        plaquette_monotone_increasing: monotone,
        peak_specific_heat_per_site: peak_cv,
        peak_specific_heat_beta: peak_beta,
        hot_vs_cold_peak_plaq_diff: (p_hot - p_cold).abs(),
        mean_isotropy_rel_diff_across_crossover: mean_iso,
        points,
    }
}

fn run_z4_scan(
    torus: &Z4Torus,
    cont_grid: &[f64],
    therm: usize,
    meas: usize,
    seed: u64,
) -> LatticeCrossoverScan {
    let indexed: BTreeMap<usize, CouplingScanPoint> = cont_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x7F4A_7C15));
            let mut links = vec![Quat::identity(); torus.n_sites * 4];
            for _ in 0..therm {
                torus.sweep_heatbath_and_or(&mut links, beta, &mut rng);
            }

            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            let mut neg_sum = 0.0;
            let mut bp_sum = 0.0;
            let mut bneg_sum = 0.0;
            let mut w11_sum = 0.0;
            let mut w12_sum = 0.0;
            let mut w22_sum = 0.0;
            let mut iso_ax_sum = 0.0;
            let mut iso_face_sum = 0.0;
            let mut iso_body_sum = 0.0;

            for _ in 0..meas {
                torus.sweep_heatbath_and_or(&mut links, beta, &mut rng);
                let (p, neg) = torus.measure_fine_plaquettes(&links);
                p_sum += p;
                p2_sum += p * p;
                neg_sum += neg;

                let coarse = torus.block_factor2_su2(&links);
                let (bp, bneg) = torus.measure_coarse_plaquettes(&coarse);
                bp_sum += bp;
                bneg_sum += bneg;

                let (w11, w12, w22) = torus.measure_wilson_loops(&links);
                w11_sum += w11;
                w12_sum += w12;
                w22_sum += w22;

                let (iax, iface, ibody) = torus.measure_isotropy_loops(&links);
                iso_ax_sum += iax;
                iso_face_sum += iface;
                iso_body_sum += ibody;
            }

            let n = meas as f64;
            let p_mean = p_sum / n;
            let p_var = (p2_sum / n - p_mean * p_mean).max(0.0);
            let n_plaq = (torus.n_sites * 6) as f64;
            let cv_per_site = beta * beta * n_plaq * n_plaq * p_var / (torus.n_sites as f64);
            let bp_mean = bp_sum / n;
            let beta_eff = invert_su2_u1(bp_mean.max(0.0));

            let w11 = w11_sum / n;
            let w12 = w12_sum / n;
            let w22 = w22_sum / n;
            let creutz_phys = if w11 > 1e-9 && w22 > 1e-9 && w12.abs() > 1e-9 {
                let ratio = (w22 * w11) / (w12 * w12);
                if ratio > 1e-12 {
                    -ratio.ln()
                } else {
                    0.0
                }
            } else {
                -p_mean.max(1e-9).ln()
            };

            let iso_ax = iso_ax_sum / n;
            let iso_face = iso_face_sum / n;
            let iso_body = iso_body_sum / n;
            let v_ax = -iso_ax.max(1e-9).ln() / 2.0;
            let v_face = -iso_face.max(1e-9).ln() / 2.0f64.sqrt();
            let iso_rel = if v_ax.abs() > 1e-9 {
                (v_ax - v_face).abs() / v_ax.abs()
            } else {
                0.0
            };

            (
                idx,
                CouplingScanPoint {
                    continuum_4_over_g0sq: g_inv,
                    beta_lattice: beta,
                    fine_plaquette_mean: p_mean,
                    specific_heat_per_site: cv_per_site,
                    fine_neg_plaquette_frac: neg_sum / n,
                    blocked_plaquette_mean: bp_mean,
                    blocked_neg_plaquette_frac: bneg_sum / n,
                    beta_eff_blocked: beta_eff,
                    wilson_1x1: w11,
                    wilson_1x2: w12,
                    wilson_2x2: w22,
                    creutz_sigma_phys_area: creutz_phys,
                    plaquette_area_law_proxy: -p_mean.max(1e-9).ln(),
                    isotropy_loop_axial: iso_ax,
                    isotropy_loop_off_axis: iso_face,
                    isotropy_area_norm_rel_diff: iso_rel,
                    extra_directional_metric: iso_body,
                },
            )
        })
        .collect();

    let points: Vec<CouplingScanPoint> = indexed.into_values().collect();
    let monotone = points
        .windows(2)
        .all(|w| w[1].fine_plaquette_mean >= w[0].fine_plaquette_mean - 1e-3);
    let mut peak_cv = -1.0;
    let mut peak_beta = 0.0;
    for pt in &points {
        if pt.specific_heat_per_site > peak_cv {
            peak_cv = pt.specific_heat_per_site;
            peak_beta = pt.beta_lattice;
        }
    }

    let mut rng_hot = DetRng::from_seed_u64(seed ^ 0xB4B4_1234);
    let mut links_hot: Vec<Quat> = (0..torus.n_sites * 4)
        .map(|_| random_haar_su2(&mut rng_hot))
        .collect();
    let mut rng_cold = DetRng::from_seed_u64(seed ^ 0x4B4B_4321);
    let mut links_cold = vec![Quat::identity(); torus.n_sites * 4];
    for _ in 0..(therm + meas / 2) {
        torus.sweep_heatbath_and_or(&mut links_hot, peak_beta, &mut rng_hot);
        torus.sweep_heatbath_and_or(&mut links_cold, peak_beta, &mut rng_cold);
    }
    let (p_hot, _) = torus.measure_fine_plaquettes(&links_hot);
    let (p_cold, _) = torus.measure_fine_plaquettes(&links_cold);

    let valid_iso: Vec<f64> = points
        .iter()
        .filter(|pt| pt.isotropy_loop_axial > 0.02 && pt.isotropy_loop_off_axis > 0.02)
        .map(|pt| pt.isotropy_area_norm_rel_diff)
        .collect();
    let mean_iso = if valid_iso.is_empty() {
        0.0
    } else {
        valid_iso.iter().sum::<f64>() / (valid_iso.len() as f64)
    };

    LatticeCrossoverScan {
        lattice: format!("Z4_L{}", torus.l),
        blocking_scheme: "factor2_swendsen_staple".to_string(),
        fine_sites: torus.n_sites,
        coarse_sites: torus.nc_sites,
        therm_sweeps: therm,
        meas_sweeps: meas,
        plaquette_monotone_increasing: monotone,
        peak_specific_heat_per_site: peak_cv,
        peak_specific_heat_beta: peak_beta,
        hot_vs_cold_peak_plaq_diff: (p_hot - p_cold).abs(),
        mean_isotropy_rel_diff_across_crossover: mean_iso,
        points,
    }
}

fn verify_two_step_gauge_covariance(t15625: &D4Torus15625, seed: u64) -> f64 {
    let mut rng = DetRng::from_seed_u64(seed);
    let fine: Vec<Quat> = (0..15625 * 12).map(|_| random_haar_su2(&mut rng)).collect();
    let omega: Vec<Quat> = (0..15625).map(|_| random_haar_su2(&mut rng)).collect();
    let mut fine_g = vec![Quat::identity(); 15625 * 12];
    for x in 0..15625 {
        for k in 0..12 {
            let y = t15625.step_level(x, k, 125, &t15625.shift_l0);
            fine_g[x * 12 + k] = omega[x]
                .mul(fine[x * 12 + k])
                .mul(omega[y].conj())
                .normalized();
        }
    }
    let l1 = t15625.block_l0_to_l1(&fine);
    let l2 = t15625.block_l1_to_l2(&l1);
    let l1_g = t15625.block_l0_to_l1(&fine_g);
    let l2_g = t15625.block_l1_to_l2(&l1_g);

    let mut max_err = 0.0f64;
    for cu in 0..5 {
        for cv in 0..5 {
            let c = cu * 5 + cv;
            let x_src = (cu * 25) * 125 + (cv * 25);
            for k in 0..12 {
                let c_dst = t15625.step_level(c, k, 5, &t15625.shift_l2);
                let du = c_dst / 5;
                let dv = c_dst % 5;
                let x_dst = (du * 25) * 125 + (dv * 25);
                let expected = omega[x_src].mul(l2[c * 12 + k]).mul(omega[x_dst].conj());
                max_err = max_err.max(q_frob_dist(l2_g[c * 12 + k], expected));
            }
        }
    }
    max_err
}

fn iso_rel_diff_d4(iax: f64, idg: f64) -> f64 {
    let area_iso = 2.0 * 2.0f64.sqrt();
    let v_ax = -iax.max(1e-9).ln() / area_iso;
    let v_dg = -idg.max(1e-9).ln() / area_iso;
    if v_ax.abs() > 1e-9 {
        (v_ax - v_dg).abs() / v_ax.abs()
    } else {
        0.0
    }
}

fn run_two_step_hurwitz_rg(
    t15625: &D4Torus15625,
    cont_grid: &[f64],
    therm: usize,
    meas: usize,
    seed: u64,
) -> TwoStepHurwitzRgReport {
    let cov_err = verify_two_step_gauge_covariance(t15625, seed ^ 0x2222_5555);
    let indexed: BTreeMap<usize, TwoStepHurwitzRgPoint> = cont_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = 0.5 * g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x517C_C1B7));
            let mut l0 = vec![Quat::identity(); 15625 * 12];
            for _ in 0..therm {
                t15625.sweep_l0_heatbath_and_or(&mut l0, beta, &mut rng);
            }

            let mut p0_sum = 0.0;
            let mut p1_sum = 0.0;
            let mut p2_sum = 0.0;
            let mut ax0_sum = 0.0;
            let mut dg0_sum = 0.0;
            let mut ax1_sum = 0.0;
            let mut dg1_sum = 0.0;
            let mut ax2_sum = 0.0;
            let mut dg2_sum = 0.0;

            for _ in 0..meas {
                t15625.sweep_l0_heatbath_and_or(&mut l0, beta, &mut rng);
                p0_sum += t15625.measure_plaquettes_level(&l0, 125, &t15625.shift_l0);
                let (ax0, dg0) = t15625.measure_isotropy_level(&l0, 125, &t15625.shift_l0);
                ax0_sum += ax0;
                dg0_sum += dg0;

                let l1 = t15625.block_l0_to_l1(&l0);
                p1_sum += t15625.measure_plaquettes_level(&l1, 25, &t15625.shift_l1);
                let (ax1, dg1) = t15625.measure_isotropy_level(&l1, 25, &t15625.shift_l1);
                ax1_sum += ax1;
                dg1_sum += dg1;

                let l2 = t15625.block_l1_to_l2(&l1);
                p2_sum += t15625.measure_plaquettes_level(&l2, 5, &t15625.shift_l2);
                let (ax2, dg2) = t15625.measure_isotropy_level(&l2, 5, &t15625.shift_l2);
                ax2_sum += ax2;
                dg2_sum += dg2;
            }

            let n = meas as f64;
            let p0 = p0_sum / n;
            let p1 = p1_sum / n;
            let p2 = p2_sum / n;
            (
                idx,
                TwoStepHurwitzRgPoint {
                    continuum_4_over_g0sq: g_inv,
                    beta_step0: beta,
                    plaquette_step0: p0,
                    plaquette_step1: p1,
                    plaquette_step2: p2,
                    beta_eff_step0: invert_su2_u1(p0.max(0.0)),
                    beta_eff_step1: invert_su2_u1(p1.max(0.0)),
                    beta_eff_step2: invert_su2_u1(p2.max(0.0)),
                    iso_rel_diff_step0: iso_rel_diff_d4(ax0_sum / n, dg0_sum / n),
                    iso_rel_diff_step1: iso_rel_diff_d4(ax1_sum / n, dg1_sum / n),
                    iso_rel_diff_step2: iso_rel_diff_d4(ax2_sum / n, dg2_sum / n),
                },
            )
        })
        .collect();

    let points: Vec<TwoStepHurwitzRgPoint> = indexed.into_values().collect();
    let avg_resolved = |f: fn(&TwoStepHurwitzRgPoint) -> (f64, f64)| -> f64 {
        let vals: Vec<f64> = points
            .iter()
            .filter_map(|p| {
                let (plaq, iso) = f(p);
                if plaq > 0.35 {
                    Some(iso)
                } else {
                    None
                }
            })
            .collect();
        if vals.is_empty() {
            0.0
        } else {
            vals.iter().sum::<f64>() / (vals.len() as f64)
        }
    };
    let mean0 = avg_resolved(|p| (p.plaquette_step0, p.iso_rel_diff_step0));
    let mean1 = avg_resolved(|p| (p.plaquette_step1, p.iso_rel_diff_step1));
    let mean2 = avg_resolved(|p| (p.plaquette_step2, p.iso_rel_diff_step2));
    let deg1 = 2.0f64.atan() * 180.0 / PI;

    TwoStepHurwitzRgReport {
        torus_hierarchy: "D4_T15625 -> D4_T625 -> D4_T25".to_string(),
        sites_per_step: [15625, 625, 25],
        scale_per_step: [1.0, 5.0f64.sqrt(), 5.0],
        cumulative_rotation_deg: [0.0, deg1, 2.0 * deg1],
        two_step_su2_gauge_cov_max_err: cov_err,
        therm_sweeps: therm,
        meas_sweeps: meas,
        mean_iso_rel_diff_step0: mean0,
        mean_iso_rel_diff_step1: mean1,
        mean_iso_rel_diff_step2: mean2,
        points,
    }
}

fn run_su3_d4_scan(
    torus: &D4Torus625,
    cont_grid: &[f64],
    therm: usize,
    meas: usize,
    seed: u64,
) -> Su3LatticeScan {
    let indexed: BTreeMap<usize, Su3ScanPoint> = cont_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = 0.5 * g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x9E37_79B9));
            let mut links = vec![Matrix3::<Complex64>::identity(); 625 * 12];
            for _ in 0..therm {
                torus.sweep_su3_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut bp_sum = 0.0;
            let mut ax_sum = 0.0;
            let mut dg_sum = 0.0;
            for _ in 0..meas {
                torus.sweep_su3_heatbath_and_or(&mut links, beta, &mut rng);
                p_sum += torus.measure_fine_plaquettes_su3(&links);
                let coarse = torus.block_hurwitz_su3(&links);
                bp_sum += torus.measure_coarse_plaquettes_su3(&coarse);
                let (ax, dg) = torus.measure_isotropy_loops_su3(&links);
                ax_sum += ax;
                dg_sum += dg;
            }
            let n = meas as f64;
            let p_mean = p_sum / n;
            let bp_mean = bp_sum / n;
            let ax = ax_sum / n;
            let dg = dg_sum / n;
            (
                idx,
                Su3ScanPoint {
                    continuum_6_over_g0sq: g_inv,
                    beta_lattice: beta,
                    fine_plaquette_mean: p_mean,
                    blocked_plaquette_mean: bp_mean,
                    beta_eff_blocked: invert_su3_u1(bp_mean.max(0.0)),
                    isotropy_loop_axial: ax,
                    isotropy_loop_off_axis: dg,
                    isotropy_area_norm_rel_diff: iso_rel_diff_d4(ax, dg),
                },
            )
        })
        .collect();

    let points: Vec<Su3ScanPoint> = indexed.into_values().collect();
    let monotone = points
        .windows(2)
        .all(|w| w[1].fine_plaquette_mean >= w[0].fine_plaquette_mean - 2e-3);
    let valid_iso: Vec<f64> = points
        .iter()
        .filter(|pt| pt.isotropy_loop_axial > 0.02 && pt.isotropy_loop_off_axis > 0.02)
        .map(|pt| pt.isotropy_area_norm_rel_diff)
        .collect();
    let mean_iso = if valid_iso.is_empty() {
        0.0
    } else {
        valid_iso.iter().sum::<f64>() / (valid_iso.len() as f64)
    };

    Su3LatticeScan {
        gauge_group: "SU(3)".to_string(),
        lattice: "D4_T625".to_string(),
        blocking_scheme: "hurwitz_norm5_15paths_polar_su3".to_string(),
        fine_sites: 625,
        coarse_sites: 25,
        therm_sweeps: therm,
        meas_sweeps: meas,
        plaquette_monotone_increasing: monotone,
        mean_isotropy_rel_diff: mean_iso,
        points,
    }
}

fn run_su3_z4_scan(
    torus: &Z4Torus,
    cont_grid: &[f64],
    therm: usize,
    meas: usize,
    seed: u64,
) -> Su3LatticeScan {
    let indexed: BTreeMap<usize, Su3ScanPoint> = cont_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x7F4A_7C15));
            let mut links = vec![Matrix3::<Complex64>::identity(); torus.n_sites * 4];
            for _ in 0..therm {
                torus.sweep_su3_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut bp_sum = 0.0;
            let mut ax_sum = 0.0;
            let mut face_sum = 0.0;
            for _ in 0..meas {
                torus.sweep_su3_heatbath_and_or(&mut links, beta, &mut rng);
                p_sum += torus.measure_fine_plaquettes_su3(&links);
                let coarse = torus.block_factor2_su3(&links);
                bp_sum += torus.measure_coarse_plaquettes_su3(&coarse);
                let (ax, face) = torus.measure_isotropy_loops_su3(&links);
                ax_sum += ax;
                face_sum += face;
            }
            let n = meas as f64;
            let p_mean = p_sum / n;
            let bp_mean = bp_sum / n;
            let ax = ax_sum / n;
            let face = face_sum / n;
            let v_ax = -ax.max(1e-9).ln() / 2.0;
            let v_face = -face.max(1e-9).ln() / 2.0f64.sqrt();
            let iso_rel = if v_ax.abs() > 1e-9 {
                (v_ax - v_face).abs() / v_ax.abs()
            } else {
                0.0
            };
            (
                idx,
                Su3ScanPoint {
                    continuum_6_over_g0sq: g_inv,
                    beta_lattice: beta,
                    fine_plaquette_mean: p_mean,
                    blocked_plaquette_mean: bp_mean,
                    beta_eff_blocked: invert_su3_u1(bp_mean.max(0.0)),
                    isotropy_loop_axial: ax,
                    isotropy_loop_off_axis: face,
                    isotropy_area_norm_rel_diff: iso_rel,
                },
            )
        })
        .collect();

    let points: Vec<Su3ScanPoint> = indexed.into_values().collect();
    let monotone = points
        .windows(2)
        .all(|w| w[1].fine_plaquette_mean >= w[0].fine_plaquette_mean - 2e-3);
    let valid_iso: Vec<f64> = points
        .iter()
        .filter(|pt| pt.isotropy_loop_axial > 0.02 && pt.isotropy_loop_off_axis > 0.02)
        .map(|pt| pt.isotropy_area_norm_rel_diff)
        .collect();
    let mean_iso = if valid_iso.is_empty() {
        0.0
    } else {
        valid_iso.iter().sum::<f64>() / (valid_iso.len() as f64)
    };

    Su3LatticeScan {
        gauge_group: "SU(3)".to_string(),
        lattice: format!("Z4_L{}", torus.l),
        blocking_scheme: "factor2_swendsen_polar_su3".to_string(),
        fine_sites: torus.n_sites,
        coarse_sites: torus.nc_sites,
        therm_sweeps: therm,
        meas_sweeps: meas,
        plaquette_monotone_increasing: monotone,
        mean_isotropy_rel_diff: mean_iso,
        points,
    }
}

fn run_finite_size_cv(
    d4_small: &D4Torus625,
    d4_large: &D4Torus15625,
    smoke: bool,
    seed: u64,
) -> FiniteSizeSpecificHeatReport {
    let d4_grid = [2.30, 2.50, 2.65, 2.80, 3.00];
    let z4_grid = [1.95, 2.10, 2.22, 2.35, 2.50];
    let (therm_s, meas_s, therm_l, meas_l) = if smoke {
        (24usize, 40usize, 14usize, 24usize)
    } else {
        (50usize, 80usize, 24usize, 40usize)
    };

    // D4 small: T_625 (625 sites, 20,000 triangles)
    let d4_s_pts: Vec<FiniteSizePoint> = d4_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = 0.5 * g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x1010_2021));
            let mut links = vec![Quat::identity(); 625 * 12];
            for _ in 0..therm_s {
                d4_small.sweep_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            for _ in 0..meas_s {
                d4_small.sweep_heatbath_and_or(&mut links, beta, &mut rng);
                let (p, _) = d4_small.measure_fine_plaquettes(&links);
                p_sum += p;
                p2_sum += p * p;
            }
            let n = meas_s as f64;
            let pm = p_sum / n;
            let pv = (p2_sum / n - pm * pm).max(0.0);
            let n_plaq = 20000.0;
            let cv_plaq = beta * beta * n_plaq * pv;
            FiniteSizePoint {
                continuum_4_over_g0sq: g_inv,
                beta_lattice: beta,
                plaquette_mean: pm,
                cv_per_plaquette: cv_plaq,
                cv_per_site: cv_plaq * 32.0,
            }
        })
        .collect();

    // D4 large: T_15625 (15,625 sites, 500,000 triangles, 25x volume)
    let d4_l_pts: Vec<FiniteSizePoint> = d4_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = 0.5 * g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x2020_3031));
            let mut links = vec![Quat::identity(); 15625 * 12];
            for _ in 0..therm_l {
                d4_large.sweep_l0_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            for _ in 0..meas_l {
                d4_large.sweep_l0_heatbath_and_or(&mut links, beta, &mut rng);
                let p = d4_large.measure_plaquettes_level(&links, 125, &d4_large.shift_l0);
                p_sum += p;
                p2_sum += p * p;
            }
            let n = meas_l as f64;
            let pm = p_sum / n;
            let pv = (p2_sum / n - pm * pm).max(0.0);
            let n_plaq = 500000.0;
            let cv_plaq = beta * beta * n_plaq * pv;
            FiniteSizePoint {
                continuum_4_over_g0sq: g_inv,
                beta_lattice: beta,
                plaquette_mean: pm,
                cv_per_plaquette: cv_plaq,
                cv_per_site: cv_plaq * 32.0,
            }
        })
        .collect();

    let z4_4 = Z4Torus::new(4);
    let z4_8 = Z4Torus::new(8);

    // Z4 small: L = 4 (256 sites, 1,536 squares)
    let z4_s_pts: Vec<FiniteSizePoint> = z4_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x3030_4041));
            let mut links = vec![Quat::identity(); z4_4.n_sites * 4];
            for _ in 0..therm_s {
                z4_4.sweep_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            for _ in 0..meas_s {
                z4_4.sweep_heatbath_and_or(&mut links, beta, &mut rng);
                let (p, _) = z4_4.measure_fine_plaquettes(&links);
                p_sum += p;
                p2_sum += p * p;
            }
            let n = meas_s as f64;
            let pm = p_sum / n;
            let pv = (p2_sum / n - pm * pm).max(0.0);
            let n_plaq = (z4_4.n_sites * 6) as f64;
            let cv_plaq = beta * beta * n_plaq * pv;
            FiniteSizePoint {
                continuum_4_over_g0sq: g_inv,
                beta_lattice: beta,
                plaquette_mean: pm,
                cv_per_plaquette: cv_plaq,
                cv_per_site: cv_plaq * 6.0,
            }
        })
        .collect();

    // Z4 large: L = 8 (4,096 sites, 24,576 squares, 16x volume)
    let z4_l_pts: Vec<FiniteSizePoint> = z4_grid
        .par_iter()
        .enumerate()
        .map(|(idx, &g_inv)| {
            let beta = g_inv;
            let mut rng = DetRng::from_seed_u64(seed.wrapping_add((idx as u64 + 1) * 0x4040_5051));
            let mut links = vec![Quat::identity(); z4_8.n_sites * 4];
            for _ in 0..therm_s {
                z4_8.sweep_heatbath_and_or(&mut links, beta, &mut rng);
            }
            let mut p_sum = 0.0;
            let mut p2_sum = 0.0;
            for _ in 0..meas_s {
                z4_8.sweep_heatbath_and_or(&mut links, beta, &mut rng);
                let (p, _) = z4_8.measure_fine_plaquettes(&links);
                p_sum += p;
                p2_sum += p * p;
            }
            let n = meas_s as f64;
            let pm = p_sum / n;
            let pv = (p2_sum / n - pm * pm).max(0.0);
            let n_plaq = (z4_8.n_sites * 6) as f64;
            let cv_plaq = beta * beta * n_plaq * pv;
            FiniteSizePoint {
                continuum_4_over_g0sq: g_inv,
                beta_lattice: beta,
                plaquette_mean: pm,
                cv_per_plaquette: cv_plaq,
                cv_per_site: cv_plaq * 6.0,
            }
        })
        .collect();

    let summarize = |label: &str, n_sites: usize, n_plaquettes: usize, pts: Vec<FiniteSizePoint>| {
        let mut peak_p = -1.0;
        let mut peak_s = -1.0;
        let mut peak_b = 0.0;
        for pt in &pts {
            if pt.cv_per_plaquette > peak_p {
                peak_p = pt.cv_per_plaquette;
                peak_s = pt.cv_per_site;
                peak_b = pt.beta_lattice;
            }
        }
        FiniteSizeVolumeScan {
            label: label.to_string(),
            n_sites,
            n_plaquettes,
            peak_cv_per_plaquette: peak_p,
            peak_cv_per_site: peak_s,
            peak_beta: peak_b,
            points: pts,
        }
    };

    let d4_s = summarize("D4_T625", 625, 20000, d4_s_pts);
    let d4_l = summarize("D4_T15625", 15625, 500000, d4_l_pts);
    let z4_s = summarize("Z4_L4", 256, 1536, z4_s_pts);
    let z4_l = summarize("Z4_L8", 4096, 24576, z4_l_pts);

    let d4_vol_ratio = (d4_l.n_sites as f64) / (d4_s.n_sites as f64);
    let z4_vol_ratio = (z4_l.n_sites as f64) / (z4_s.n_sites as f64);
    let d4_cv_ratio = d4_l.peak_cv_per_plaquette / d4_s.peak_cv_per_plaquette.max(1e-12);
    let z4_cv_ratio = z4_l.peak_cv_per_plaquette / z4_s.peak_cv_per_plaquette.max(1e-12);
    // First-order transition would diverge proportionally to V2/V1 (25x on D4, 16x on Z4).
    let smooth = d4_cv_ratio < 0.25 * d4_vol_ratio && z4_cv_ratio < 0.25 * z4_vol_ratio;

    FiniteSizeSpecificHeatReport {
        d4_small: d4_s,
        d4_large: d4_l,
        d4_volume_ratio: d4_vol_ratio,
        d4_peak_cv_ratio_large_over_small: d4_cv_ratio,
        z4_small: z4_s,
        z4_large: z4_l,
        z4_volume_ratio: z4_vol_ratio,
        z4_peak_cv_ratio_large_over_small: z4_cv_ratio,
        smooth_crossover_no_first_order_divergence: smooth,
    }
}

pub fn run_study(smoke: bool) -> CrossoverBridgeReport {
    let t0 = Instant::now();
    let seed: u64 = 0xD4_55_42_00_00_00_00_04;
    let d4_torus = D4Torus625::build();
    let d4_torus_15625 = D4Torus15625::build(&d4_torus);
    let z4_torus = Z4Torus::new(6);

    let hurwitz = verify_hurwitz_blocking(&d4_torus, seed);
    let window = compute_crossover_window_analytics(&d4_torus);

    let (cont_grid, therm, meas): (Vec<f64>, usize, usize) = if smoke {
        (
            vec![0.6, 1.0, 1.4, 1.8, 2.1, 2.3, 2.6, 3.0, 3.6, 4.4],
            22,
            24,
        )
    } else {
        (
            vec![
                0.4, 0.8, 1.2, 1.6, 1.9, 2.1, 2.25, 2.4, 2.6, 2.9, 3.2, 3.6, 4.0, 4.6,
            ],
            80,
            100,
        )
    };

    let d4_scan = run_d4_scan(&d4_torus, &cont_grid, therm, meas, seed ^ 0x1111_2222);
    let z4_scan = run_z4_scan(&z4_torus, &cont_grid, therm, meas, seed ^ 0x3333_4444);

    // 2-step iterated Hurwitz norm-5 RG blocking on T_15625 -> T_625 -> T_25.
    let (rg2_grid, rg2_therm, rg2_meas) = if smoke {
        (vec![2.6, 3.0, 3.6, 4.4, 5.2], 12usize, 14usize)
    } else {
        (vec![2.3, 2.6, 3.0, 3.6, 4.4, 5.2], 24usize, 24usize)
    };
    let two_step_hurwitz_rg = run_two_step_hurwitz_rg(
        &d4_torus_15625,
        &rg2_grid,
        rg2_therm,
        rg2_meas,
        seed ^ 0x5555_6666,
    );

    // SU(3) matched-continuum blocking scan on D4 (625 -> 25) vs Z4 (1296 -> 81).
    let (su3_grid, su3_therm, su3_meas) = if smoke {
        (vec![3.6, 5.4, 6.4, 7.2, 8.0, 9.0], 14usize, 14usize)
    } else {
        (vec![3.0, 4.8, 5.6, 6.4, 7.2, 8.0, 9.0], 32usize, 32usize)
    };
    let su3_d4_scan = run_su3_d4_scan(
        &d4_torus,
        &su3_grid,
        su3_therm,
        su3_meas,
        seed ^ 0x7777_8888,
    );
    let su3_z4_scan = run_su3_z4_scan(
        &z4_torus,
        &su3_grid,
        su3_therm,
        su3_meas,
        seed ^ 0x9999_AAAA,
    );

    // Finite-size specific-heat peak comparison across two volumes on D4 (625 vs 15,625) and Z4 (256 vs 4,096).
    let finite_size_cv = run_finite_size_cv(&d4_torus, &d4_torus_15625, smoke, seed ^ 0xBBBB_CCCC);

    let mut comparison_summary = BTreeMap::new();
    comparison_summary.insert(
        "d4_mean_isotropy_rel_diff".to_string(),
        d4_scan.mean_isotropy_rel_diff_across_crossover,
    );
    comparison_summary.insert(
        "z4_mean_isotropy_rel_diff".to_string(),
        z4_scan.mean_isotropy_rel_diff_across_crossover,
    );
    let iso_improvement = if d4_scan.mean_isotropy_rel_diff_across_crossover > 1e-12 {
        z4_scan.mean_isotropy_rel_diff_across_crossover
            / d4_scan.mean_isotropy_rel_diff_across_crossover
    } else {
        0.0
    };
    comparison_summary.insert(
        "wilson_loop_isotropy_improvement_z4_over_d4".to_string(),
        iso_improvement,
    );
    comparison_summary.insert(
        "su3_d4_mean_isotropy_rel_diff".to_string(),
        su3_d4_scan.mean_isotropy_rel_diff,
    );
    comparison_summary.insert(
        "su3_z4_mean_isotropy_rel_diff".to_string(),
        su3_z4_scan.mean_isotropy_rel_diff,
    );
    let su3_iso_improvement = if su3_d4_scan.mean_isotropy_rel_diff > 1e-12 {
        su3_z4_scan.mean_isotropy_rel_diff / su3_d4_scan.mean_isotropy_rel_diff
    } else {
        0.0
    };
    comparison_summary.insert(
        "su3_wilson_loop_isotropy_improvement_z4_over_d4".to_string(),
        su3_iso_improvement,
    );
    comparison_summary.insert(
        "strong_continuum_extension_ratio_d4_over_z4".to_string(),
        window.strong_continuum_extension_ratio_d4_over_z4,
    );
    comparison_summary.insert(
        "d4_peak_specific_heat_per_site".to_string(),
        d4_scan.peak_specific_heat_per_site,
    );
    comparison_summary.insert(
        "z4_peak_specific_heat_per_site".to_string(),
        z4_scan.peak_specific_heat_per_site,
    );
    comparison_summary.insert(
        "d4_fss_peak_cv_ratio_15625_over_625".to_string(),
        finite_size_cv.d4_peak_cv_ratio_large_over_small,
    );
    comparison_summary.insert(
        "z4_fss_peak_cv_ratio_4096_over_256".to_string(),
        finite_size_cv.z4_peak_cv_ratio_large_over_small,
    );
    comparison_summary.insert(
        "two_step_rg_iso_step0".to_string(),
        two_step_hurwitz_rg.mean_iso_rel_diff_step0,
    );
    comparison_summary.insert(
        "two_step_rg_iso_step1".to_string(),
        two_step_hurwitz_rg.mean_iso_rel_diff_step1,
    );
    comparison_summary.insert(
        "two_step_rg_iso_step2".to_string(),
        two_step_hurwitz_rg.mean_iso_rel_diff_step2,
    );

    let smooth_ok = d4_scan.plaquette_monotone_increasing
        && z4_scan.plaquette_monotone_increasing
        && su3_d4_scan.plaquette_monotone_increasing
        && su3_z4_scan.plaquette_monotone_increasing
        && d4_scan.hot_vs_cold_peak_plaq_diff < 0.05
        && z4_scan.hot_vs_cold_peak_plaq_diff < 0.05
        && finite_size_cv.smooth_crossover_no_first_order_divergence;

    let honesty = TierCHonesty {
        continuum_4d_ym_mass_gap_proved: false,
        rigorous_crossover_window_closed_analytically: false,
        hurwitz_norm5_gauge_covariance_exact: hurwitz.su2_gauge_covariance_max_err < 1e-12
            && hurwitz.su3_gauge_covariance_max_err < 1e-12
            && two_step_hurwitz_rg.two_step_su2_gauge_cov_max_err < 1e-12,
        finite_volume_mc_smooth_crossover_observed: smooth_ok,
        unbridged_analytic_gap_d4_beta: [window.d4_beta_strong_kp, window.d4_beta_weak_peierls],
        unbridged_analytic_gap_z4_beta: [window.z4_beta_strong_kp, window.z4_beta_weak_peierls],
        remaining_analytic_obstruction: format!(
            "Analytic strong-coupling convergence stops at beta_strong(D4) = {:.5} (4/g_0^2 = {:.5}) while small-field Balaban Peierls stability starts at beta_weak(D4) = {:.3}; bridging the intermediate window [{:.5}, {:.3}] uniformly in volume without numerical Monte Carlo remains open.",
            window.d4_beta_strong_kp,
            window.d4_continuum_4_over_g0sq_strong,
            window.d4_beta_weak_peierls,
            window.d4_beta_strong_kp,
            window.d4_beta_weak_peierls
        ),
    };

    let mut report = CrossoverBridgeReport {
        title: "D4 Yang-Mills Crossover Bridge via Hurwitz Prime Blocking".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        seed,
        elapsed_ms: t0.elapsed().as_millis(),
        hurwitz_blocking: hurwitz,
        crossover_window: window,
        d4_scan,
        z4_scan,
        two_step_hurwitz_rg,
        su3_d4_scan,
        su3_z4_scan,
        finite_size_cv,
        comparison_summary,
        tier_c_honesty: honesty,
        report_sha256: String::new(),
    };

    // Hash deterministic physics payload (excluding wall-clock elapsed_ms).
    let mut hash_clone = report.clone();
    hash_clone.elapsed_ms = 0;
    let payload = to_pretty_json_deterministic(&hash_clone).expect("canonical JSON serialization");
    let digest = Sha256::digest(payload.as_bytes());
    let mut hex = String::with_capacity(64);
    for b in digest {
        hex.push_str(&format!("{:02x}", b));
    }
    report.report_sha256 = hex;
    report
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(true);
    let report = run_study(smoke);
    let json = match to_pretty_json_deterministic(&report) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("JSON serialization error: {e}");
            process::exit(1);
        }
    };
    if let Some(out) = args.out {
        let path = PathBuf::from(out);
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = fs::create_dir_all(parent) {
                    eprintln!("Failed to create parent directory: {e}");
                    process::exit(1);
                }
            }
        }
        match File::create(&path).and_then(|mut f| f.write_all(json.as_bytes())) {
            Ok(()) => {
                eprintln!(
                    "Wrote {} ({} mode, elapsed {} ms, sha256 {})",
                    path.display(),
                    report.mode,
                    report.elapsed_ms,
                    &report.report_sha256[..16]
                );
            }
            Err(e) => {
                eprintln!("Failed to write {}: {e}", path.display());
                process::exit(1);
            }
        }
    } else {
        print!("{json}");
    }
}

// =================================================================================================
// 6. UNIT TESTS (>= 6 RIGOROUS TESTS)
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hurwitz_norm5_matrix_det_and_orthogonality() {
        let m = Matrix4::from_fn(|i, j| MAT_Q5[i][j] as f64);
        let det = m.determinant();
        assert!((det - 25.0).abs() < 1e-12, "det(M_q5) = {det}");
        let mtm = m.transpose() * m;
        for i in 0..4 {
            for j in 0..4 {
                let target = if i == j { 5.0 } else { 0.0 };
                assert!((mtm[(i, j)] - target).abs() < 1e-12);
            }
        }
        // Check D_4 parity preservation on all 12 positive roots and norm^2 scaling by 5.
        for r in d4_pos_roots_12() {
            let mr = apply_mat_q5(r);
            assert_eq!((mr[0] + mr[1] + mr[2] + mr[3]).rem_euclid(2), 0);
            let nsq = mr[0] * mr[0] + mr[1] * mr[1] + mr[2] * mr[2] + mr[3] * mr[3];
            assert_eq!(nsq, 10);
        }
    }

    #[test]
    fn hurwitz_su2_and_su3_gauge_covariance_exact() {
        let torus = D4Torus625::build();
        let ver = verify_hurwitz_blocking(&torus, 0xCAFE_BABE_0001);
        assert_eq!(ver.mat_q5_det_exact, 25);
        assert!(ver.voronoi_partition_exact);
        assert_eq!(ver.voronoi_unique_sites_covered, 625);
        assert_eq!(ver.paths_per_coarse_link, 15);
        assert!(ver.all_paths_single_voronoi_crossing);
        assert!(
            ver.su2_gauge_covariance_max_err < 1e-12,
            "SU(2) cov err = {:e}",
            ver.su2_gauge_covariance_max_err
        );
        assert!(
            ver.su3_gauge_covariance_max_err < 1e-12,
            "SU(3) cov err = {:e}",
            ver.su3_gauge_covariance_max_err
        );
        assert!(ver.su3_unitarity_max_err < 1e-12);
        assert!(ver.su3_det_one_max_err < 1e-12);
    }

    #[test]
    fn su2_bessel_u1_bounds_and_monotonicity() {
        let grid = [0.05, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0];
        let mut prev = 0.0;
        for &b in &grid {
            let u = su2_u1(b);
            assert!(u > 0.0 && u < 1.0, "u_1({b}) = {u}");
            assert!(u > prev, "u_1 not strictly monotone at {b}");
            let b_inv = invert_su2_u1(u);
            assert!((b_inv - b).abs() < 1e-10, "invert mismatch at {b}: {b_inv}");
            prev = u;
        }
        // Small-beta asymptotic u_1(beta) ~ beta / 4.
        let small = su2_u1(1e-3);
        assert!((small - 2.5e-4).abs() < 1e-9);
    }

    #[test]
    fn d4_vs_z4_strong_coupling_and_bivector_isotropy() {
        let torus = D4Torus625::build();
        let w = compute_crossover_window_analytics(&torus);
        assert!(w.d4_bivector_isotropy_max_err < 1e-14);
        assert_eq!(w.d4_edge_adjacent_plaquettes, 21);
        assert_eq!(w.z4_edge_adjacent_plaquettes, 20);
        assert!(w.d4_beta_strong_kp > w.d4_beta_strong_rational_lower);
        assert!(w.z4_beta_strong_kp > w.z4_beta_strong_rational_lower);
        assert!(w.d4_beta_strong_kp < w.d4_beta_weak_peierls);
        assert!(w.z4_beta_strong_kp < w.z4_beta_weak_peierls);
        assert!(
            w.strong_continuum_extension_ratio_d4_over_z4 > 1.85
                && w.strong_continuum_extension_ratio_d4_over_z4 < 1.96
        );
    }

    #[test]
    fn z4_factor2_gauge_covariance_exact() {
        let z4 = Z4Torus::new(6);
        let mut rng = DetRng::from_seed_u64(0x1234_5678);
        let fine: Vec<Quat> = (0..z4.n_sites * 4)
            .map(|_| random_haar_su2(&mut rng))
            .collect();
        let omega: Vec<Quat> = (0..z4.n_sites)
            .map(|_| random_haar_su2(&mut rng))
            .collect();
        let mut fine_g = vec![Quat::identity(); z4.n_sites * 4];
        for x in 0..z4.n_sites {
            for mu in 0..4 {
                let y = z4.step_pos(x, mu);
                fine_g[x * 4 + mu] = omega[x]
                    .mul(fine[x * 4 + mu])
                    .mul(omega[y].conj())
                    .normalized();
            }
        }
        let b1 = z4.block_factor2_su2(&fine);
        let b2 = z4.block_factor2_su2(&fine_g);
        let mut max_err = 0.0f64;
        for c in 0..z4.nc_sites {
            let cc = z4.c_coords(c);
            let x_src = z4.idx([cc[0] * 2, cc[1] * 2, cc[2] * 2, cc[3] * 2]);
            for mu in 0..4 {
                let c_dst = z4.c_step_pos(c, mu);
                let cd = z4.c_coords(c_dst);
                let x_dst = z4.idx([cd[0] * 2, cd[1] * 2, cd[2] * 2, cd[3] * 2]);
                let expected = omega[x_src].mul(b1[c * 4 + mu]).mul(omega[x_dst].conj());
                max_err = max_err.max(q_frob_dist(b2[c * 4 + mu], expected));
            }
        }
        assert!(max_err < 1e-12, "Z4 cov err = {:e}", max_err);
    }

    #[test]
    fn two_step_hurwitz_15625_to_625_to_25_gauge_covariance_exact() {
        let t625 = D4Torus625::build();
        let t15625 = D4Torus15625::build(&t625);
        let err = verify_two_step_gauge_covariance(&t15625, 0xFACE_B00C_0002);
        assert!(err < 1e-12, "2-step Hurwitz SU(2) cov err = {:e}", err);
    }

    #[test]
    fn su3_weyl_u1_asymptotics_and_inversion() {
        let grid = [0.2, 1.0, 2.5, 5.0, 8.0, 12.0];
        let mut prev = 0.0;
        for &b in &grid {
            let u = su3_u1(b);
            assert!(u > 0.0 && u < 1.0, "su3_u1({b}) = {u}");
            assert!(u > prev, "su3_u1 not strictly monotone at {b}");
            let b_inv = invert_su3_u1(u);
            assert!((b_inv - b).abs() < 1e-7, "su3 invert mismatch at {b}: {b_inv}");
            prev = u;
        }
        // Small-beta asymptotic u_1^{SU(3)}(beta) = beta / 18 + beta^2 / 216 + O(beta^3).
        let b_small = 1e-2;
        let expected_small = b_small / 18.0 + b_small * b_small / 216.0;
        assert!(
            (su3_u1(b_small) - expected_small).abs() < 1e-8,
            "small-beta SU(3) mismatch: got {}, expected {}",
            su3_u1(b_small),
            expected_small
        );
    }

    #[test]
    fn su3_cabibbo_marinari_overrelaxation_preserves_action_and_unitarity() {
        let mut rng = DetRng::from_seed_u64(0x5030_1111_2222);
        let u = random_haar_su3(&mut rng);
        let staple = random_haar_su3(&mut rng) * Complex64::new(1.3, 0.0)
            + random_haar_su3(&mut rng) * Complex64::new(0.7, 0.0);
        let act_before = su3_re_tr_div3(&(u * staple.adjoint()));
        let u_or = cabibbo_marinari_or_su3(u, &staple);
        let act_after = su3_re_tr_div3(&(u_or * staple.adjoint()));
        assert!(
            (act_before - act_after).abs() < 1e-12,
            "SU(3) OR action drift: before={act_before}, after={act_after}"
        );
        let unit_err = (u_or.adjoint() * u_or - Matrix3::<Complex64>::identity()).norm();
        let det_err = (mat3_det(&u_or) - Complex64::new(1.0, 0.0)).norm();
        assert!(unit_err < 1e-12, "unitarity err = {:e}", unit_err);
        assert!(det_err < 1e-12, "det err = {:e}", det_err);
    }

    #[test]
    fn z4_factor2_su3_gauge_covariance_exact() {
        let z4 = Z4Torus::new(4);
        let mut rng = DetRng::from_seed_u64(0x9090_8080);
        let fine: Vec<Matrix3<Complex64>> = (0..z4.n_sites * 4)
            .map(|_| {
                let m = Matrix3::<Complex64>::identity() * Complex64::new(1.5, 0.0)
                    + random_haar_su3(&mut rng);
                project_su3_covariant(&m)
            })
            .collect();
        let omega: Vec<Matrix3<Complex64>> =
            (0..z4.n_sites).map(|_| random_haar_su3(&mut rng)).collect();
        let mut fine_g = vec![Matrix3::<Complex64>::identity(); z4.n_sites * 4];
        for x in 0..z4.n_sites {
            for mu in 0..4 {
                let y = z4.step_pos(x, mu);
                fine_g[x * 4 + mu] = omega[x] * fine[x * 4 + mu] * omega[y].adjoint();
            }
        }
        let b1 = z4.block_factor2_su3(&fine);
        let b2 = z4.block_factor2_su3(&fine_g);
        let mut max_err = 0.0f64;
        for c in 0..z4.nc_sites {
            let cc = z4.c_coords(c);
            let x_src = z4.idx([cc[0] * 2, cc[1] * 2, cc[2] * 2, cc[3] * 2]);
            for mu in 0..4 {
                let c_dst = z4.c_step_pos(c, mu);
                let cd = z4.c_coords(c_dst);
                let x_dst = z4.idx([cd[0] * 2, cd[1] * 2, cd[2] * 2, cd[3] * 2]);
                let expected = omega[x_src] * b1[c * 4 + mu] * omega[x_dst].adjoint();
                max_err = max_err.max((b2[c * 4 + mu] - expected).norm());
            }
        }
        assert!(max_err < 1e-12, "Z4 SU(3) cov err = {:e}", max_err);
    }

    #[test]
    fn smoke_run_is_bit_deterministic_and_honest() {
        let r1 = run_study(true);
        let r2 = run_study(true);
        assert_eq!(r1.report_sha256, r2.report_sha256);
        assert!(!r1.tier_c_honesty.continuum_4d_ym_mass_gap_proved);
        assert!(!r1.tier_c_honesty.rigorous_crossover_window_closed_analytically);
        assert!(r1.tier_c_honesty.hurwitz_norm5_gauge_covariance_exact);
        assert!(r1.d4_scan.plaquette_monotone_increasing);
        assert!(r1.z4_scan.plaquette_monotone_increasing);
        assert!(r1.su3_d4_scan.plaquette_monotone_increasing);
        assert!(r1.su3_z4_scan.plaquette_monotone_increasing);
        assert!(r1.two_step_hurwitz_rg.two_step_su2_gauge_cov_max_err < 1e-12);
        assert!(r1.finite_size_cv.smooth_crossover_no_first_order_divergence);
    }
}
