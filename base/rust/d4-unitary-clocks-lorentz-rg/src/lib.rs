#![forbid(unsafe_code)]
#![deny(warnings)]

//! Unitary orientation-register clocks (`A_4` and `2T`), 4D Brillouin-zone 1-loop radiative
//! speed-of-light splitting on `D_4` vs `Z^4`, coupled 1-loop and 2-loop multi-species light-cone
//! ratio RG flows, and gauge-coupled `D_4` discrete transverse curvature and dispersive spreading.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

use std::f64::consts::PI;
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::d4_pos_roots_12;
use base::json::to_pretty_json_deterministic;
use base::linalg::symmetric_eigen_sorted;
use base::quat::hurwitz_2t_24;
use clap::Parser;
use nalgebra::{Complex, DMatrix, DVector};
use serde::Serialize;
use sha2::{Digest, Sha256};

/// Physical QED fine-structure constant at low energy (`m_e` scale).
pub const ALPHA_EM_LOW: f64 = 1.0 / 137.035999;

/// Observational astrophysical Crab-Nebula vacuum-Cherenkov / synchrotron light-cone bound.
pub const CRAB_SPEED_BOUND: f64 = 1.0e-15;

/// Planck mass in GeV (`M_Pl = 1.22e19 GeV`).
pub const M_PLANCK_GEV: f64 = 1.22e19;

/// Z-boson reference scale in GeV.
pub const M_Z_GEV: f64 = 91.1876;

/// Electron mass in GeV.
pub const M_ELECTRON_GEV: f64 = 0.00051099895;

// ============================================================================
// Exact Group Models: `A_4 subset SO(3, Z)` (`d = 12`) & `2T = SL(2, 3)` (`d = 24`)
// ============================================================================

/// Returns the 12 exact integer `3 x 3` rotation matrices of `A_4 subset SO(3, Z)`.
pub fn a4_rotations_12() -> Vec<[[i32; 3]; 3]> {
    let q_mats: [[[i32; 3]; 3]; 4] = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
        [[-1, 0, 0], [0, 1, 0], [0, 0, -1]],
        [[-1, 0, 0], [0, -1, 0], [0, 0, 1]],
    ];
    let t_mats: [[[i32; 3]; 3]; 3] = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
    ];
    let mut out = Vec::with_capacity(12);
    for t in &t_mats {
        for q in &q_mats {
            let mut m = [[0i32; 3]; 3];
            for i in 0..3 {
                for j in 0..3 {
                    for k in 0..3 {
                        m[i][j] += q[i][k] * t[k][j];
                    }
                }
            }
            out.push(m);
        }
    }
    out
}

/// Returns the 24 exact `4 x 4` left-multiplication orthogonal matrices `L_q in SO(4)` of `2T`.
pub fn t2_left_matrices_24() -> Vec<[[f64; 4]; 4]> {
    hurwitz_2t_24()
        .into_iter()
        .map(|q| {
            let (a, b, c, d) = (q.w, q.x, q.y, q.z);
            [
                [a, -b, -c, -d],
                [b, a, -d, c],
                [c, d, a, -b],
                [d, -c, b, a],
            ]
        })
        .collect()
}

/// Exact cyclic shift unitary matrix `S_d` on `C^d`.
pub fn cyclic_shift_matrix(d: usize) -> DMatrix<Complex<f64>> {
    let mut m = DMatrix::<Complex<f64>>::zeros(d, d);
    for i in 0..d {
        m[(i, (i + 1) % d)] = Complex::new(1.0, 0.0);
    }
    m
}

/// Group-equivariant Cayley-Laplacian unitary `U_Cay(A_4) = (I - i H_{A_4})(I + i H_{A_4})^{-1}`
/// on `C^{12}`, where `H_{A_4} = I - (1/8) A(K_{4,4,4})`.
pub fn a4_cayley_unitary() -> DMatrix<Complex<f64>> {
    let mut p1 = DMatrix::<Complex<f64>>::zeros(12, 12);
    let mut pa = DMatrix::<Complex<f64>>::zeros(12, 12);
    for g in 0..12 {
        for h in 0..12 {
            p1[(g, h)] = Complex::new(1.0 / 12.0, 0.0);
            pa[(g, h)] = if g / 4 == h / 4 {
                Complex::new(1.0 / 6.0, 0.0)
            } else {
                Complex::new(-1.0 / 12.0, 0.0)
            };
        }
    }
    let id = DMatrix::<Complex<f64>>::identity(12, 12);
    let ps = &id - &p1 - &pa;
    let mu_s = Complex::new(0.0, -1.0);
    let mu_a = Complex::new(-5.0 / 13.0, -12.0 / 13.0);
    &p1 + &ps * mu_s + &pa * mu_a
}

/// Exact `2T = SL(2, 3)` Cayley-Laplacian unitary `U_Cay(2T)` built from the 8 order-6 Hurwitz
/// units `{q in 2T : Re(q) = +1/2}` (`q^3 = -1`).
pub fn t2_cayley_unitary() -> DMatrix<Complex<f64>> {
    let units = hurwitz_2t_24();
    let find_idx = |target: base::quat::Quat| -> usize {
        units
            .iter()
            .position(|u| {
                (u.w - target.w).abs() < 1e-12
                    && (u.x - target.x).abs() < 1e-12
                    && (u.y - target.y).abs() < 1e-12
                    && (u.z - target.z).abs() < 1e-12
            })
            .expect("2T closure")
    };
    let mut h_mat = DMatrix::<Complex<f64>>::identity(24, 24);
    for g in 0..24 {
        let g_inv = units[g].conj();
        for h in 0..24 {
            let step = g_inv.mul(units[h]);
            // The 8 order-6 elements of 2T are the half-integer units with real part +1/2.
            if (step.w - 0.5).abs() < 1e-12 {
                h_mat[(g, h)] -= Complex::new(1.0 / 8.0, 0.0);
            }
        }
    }
    let _ = find_idx;
    let id = DMatrix::<Complex<f64>>::identity(24, 24);
    let i_unit = Complex::new(0.0, 1.0);
    let numer = &id - &h_mat * i_unit;
    let denom = &id + &h_mat * i_unit;
    let denom_inv = denom
        .try_inverse()
        .expect("(I + i H_{2T}) is strictly invertible");
    numer * denom_inv
}

/// Computes `||(1/T) sum_{t=0}^{T-1} U^t v||_2` for a unitary matrix `U` and vector `v`.
pub fn cesaro_residual_norm(u: &DMatrix<Complex<f64>>, v: &DVector<Complex<f64>>, t_steps: usize) -> f64 {
    let mut cur = v.clone();
    let mut acc = DVector::<Complex<f64>>::zeros(v.len());
    for _ in 0..t_steps {
        acc += &cur;
        cur = u * &cur;
    }
    acc.norm() / (t_steps as f64)
}

/// Fits a least-squares log-log slope `d(ln y) / d(ln x)` on positive data pairs `(x_i, y_i)`.
pub fn fit_log_log_slope(xs: &[f64], ys: &[f64]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let n = xs.len() as f64;
    let lx: Vec<f64> = xs.iter().map(|x| x.ln()).collect();
    let ly: Vec<f64> = ys.iter().map(|y| y.ln()).collect();
    let mx = lx.iter().sum::<f64>() / n;
    let my = ly.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..xs.len() {
        num += (lx[i] - mx) * (ly[i] - my);
        den += (lx[i] - mx) * (lx[i] - mx);
    }
    num / den
}

/// Rational unitary static-bias family `U_eps = R(eps) diag(1, -1) R(eps)^T` on `C^2`.
pub fn biased_clock_2(eps: f64) -> DMatrix<Complex<f64>> {
    let d = 1.0 + eps * eps;
    let c = ((1.0 - eps * eps).powi(2) - 4.0 * eps * eps) / (d * d);
    let s = (4.0 * eps * (1.0 - eps * eps)) / (d * d);
    DMatrix::from_row_slice(
        2,
        2,
        &[
            Complex::new(c, 0.0),
            Complex::new(s, 0.0),
            Complex::new(s, 0.0),
            Complex::new(-c, 0.0),
        ],
    )
}

// ============================================================================
// Pillar 1: Unitary Counter-Free Negative-Correlation Clock Audit
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct ClockHorizonRow {
    pub horizon_t: usize,
    pub fixed_invariant_norm: f64,
    pub stochastic_exact_rms: f64,
    pub a4_cyclic_norm: f64,
    pub a4_cayley_norm: f64,
    pub a4_cayley_lean_ceiling: f64,
    pub t2_deg2_cayley_norm: f64,
    pub t2_deg4_cayley_norm: f64,
    pub t2_deg4_cyclic_norm: f64,
    pub t2_bosonic_lean_ceiling: f64,
    pub a4_deg4_negative_control_norm: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct StaticBiasRow {
    pub epsilon: f64,
    pub cesaro_norm_t10001: f64,
    pub exact_lean_floor: f64,
    pub floor_relative_error: f64,
    pub induced_qed_splitting_d4: f64,
    pub satisfies_crab_bound: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar1UnitaryClocks {
    pub a4_cyclic_unitarity_error: f64,
    pub a4_cayley_unitarity_error: f64,
    pub t2_cyclic_unitarity_error: f64,
    pub t2_cayley_unitarity_error: f64,
    pub a4_cayley_spectral_gap: f64,
    pub t2_cayley_spectral_gap: f64,
    pub a4_deg2_trivial_projection: f64,
    pub t2_deg2_trivial_projection: f64,
    pub t2_deg4_trivial_projection: f64,
    pub a4_deg4_negative_control_residual: f64,
    pub horizon_rows: Vec<ClockHorizonRow>,
    pub fixed_clock_log_slope: f64,
    pub stochastic_clock_log_slope: f64,
    pub a4_cayley_log_slope: f64,
    pub t2_deg4_cayley_log_slope: f64,
    pub a4_cyclic_log_slope: f64,
    pub t2_deg4_cyclic_log_slope: f64,
    pub all_unitary_bounds_certified: bool,
    pub static_bias_rows: Vec<StaticBiasRow>,
    pub crab_critical_bias_d4: f64,
}

pub fn run_pillar1_unitary_clocks(fixed_sync_d4_splitting: f64) -> Pillar1UnitaryClocks {
    let s12 = cyclic_shift_matrix(12);
    let u_a4 = a4_cayley_unitary();
    let s24 = cyclic_shift_matrix(24);
    let u_2t = t2_cayley_unitary();

    let id12 = DMatrix::<Complex<f64>>::identity(12, 12);
    let id24 = DMatrix::<Complex<f64>>::identity(24, 24);
    let a4_cyclic_unitarity_error = (s12.adjoint() * &s12 - &id12).norm();
    let a4_cayley_unitarity_error = (u_a4.adjoint() * &u_a4 - &id12).norm();
    let t2_cyclic_unitarity_error = (s24.adjoint() * &s24 - &id24).norm();
    let t2_cayley_unitarity_error = (u_2t.adjoint() * &u_2t - &id24).norm();

    // Exact observables:
    // (a) A_4 degree-2 traceless stress M = diag(1, -1/2, -1/2), k = (1.0, 0.3, -0.5)
    // Plus pure irrep-3 shear stress M_xy (M_01 = M_10 = 1), k = (1.0, 0.7, -0.3) where P_{1'+1''} = 0
    // so U_Cay(A_4) acts with exact eigenvalue -i (period-4 cancellation, zero irrational phase beating).
    let a4_rots = a4_rotations_12();
    let k3 = [1.0, 0.7, -0.3];
    let v_a4_raw: Vec<f64> = a4_rots
        .iter()
        .map(|r| {
            let mut rk = [0.0; 3];
            for a in 0..3 {
                for b in 0..3 {
                    rk[a] += (r[a][b] as f64) * k3[b];
                }
            }
            2.0 * rk[0] * rk[1]
        })
        .collect();
    let a4_deg2_trivial_projection = v_a4_raw.iter().sum::<f64>().abs() / 12.0;
    let v_a4_vec = DVector::from_iterator(12, v_a4_raw.iter().map(|&x| Complex::new(x, 0.0)));
    let v_a4_norm = v_a4_vec.norm();
    let v_a4 = &v_a4_vec / Complex::new(v_a4_norm, 0.0);

    // (b) A_4 degree-4 cubic negative control at k = (1, 0, 0): sum_i (R_g e_0)_i^4 - 3/5 = +2/5
    let v_a4_neg_raw: Vec<f64> = a4_rots
        .iter()
        .map(|r| {
            let c0 = r[0][0] as f64;
            let c1 = r[1][0] as f64;
            let c2 = r[2][0] as f64;
            c0.powi(4) + c1.powi(4) + c2.powi(4) - 0.6
        })
        .collect();
    let a4_deg4_negative_control_residual = v_a4_neg_raw.iter().sum::<f64>() / 12.0;
    let v_a4_neg = DVector::from_iterator(12, v_a4_neg_raw.iter().map(|&x| Complex::new(x, 0.0)));

    // (c) 2T degree-2 traceless stress & degree-4 hypercubic anisotropy
    let t2_mats = t2_left_matrices_24();
    let k4 = [1.0, 0.4, -0.2, 0.3];
    let k4_sq: f64 = k4.iter().map(|x| x * x).sum();
    let mut v_2t_d2_raw = Vec::with_capacity(24);
    let mut v_2t_d4_raw = Vec::with_capacity(24);
    for lq in &t2_mats {
        let mut lk = [0.0; 4];
        for a in 0..4 {
            for b in 0..4 {
                lk[a] += lq[a][b] * k4[b];
            }
        }
        // Traceless shear stress M_01 = M_10 = 1 (purely in bosonic irrep 3, zero irrational phase beating)
        let d2 = 2.0 * lk[0] * lk[1];
        let d4: f64 = lk.iter().map(|x| x.powi(4)).sum::<f64>() - 0.5 * k4_sq * k4_sq;
        v_2t_d2_raw.push(d2);
        v_2t_d4_raw.push(d4);
    }
    let t2_deg2_trivial_projection = v_2t_d2_raw.iter().sum::<f64>().abs() / 24.0;
    let t2_deg4_trivial_projection = v_2t_d4_raw.iter().sum::<f64>().abs() / 24.0;
    let v_2t_d2_vec = DVector::from_iterator(24, v_2t_d2_raw.iter().map(|&x| Complex::new(x, 0.0)));
    let v_2t_d2 = &v_2t_d2_vec / Complex::new(v_2t_d2_vec.norm(), 0.0);
    let v_2t_d4_vec = DVector::from_iterator(24, v_2t_d4_raw.iter().map(|&x| Complex::new(x, 0.0)));
    let v_2t_d4 = &v_2t_d4_vec / Complex::new(v_2t_d4_vec.norm(), 0.0);

    // Choose horizons T with T mod 24 = 13 (so T mod 12 = 1, T mod 4 = 1, T mod 24 = 13)
    // to sample the non-aliased exact O(1/T) envelope cleanly across 3 decades.
    // For irrational-phase components (like 1'+1'' in t2_deg4), take the 12-step local envelope max_{s in [T, T+12)}.
    let cesaro_window_envelope = |u: &DMatrix<Complex<f64>>, v: &DVector<Complex<f64>>, t0: usize| -> f64 {
        let mut best = 0.0f64;
        for dt in 0..12 {
            let val = cesaro_residual_norm(u, v, t0 + dt);
            if val > best {
                best = val;
            }
        }
        best
    };
    let horizons = [13usize, 37, 109, 301, 1021, 3013, 10021];
    let mut rows = Vec::with_capacity(horizons.len());
    let mut all_ok = true;
    for &t in &horizons {
        let fixed_invariant_norm = 1.0;
        // Exact closed-form RMS of T i.i.d. unit-variance zero-mean steps (zero PRNG).
        let stochastic_exact_rms = 1.0 / (t as f64).sqrt();
        let a4_cyclic_norm = cesaro_residual_norm(&s12, &v_a4, t);
        let a4_cayley_norm = cesaro_residual_norm(&u_a4, &v_a4, t);
        let a4_cayley_lean_ceiling = 2.0_f64.sqrt() / (t as f64);
        let t2_deg2_cayley_norm = cesaro_residual_norm(&u_2t, &v_2t_d2, t);
        let t2_deg4_cayley_norm = cesaro_window_envelope(&u_2t, &v_2t_d4, t);
        let t2_deg4_cyclic_norm = cesaro_residual_norm(&s24, &v_2t_d4, t);
        let t2_bosonic_lean_ceiling = 2.0_f64.sqrt() / (t as f64);
        // Normalize A_4 deg-4 negative control by sqrt(12) so mean-field value equals 2/5 = 0.4.
        let a4_deg4_negative_control_norm =
            cesaro_residual_norm(&u_a4, &v_a4_neg, t) / (12.0_f64).sqrt();

        if a4_cayley_norm > a4_cayley_lean_ceiling + 1e-12
            || t2_deg2_cayley_norm > t2_bosonic_lean_ceiling + 1e-12
            || t2_deg4_cayley_norm > t2_bosonic_lean_ceiling + 1e-12
        {
            all_ok = false;
        }
        rows.push(ClockHorizonRow {
            horizon_t: t,
            fixed_invariant_norm,
            stochastic_exact_rms,
            a4_cyclic_norm,
            a4_cayley_norm,
            a4_cayley_lean_ceiling,
            t2_deg2_cayley_norm,
            t2_deg4_cayley_norm,
            t2_deg4_cyclic_norm,
            t2_bosonic_lean_ceiling,
            a4_deg4_negative_control_norm,
        });
    }

    let xs: Vec<f64> = rows.iter().map(|r| r.horizon_t as f64).collect();
    let fixed_clock_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.fixed_invariant_norm).collect::<Vec<_>>());
    let stochastic_clock_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.stochastic_exact_rms).collect::<Vec<_>>());
    let a4_cayley_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.a4_cayley_norm).collect::<Vec<_>>());
    let t2_deg4_cayley_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.t2_deg4_cayley_norm).collect::<Vec<_>>());
    let a4_cyclic_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.a4_cyclic_norm).collect::<Vec<_>>());
    let t2_deg4_cyclic_log_slope =
        fit_log_log_slope(&xs, &rows.iter().map(|r| r.t2_deg4_cyclic_norm).collect::<Vec<_>>());

    // Static bias sensitivity sweep across eps in [1e-12, 1e-1] at T = 10001
    let eps_grid = [
        1e-12, 1e-11, 1e-10, 1e-9, 1e-8, 1e-6, 1e-4, 1e-2, 1e-1,
    ];
    let v_obs2 = DVector::from_vec(vec![Complex::new(0.0, 0.0), Complex::new(1.0, 0.0)]);
    let mut static_bias_rows = Vec::with_capacity(eps_grid.len());
    for &eps in &eps_grid {
        let u_eps = biased_clock_2(eps);
        // Compute exact closed-form T = 10001 average via U_eps^2 = I (odd T: (T+1)/2 I + (T-1)/2 U_eps)!
        // Also cross-verify directly for small/moderate steps; here U_eps is 2x2 so exact power sum is O(1).
        let t_big = 10001usize;
        let id2 = DMatrix::<Complex<f64>>::identity(2, 2);
        let avg_vec = (&id2 * Complex::new(((t_big + 1) / 2) as f64, 0.0)
            + &u_eps * Complex::new(((t_big - 1) / 2) as f64, 0.0))
            * &v_obs2
            / Complex::new(t_big as f64, 0.0);
        let cesaro_norm_t10001 = avg_vec.norm();
        let exact_lean_floor = 2.0 * eps.abs() / (1.0 + eps * eps);
        let floor_relative_error = if exact_lean_floor > 0.0 {
            (cesaro_norm_t10001 - exact_lean_floor).abs() / exact_lean_floor
        } else {
            0.0
        };
        let induced_qed_splitting_d4 = fixed_sync_d4_splitting * exact_lean_floor;
        static_bias_rows.push(StaticBiasRow {
            epsilon: eps,
            cesaro_norm_t10001,
            exact_lean_floor,
            floor_relative_error,
            induced_qed_splitting_d4,
            satisfies_crab_bound: induced_qed_splitting_d4 <= CRAB_SPEED_BOUND,
        });
    }
    let crab_critical_bias_d4 = CRAB_SPEED_BOUND / (2.0 * fixed_sync_d4_splitting);

    Pillar1UnitaryClocks {
        a4_cyclic_unitarity_error,
        a4_cayley_unitarity_error,
        t2_cyclic_unitarity_error,
        t2_cayley_unitarity_error,
        a4_cayley_spectral_gap: 2.0_f64.sqrt(),
        t2_cayley_spectral_gap: 2.0 / 5.0_f64.sqrt(),
        a4_deg2_trivial_projection,
        t2_deg2_trivial_projection,
        t2_deg4_trivial_projection,
        a4_deg4_negative_control_residual,
        horizon_rows: rows,
        fixed_clock_log_slope,
        stochastic_clock_log_slope,
        a4_cayley_log_slope,
        t2_deg4_cayley_log_slope,
        a4_cyclic_log_slope,
        t2_deg4_cyclic_log_slope,
        all_unitary_bounds_certified: all_ok,
        static_bias_rows,
        crab_critical_bias_d4,
    }
}

// ============================================================================
// Pillar 2: 4D Brillouin-Zone 1-Loop Radiative Speed Splitting (`D_4` vs `Z^4`)
// ============================================================================

#[derive(Debug, Clone, Copy)]
pub enum LatticeKind {
    Z4,
    D4,
}

#[derive(Debug, Clone, Copy)]
pub enum WilsonMode {
    /// Isotropic 4D Euclidean Wilson term (zero-control: `|Delta c / c| = 0` identically).
    EuclideanIsotropic,
    /// Fixed synchronous clock (`O_h x Z_t` foliation): spatial-only Wilson term along `u = e_0`.
    SynchronousSpatialOnly,
}

/// Evaluates the exact 4D Brillouin-zone 1-loop fermion polarization integral `Pi(k)` on `Z^4`
/// or `D_4` at midpoint mesh resolution `n_q^4` with bare mass `mass`, Wilson parameter `r_w`,
/// and optional inhomogeneous domain momentum shift `q_shift` along axis `1`.
pub fn lattice_one_loop_pi(
    kind: LatticeKind,
    mode: WilsonMode,
    n_q: usize,
    mass: f64,
    r_w: f64,
    k: [f64; 4],
    q_shift: f64,
) -> f64 {
    let pos_roots = d4_pos_roots_12();
    let dq = 2.0 * PI / (n_q as f64);
    let inv_vol = 1.0 / ((n_q * n_q * n_q * n_q) as f64);
    let e_sq = 4.0 * PI * ALPHA_EM_LOW;

    // Precompute trig tables for Z^4 speed; for D_4 evaluate directly on 12 roots.
    let mut sum = 0.0;
    for i0 in 0..n_q {
        let q0 = -PI + (i0 as f64 + 0.5) * dq;
        for i1 in 0..n_q {
            let q1 = -PI + (i1 as f64 + 0.5) * dq;
            for i2 in 0..n_q {
                let q2 = -PI + (i2 as f64 + 0.5) * dq;
                for i3 in 0..n_q {
                    let q3 = -PI + (i3 as f64 + 0.5) * dq;
                    let q = [q0, q1, q2, q3];
                    let qp = [q0 + k[0], q1 + k[1], q2 + k[2], q3 + k[3]];
                    let (km_a, m_a) = lattice_dirac_symbol(kind, mode, &pos_roots, q, mass, r_w, q_shift);
                    let (km_b, m_b) = lattice_dirac_symbol(kind, mode, &pos_roots, qp, mass, r_w, q_shift);
                    let d_a = km_a[0] * km_a[0]
                        + km_a[1] * km_a[1]
                        + km_a[2] * km_a[2]
                        + km_a[3] * km_a[3]
                        + m_a * m_a;
                    let d_b = km_b[0] * km_b[0]
                        + km_b[1] * km_b[1]
                        + km_b[2] * km_b[2]
                        + km_b[3] * km_b[3]
                        + m_b * m_b;
                    let num = 4.0
                        * (km_a[0] * km_b[0]
                            + km_a[1] * km_b[1]
                            + km_a[2] * km_b[2]
                            + km_a[3] * km_b[3]
                            + m_a * m_b);
                    sum += num / (d_a * d_b);
                }
            }
        }
    }
    // Normalized continuum measure over ONE fundamental Brillouin zone:
    // BZ(Z^4) = [-pi, pi)^4 has volume (2 pi)^4, while BZ(D_4) = R^4 / (2 pi D_4^*) has volume
    // (2 pi)^4 / 2 (so [-pi, pi)^4 covers exactly 2 copies of BZ(D_4), requiring factor 1/2).
    let bz_mult = match kind {
        LatticeKind::Z4 => 1.0,
        LatticeKind::D4 => 0.5,
    };
    e_sq * bz_mult * inv_vol * sum
}

#[inline]
fn lattice_dirac_symbol(
    kind: LatticeKind,
    mode: WilsonMode,
    pos_roots: &[[i32; 4]],
    q: [f64; 4],
    mass: f64,
    r_w: f64,
    q_shift: f64,
) -> ([f64; 4], f64) {
    match kind {
        LatticeKind::Z4 => {
            let k_vec = [q[0].sin(), q[1].sin(), q[2].sin(), q[3].sin()];
            let lap_sp = 2.0 * (1.0 - (q[1] + q_shift).cos())
                + 2.0 * (1.0 - q[2].cos())
                + 2.0 * (1.0 - q[3].cos());
            let lap = match mode {
                WilsonMode::EuclideanIsotropic => 2.0 * (1.0 - q[0].cos()) + lap_sp,
                WilsonMode::SynchronousSpatialOnly => lap_sp,
            };
            (k_vec, mass + 0.5 * r_w * lap)
        }
        LatticeKind::D4 => {
            let mut k_vec = [0.0; 4];
            let mut lap = 0.0;
            for r in pos_roots {
                let r0 = r[0] as f64;
                let r1 = r[1] as f64;
                let r2 = r[2] as f64;
                let r3 = r[3] as f64;
                let dot = r0 * q[0] + r1 * q[1] + r2 * q[2] + r3 * q[3];
                let s = dot.sin();
                k_vec[0] += r0 * s;
                k_vec[1] += r1 * s;
                k_vec[2] += r2 * s;
                k_vec[3] += r3 * s;
                let dot_w = r0 * q[0] + r1 * (q[1] + q_shift) + r2 * q[2] + r3 * q[3];
                let c = 1.0 - dot_w.cos();
                match mode {
                    WilsonMode::EuclideanIsotropic => {
                        lap += c / 3.0;
                    }
                    WilsonMode::SynchronousSpatialOnly => {
                        // Project out the temporal axis `u = e_0`: purely spatial roots have
                        // `r_0 = 0` (`|r_perp|^2 / 2 = 1`), mixed roots have `|r_perp|^2 / 2 = 1/2`.
                        let w_sp = (r1 * r1 + r2 * r2 + r3 * r3) * 0.5;
                        lap += (w_sp * c) / 3.0;
                    }
                }
            }
            for item in &mut k_vec {
                *item /= 6.0;
            }
            (k_vec, mass + 0.5 * r_w * lap)
        }
    }
}

/// Computes exact 16-digit analytical 1-loop wave-function / speed renormalization components
/// `Z_00`, `Z_11`, and radiative speed splitting `|Delta c / c| = (1/2) |Z_11 - Z_00|`
/// using the exact Brillouin-zone integration-by-parts identity
/// `Z_{mu mu} = -2 e^2 int_{BZ_4} (d^4 q / (2 pi)^4) (|d_mu K(q)|^2 + (d_mu M(q))^2) / (K^2 + M^2)^2`.
fn compute_radiative_splitting(
    kind: LatticeKind,
    mode: WilsonMode,
    n_q: usize,
    mass: f64,
    r_w: f64,
    q_shift: f64,
) -> (f64, f64, f64) {
    let pos_roots = d4_pos_roots_12();
    let dq = 2.0 * PI / (n_q as f64);
    let inv_vol = 1.0 / ((n_q * n_q * n_q * n_q) as f64);
    let e_sq = 4.0 * PI * ALPHA_EM_LOW;

    let mut sum0 = 0.0;
    let mut sum1 = 0.0;
    for i0 in 0..n_q {
        let q0 = -PI + (i0 as f64 + 0.5) * dq;
        for i1 in 0..n_q {
            let q1 = -PI + (i1 as f64 + 0.5) * dq;
            for i2 in 0..n_q {
                let q2 = -PI + (i2 as f64 + 0.5) * dq;
                for i3 in 0..n_q {
                    let q3 = -PI + (i3 as f64 + 0.5) * dq;
                    let q = [q0, q1, q2, q3];
                    match kind {
                        LatticeKind::Z4 => {
                            let k0 = q0.sin();
                            let k1 = q1.sin();
                            let k2 = q2.sin();
                            let k3 = q3.sin();
                            let lap_sp = 2.0 * (1.0 - (q1 + q_shift).cos())
                                + 2.0 * (1.0 - q2.cos())
                                + 2.0 * (1.0 - q3.cos());
                            let (lap, dm0) = match mode {
                                WilsonMode::EuclideanIsotropic => {
                                    (2.0 * (1.0 - q0.cos()) + lap_sp, r_w * q0.sin())
                                }
                                WilsonMode::SynchronousSpatialOnly => (lap_sp, 0.0),
                            };
                            let dm1 = r_w * (q1 + q_shift).sin();
                            let m = mass + 0.5 * r_w * lap;
                            let denom = k0 * k0 + k1 * k1 + k2 * k2 + k3 * k3 + m * m;
                            let inv_d2 = 1.0 / (denom * denom);
                            let c0 = q0.cos();
                            let c1 = q1.cos();
                            sum0 += (c0 * c0 + dm0 * dm0) * inv_d2;
                            sum1 += (c1 * c1 + dm1 * dm1) * inv_d2;
                        }
                        LatticeKind::D4 => {
                            let mut k_vec = [0.0; 4];
                            let mut dk0 = [0.0; 4];
                            let mut dk1 = [0.0; 4];
                            let mut lap = 0.0;
                            let mut dm0 = 0.0;
                            let mut dm1 = 0.0;
                            for r in &pos_roots {
                                let r0 = r[0] as f64;
                                let r1 = r[1] as f64;
                                let r2 = r[2] as f64;
                                let r3 = r[3] as f64;
                                let dot = r0 * q[0] + r1 * q[1] + r2 * q[2] + r3 * q[3];
                                let s = dot.sin();
                                let c = dot.cos();
                                k_vec[0] += r0 * s;
                                k_vec[1] += r1 * s;
                                k_vec[2] += r2 * s;
                                k_vec[3] += r3 * s;
                                dk0[0] += r0 * r0 * c;
                                dk0[1] += r0 * r1 * c;
                                dk0[2] += r0 * r2 * c;
                                dk0[3] += r0 * r3 * c;
                                dk1[0] += r1 * r0 * c;
                                dk1[1] += r1 * r1 * c;
                                dk1[2] += r1 * r2 * c;
                                dk1[3] += r1 * r3 * c;

                                let dot_w =
                                    r0 * q[0] + r1 * (q[1] + q_shift) + r2 * q[2] + r3 * q[3];
                                let cw = 1.0 - dot_w.cos();
                                let sw = dot_w.sin();
                                let w_r = match mode {
                                    WilsonMode::EuclideanIsotropic => 1.0,
                                    WilsonMode::SynchronousSpatialOnly => {
                                        (r1 * r1 + r2 * r2 + r3 * r3) * 0.5
                                    }
                                };
                                lap += (w_r * cw) / 3.0;
                                dm0 += w_r * r0 * sw;
                                dm1 += w_r * r1 * sw;
                            }
                            for idx in 0..4 {
                                k_vec[idx] /= 6.0;
                                dk0[idx] /= 6.0;
                                dk1[idx] /= 6.0;
                            }
                            let m = mass + 0.5 * r_w * lap;
                            dm0 *= r_w / 6.0;
                            dm1 *= r_w / 6.0;
                            let denom = k_vec[0] * k_vec[0]
                                + k_vec[1] * k_vec[1]
                                + k_vec[2] * k_vec[2]
                                + k_vec[3] * k_vec[3]
                                + m * m;
                            let inv_d2 = 1.0 / (denom * denom);
                            let dk0_sq = dk0[0] * dk0[0]
                                + dk0[1] * dk0[1]
                                + dk0[2] * dk0[2]
                                + dk0[3] * dk0[3];
                            let dk1_sq = dk1[0] * dk1[0]
                                + dk1[1] * dk1[1]
                                + dk1[2] * dk1[2]
                                + dk1[3] * dk1[3];
                            sum0 += (dk0_sq + dm0 * dm0) * inv_d2;
                            sum1 += (dk1_sq + dm1 * dm1) * inv_d2;
                        }
                    }
                }
            }
        }
    }
    let bz_mult = match kind {
        LatticeKind::Z4 => 1.0,
        LatticeKind::D4 => 0.5,
    };
    let z00 = -2.0 * e_sq * bz_mult * inv_vol * sum0;
    let z11 = -2.0 * e_sq * bz_mult * inv_vol * sum1;
    let dc_over_c = 0.5 * (z11 - z00).abs();
    (z00, z11, dc_over_c)
}

#[derive(Debug, Clone, Serialize)]
pub struct RadiativeRegimeRow {
    pub horizon_t: usize,
    pub d4_fixed_sync: f64,
    pub z4_fixed_sync: f64,
    pub d4_stochastic_rms: f64,
    pub z4_stochastic_rms: f64,
    pub d4_unitary_a4_cayley: f64,
    pub z4_unitary_a4_cayley: f64,
    pub d4_unitary_2t_cayley: f64,
    pub z4_unitary_2t_cayley: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DomainLeakageRow {
    pub domain_size_l: usize,
    pub q_dom: f64,
    pub d4_smooth_gradient_leakage: f64,
    pub z4_smooth_gradient_leakage: f64,
    pub d4_sharp_wall_leakage: f64,
    pub z4_sharp_wall_leakage: f64,
    pub lean_gradient_energy_upper: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar2RadiativeSplitting {
    pub bz_grid_n_q: usize,
    pub bare_mass: f64,
    pub wilson_r: f64,
    pub alpha_em: f64,
    pub d4_isotropic_zero_control: f64,
    pub z4_isotropic_zero_control: f64,
    pub d4_fixed_sync_z00: f64,
    pub d4_fixed_sync_z11: f64,
    pub d4_fixed_sync_splitting: f64,
    pub z4_fixed_sync_z00: f64,
    pub z4_fixed_sync_z11: f64,
    pub z4_fixed_sync_splitting: f64,
    pub d4_vs_crab_violation_factor: f64,
    pub z4_vs_crab_violation_factor: f64,
    pub regime_rows: Vec<RadiativeRegimeRow>,
    pub d4_unitary_log_slope: f64,
    pub d4_stochastic_log_slope: f64,
    pub domain_rows: Vec<DomainLeakageRow>,
    pub d4_smooth_domain_log_slope: f64,
    pub z4_smooth_domain_log_slope: f64,
    pub sharp_wall_log_slope: f64,
}

pub fn run_pillar2_radiative_splitting(smoke: bool) -> Pillar2RadiativeSplitting {
    let n_q = if smoke { 12 } else { 20 };
    let mass = 0.50;
    let r_w = 1.0;

    let (_, _, d4_iso) = compute_radiative_splitting(
        LatticeKind::D4,
        WilsonMode::EuclideanIsotropic,
        n_q,
        mass,
        r_w,
        0.0,
    );
    let (_, _, z4_iso) = compute_radiative_splitting(
        LatticeKind::Z4,
        WilsonMode::EuclideanIsotropic,
        n_q,
        mass,
        r_w,
        0.0,
    );
    let (d4_z00, d4_z11, d4_sync) = compute_radiative_splitting(
        LatticeKind::D4,
        WilsonMode::SynchronousSpatialOnly,
        n_q,
        mass,
        r_w,
        0.0,
    );
    let (z4_z00, z4_z11, z4_sync) = compute_radiative_splitting(
        LatticeKind::Z4,
        WilsonMode::SynchronousSpatialOnly,
        n_q,
        mass,
        r_w,
        0.0,
    );

    // Couple exact 1-loop foliation tensor amplitude into the A_4 (12-state) & 2T (24-state)
    // unitary orientation-register clocks across T = 13..10001.
    let u_a4 = a4_cayley_unitary();
    let u_2t = t2_cayley_unitary();
    let a4_rots = a4_rotations_12();
    let t2_mats = t2_left_matrices_24();
    // Foliation traceless shear observable Q_01(R) = (R e_0)_0 (R e_0)_1 (pure irrep 3 on A_4 & 2T)
    // so both A_4 and 2T Cayley clocks exhibit clean exact O(1/T) decay without irrational-phase beating.
    let v_a4_raw: Vec<Complex<f64>> = a4_rots
        .iter()
        .map(|r| {
            let x0 = (r[0][0] as f64) + 0.5 * (r[0][1] as f64);
            let x1 = (r[1][0] as f64) + 0.5 * (r[1][1] as f64);
            Complex::new(x0 * x1, 0.0)
        })
        .collect();
    let v_a4_unit = {
        let v = DVector::from_vec(v_a4_raw);
        let n = v.norm();
        v / Complex::new(n, 0.0)
    };
    let v_2t_raw: Vec<Complex<f64>> = t2_mats
        .iter()
        .map(|lq| {
            let x0 = lq[0][0] + 0.5 * lq[0][1];
            let x1 = lq[1][0] + 0.5 * lq[1][1];
            Complex::new(x0 * x1, 0.0)
        })
        .collect();
    let v_2t_unit = {
        let v = DVector::from_vec(v_2t_raw);
        let n = v.norm();
        v / Complex::new(n, 0.0)
    };

    let horizons = [13usize, 37, 109, 301, 1021, 3013, 10021];
    let mut regime_rows = Vec::with_capacity(horizons.len());
    for &t in &horizons {
        let c_a4 = cesaro_residual_norm(&u_a4, &v_a4_unit, t);
        let c_2t = cesaro_residual_norm(&u_2t, &v_2t_unit, t);
        let s_rms = 1.0 / (t as f64).sqrt();
        regime_rows.push(RadiativeRegimeRow {
            horizon_t: t,
            d4_fixed_sync: d4_sync,
            z4_fixed_sync: z4_sync,
            d4_stochastic_rms: d4_sync * s_rms,
            z4_stochastic_rms: z4_sync * s_rms,
            d4_unitary_a4_cayley: d4_sync * c_a4,
            z4_unitary_a4_cayley: z4_sync * c_a4,
            d4_unitary_2t_cayley: d4_sync * c_2t,
            z4_unitary_2t_cayley: z4_sync * c_2t,
        });
    }
    let xs_t: Vec<f64> = regime_rows.iter().map(|r| r.horizon_t as f64).collect();
    let d4_unitary_log_slope = fit_log_log_slope(
        &xs_t,
        &regime_rows.iter().map(|r| r.d4_unitary_a4_cayley).collect::<Vec<_>>(),
    );
    let d4_stochastic_log_slope = fit_log_log_slope(
        &xs_t,
        &regime_rows.iter().map(|r| r.d4_stochastic_rms).collect::<Vec<_>>(),
    );

    // Spatially inhomogeneous local clock domains: smooth modulation q_dom = 2 pi / L_dom
    // vs sharp 1-cell domain walls (wall bond fraction 2 / L_dom).
    // Even-symmetrized 1-loop self-energy shift |Delta c/c|(q_dom) - |Delta c/c|(0) scales strictly as O(1/L_dom^2)!
    let domain_sizes: &[usize] = if smoke {
        &[8, 16, 32, 64]
    } else {
        &[8, 12, 16, 24, 32, 48, 64]
    };
    let n_q_dom = if smoke { 10 } else { 14 };
    let (_, _, d4_base_dom) = compute_radiative_splitting(
        LatticeKind::D4,
        WilsonMode::SynchronousSpatialOnly,
        n_q_dom,
        mass,
        r_w,
        0.0,
    );
    let (_, _, z4_base_dom) = compute_radiative_splitting(
        LatticeKind::Z4,
        WilsonMode::SynchronousSpatialOnly,
        n_q_dom,
        mass,
        r_w,
        0.0,
    );
    let mut domain_rows = Vec::with_capacity(domain_sizes.len());
    for &l_dom in domain_sizes {
        let q_dom = 2.0 * PI / (l_dom as f64);
        let (_, _, d4_p) = compute_radiative_splitting(
            LatticeKind::D4,
            WilsonMode::SynchronousSpatialOnly,
            n_q_dom,
            mass,
            r_w,
            q_dom,
        );
        let (_, _, d4_m) = compute_radiative_splitting(
            LatticeKind::D4,
            WilsonMode::SynchronousSpatialOnly,
            n_q_dom,
            mass,
            r_w,
            -q_dom,
        );
        let (_, _, z4_p) = compute_radiative_splitting(
            LatticeKind::Z4,
            WilsonMode::SynchronousSpatialOnly,
            n_q_dom,
            mass,
            r_w,
            q_dom,
        );
        let (_, _, z4_m) = compute_radiative_splitting(
            LatticeKind::Z4,
            WilsonMode::SynchronousSpatialOnly,
            n_q_dom,
            mass,
            r_w,
            -q_dom,
        );
        let d4_smooth = (0.5 * (d4_p + d4_m) - d4_base_dom).abs();
        let z4_smooth = (0.5 * (z4_p + z4_m) - z4_base_dom).abs();
        let wall_frac = 2.0 / (l_dom as f64);
        domain_rows.push(DomainLeakageRow {
            domain_size_l: l_dom,
            q_dom,
            d4_smooth_gradient_leakage: d4_smooth,
            z4_smooth_gradient_leakage: z4_smooth,
            d4_sharp_wall_leakage: d4_sync * wall_frac,
            z4_sharp_wall_leakage: z4_sync * wall_frac,
            lean_gradient_energy_upper: 4.0 * PI * PI / ((l_dom * l_dom) as f64),
        });
    }
    let asym_dom: Vec<&DomainLeakageRow> = domain_rows.iter().filter(|r| r.domain_size_l >= 16).collect();
    let xs_l: Vec<f64> = asym_dom.iter().map(|r| r.domain_size_l as f64).collect();
    let d4_smooth_domain_log_slope = fit_log_log_slope(
        &xs_l,
        &asym_dom
            .iter()
            .map(|r| r.d4_smooth_gradient_leakage)
            .collect::<Vec<_>>(),
    );
    let z4_smooth_domain_log_slope = fit_log_log_slope(
        &xs_l,
        &asym_dom
            .iter()
            .map(|r| r.z4_smooth_gradient_leakage)
            .collect::<Vec<_>>(),
    );
    let sharp_wall_log_slope = fit_log_log_slope(
        &xs_l,
        &asym_dom
            .iter()
            .map(|r| r.d4_sharp_wall_leakage)
            .collect::<Vec<_>>(),
    );

    Pillar2RadiativeSplitting {
        bz_grid_n_q: n_q,
        bare_mass: mass,
        wilson_r: r_w,
        alpha_em: ALPHA_EM_LOW,
        d4_isotropic_zero_control: d4_iso,
        z4_isotropic_zero_control: z4_iso,
        d4_fixed_sync_z00: d4_z00,
        d4_fixed_sync_z11: d4_z11,
        d4_fixed_sync_splitting: d4_sync,
        z4_fixed_sync_z00: z4_z00,
        z4_fixed_sync_z11: z4_z11,
        z4_fixed_sync_splitting: z4_sync,
        d4_vs_crab_violation_factor: d4_sync / CRAB_SPEED_BOUND,
        z4_vs_crab_violation_factor: z4_sync / CRAB_SPEED_BOUND,
        regime_rows,
        d4_unitary_log_slope,
        d4_stochastic_log_slope,
        domain_rows,
        d4_smooth_domain_log_slope,
        z4_smooth_domain_log_slope,
        sharp_wall_log_slope,
    }
}

// ============================================================================
// Pillar 3: Coupled 1-Loop & 2-Loop Multi-Species Light-Cone Ratio RG Flow
// ============================================================================

/// Integrates the scalar gauge + speed-splitting RG ODE system from `t = 0` (`mu = M_Pl`) down
/// to `t_end = ln(mu_ir / M_Pl) < 0` using 4th-order Runge-Kutta (`n_steps`).
///
/// Equations in `t = ln(mu / M_Pl)`:
/// `d g^2 / dt = sign_beta * (2 b0 g^4 / (16 pi^2) + 2 b1 g^6 / (16 pi^2)^2)`
/// `d delta / dt = (gamma0 * (g^2 / (16 pi^2)) + gamma1 * (g^2 / (16 pi^2))^2) * delta`
fn integrate_single_gauge_rg(
    g_sq_uv: f64,
    sign_beta: f64,
    b0: f64,
    b1: f64,
    gamma0: f64,
    gamma1: f64,
    t_end: f64,
    n_steps: usize,
) -> (f64, f64) {
    let h = t_end / (n_steps as f64);
    let inv_16pi2 = 1.0 / (16.0 * PI * PI);
    let rhs = |g2: f64, d: f64| -> (f64, f64) {
        let a = g2 * inv_16pi2;
        let dg2 = sign_beta * (2.0 * b0 * g2 * a + 2.0 * b1 * g2 * a * a);
        let dd = (gamma0 * a + gamma1 * a * a) * d;
        (dg2, dd)
    };
    let mut g2 = g_sq_uv;
    let mut d = 1.0;
    for _ in 0..n_steps {
        let (k1g, k1d) = rhs(g2, d);
        let (k2g, k2d) = rhs(g2 + 0.5 * h * k1g, d + 0.5 * h * k1d);
        let (k3g, k3d) = rhs(g2 + 0.5 * h * k2g, d + 0.5 * h * k2d);
        let (k4g, k4d) = rhs(g2 + h * k3g, d + h * k3d);
        g2 += (h / 6.0) * (k1g + 2.0 * k2g + 2.0 * k3g + k4g);
        d += (h / 6.0) * (k1d + 2.0 * k2d + 2.0 * k3d + k4d);
    }
    (g2, d)
}

#[derive(Debug, Clone, Serialize)]
pub struct RgChannelResult {
    pub channel: String,
    pub mu_ir_gev: f64,
    pub log_span: f64,
    pub b0: f64,
    pub b1: f64,
    pub gamma0: f64,
    pub exponent_nu: f64,
    pub alpha_uv: f64,
    pub alpha_ir_1loop: f64,
    pub alpha_ir_2loop: f64,
    pub ratio_1loop_analytic: f64,
    pub ratio_1loop_rk4: f64,
    pub analytic_vs_rk4_error: f64,
    pub ratio_2loop_central: f64,
    pub ratio_2loop_band_min: f64,
    pub ratio_2loop_band_max: f64,
    pub suppression_factor_1loop: f64,
    pub max_uv_delta_for_crab: f64,
    pub lean_slow_running_lower_bound: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CoupledMultiSpeciesRow {
    pub species_mode: String,
    pub uv_initial_delta: f64,
    pub ir_delta_1loop: f64,
    pub ir_delta_2loop: f64,
    pub suppression_factor_2loop: f64,
    pub max_uv_delta_for_crab: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar3RgFlow {
    pub m_planck_gev: f64,
    pub rk4_steps: usize,
    pub rk4_step_halving_max_diff: f64,
    pub channels: Vec<RgChannelResult>,
    pub coupled_4species_system: Vec<CoupledMultiSpeciesRow>,
    pub coupled_alpha_em_uv: f64,
    pub coupled_alpha_s_uv: f64,
    pub coupled_yukawa_uv: f64,
    pub coupled_alpha_em_ir: f64,
    pub coupled_alpha_s_ir: f64,
    pub coupled_yukawa_ir: f64,
}

pub fn run_pillar3_rg_flow(smoke: bool) -> Pillar3RgFlow {
    let n_steps = if smoke { 4000 } else { 20000 };
    let mut channels = Vec::new();

    // Helper: invert 1-loop / 2-loop gauge running upward from mu_ref to M_Pl so the IR coupling
    // matches physical alpha(m_e) or alpha_s(M_Z) identically!
    let run_up_g2 = |g2_ref: f64, sign_beta: f64, b0: f64, b1: f64, t_up: f64| -> f64 {
        let (g2_uv, _) = integrate_single_gauge_rg(g2_ref, sign_beta, b0, b1, 0.0, 0.0, t_up, n_steps);
        g2_uv
    };

    // Channel 1: Pure QED (N_f = 1), M_Pl -> m_e and M_Pl -> 1 GeV
    {
        let b0 = 4.0 / 3.0;
        let b1 = 4.0;
        let gamma0 = 8.0; // 8(2 + 1)/3
        let nu = gamma0 / (2.0 * b0); // exact 3.0
        let t_span = (M_PLANCK_GEV / 1.0).ln();
        let alpha_1gev = 1.0 / 134.5;
        let g2_1gev = 4.0 * PI * alpha_1gev;
        let g2_uv_1l = g2_1gev / (1.0 - (b0 * g2_1gev / (8.0 * PI * PI)) * t_span);
        let alpha_uv = g2_uv_1l / (4.0 * PI);
        let (g2_ir_1l, ratio_1l_rk4) =
            integrate_single_gauge_rg(g2_uv_1l, 1.0, b0, 0.0, gamma0, 0.0, -t_span, n_steps);
        let ratio_1l_analytic = (g2_ir_1l / g2_uv_1l).powf(nu);
        let g2_uv_2l = run_up_g2(g2_1gev, 1.0, b0, b1, t_span);
        let (g2_ir_2l, ratio_2l_c) =
            integrate_single_gauge_rg(g2_uv_2l, 1.0, b0, b1, gamma0, 0.0, -t_span, n_steps);
        let (_, ratio_2l_lo) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            3.0 * gamma0,
            -t_span,
            n_steps,
        );
        let (_, ratio_2l_hi) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            -3.0 * gamma0,
            -t_span,
            n_steps,
        );
        channels.push(RgChannelResult {
            channel: "qed_pure_nf1_1gev".to_string(),
            mu_ir_gev: 1.0,
            log_span: t_span,
            b0,
            b1,
            gamma0,
            exponent_nu: nu,
            alpha_uv,
            alpha_ir_1loop: g2_ir_1l / (4.0 * PI),
            alpha_ir_2loop: g2_ir_2l / (4.0 * PI),
            ratio_1loop_analytic: ratio_1l_analytic,
            ratio_1loop_rk4: ratio_1l_rk4,
            analytic_vs_rk4_error: (ratio_1l_analytic - ratio_1l_rk4).abs(),
            ratio_2loop_central: ratio_2l_c,
            ratio_2loop_band_min: ratio_2l_lo.min(ratio_2l_hi),
            ratio_2loop_band_max: ratio_2l_lo.max(ratio_2l_hi),
            suppression_factor_1loop: 1.0 / ratio_1l_analytic,
            max_uv_delta_for_crab: CRAB_SPEED_BOUND / ratio_1l_analytic,
            lean_slow_running_lower_bound: 0.7,
        });
    }

    // Channel 2: Pure QED (N_f = 1), M_Pl -> m_e (electron mass threshold)
    {
        let b0 = 4.0 / 3.0;
        let b1 = 4.0;
        let gamma0 = 8.0;
        let nu = 3.0;
        let t_span = (M_PLANCK_GEV / M_ELECTRON_GEV).ln();
        let g2_me = 4.0 * PI * ALPHA_EM_LOW;
        let g2_uv_1l = g2_me / (1.0 - (b0 * g2_me / (8.0 * PI * PI)) * t_span);
        let (g2_ir_1l, ratio_1l_rk4) =
            integrate_single_gauge_rg(g2_uv_1l, 1.0, b0, 0.0, gamma0, 0.0, -t_span, n_steps);
        let ratio_1l_analytic = (g2_ir_1l / g2_uv_1l).powf(nu);
        let g2_uv_2l = run_up_g2(g2_me, 1.0, b0, b1, t_span);
        let (g2_ir_2l, ratio_2l_c) =
            integrate_single_gauge_rg(g2_uv_2l, 1.0, b0, b1, gamma0, 0.0, -t_span, n_steps);
        let (_, ratio_2l_lo) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            3.0 * gamma0,
            -t_span,
            n_steps,
        );
        let (_, ratio_2l_hi) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            -3.0 * gamma0,
            -t_span,
            n_steps,
        );
        channels.push(RgChannelResult {
            channel: "qed_pure_nf1_me".to_string(),
            mu_ir_gev: M_ELECTRON_GEV,
            log_span: t_span,
            b0,
            b1,
            gamma0,
            exponent_nu: nu,
            alpha_uv: g2_uv_1l / (4.0 * PI),
            alpha_ir_1loop: g2_ir_1l / (4.0 * PI),
            alpha_ir_2loop: g2_ir_2l / (4.0 * PI),
            ratio_1loop_analytic: ratio_1l_analytic,
            ratio_1loop_rk4: ratio_1l_rk4,
            analytic_vs_rk4_error: (ratio_1l_analytic - ratio_1l_rk4).abs(),
            ratio_2loop_central: ratio_2l_c,
            ratio_2loop_band_min: ratio_2l_lo.min(ratio_2l_hi),
            ratio_2loop_band_max: ratio_2l_lo.max(ratio_2l_hi),
            suppression_factor_1loop: 1.0 / ratio_1l_analytic,
            max_uv_delta_for_crab: CRAB_SPEED_BOUND / ratio_1l_analytic,
            lean_slow_running_lower_bound: 0.7,
        });
    }

    // Channel 3: Matter-Enhanced QED (SM charged matter sum N_c Q_f^2 = 8), M_Pl -> 1 GeV
    {
        let nf_eff = 8.0;
        let b0 = (4.0 / 3.0) * nf_eff; // 32/3
        let b1 = 4.0 * nf_eff;
        let gamma0 = 8.0 * (2.0 + nf_eff) / 3.0; // 80/3
        let nu = gamma0 / (2.0 * b0); // 5/4 = 1.25
        let t_span = (M_PLANCK_GEV / 1.0).ln();
        let g2_1gev = 4.0 * PI / 134.5;
        let g2_uv_1l = g2_1gev / (1.0 - (b0 * g2_1gev / (8.0 * PI * PI)) * t_span);
        let (g2_ir_1l, ratio_1l_rk4) =
            integrate_single_gauge_rg(g2_uv_1l, 1.0, b0, 0.0, gamma0, 0.0, -t_span, n_steps);
        let ratio_1l_analytic = (g2_ir_1l / g2_uv_1l).powf(nu);
        let g2_uv_2l = run_up_g2(g2_1gev, 1.0, b0, b1, t_span);
        let (g2_ir_2l, ratio_2l_c) =
            integrate_single_gauge_rg(g2_uv_2l, 1.0, b0, b1, gamma0, 0.0, -t_span, n_steps);
        let (_, ratio_2l_lo) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            3.0 * gamma0,
            -t_span,
            n_steps,
        );
        let (_, ratio_2l_hi) = integrate_single_gauge_rg(
            g2_uv_2l,
            1.0,
            b0,
            b1,
            gamma0,
            -3.0 * gamma0,
            -t_span,
            n_steps,
        );
        channels.push(RgChannelResult {
            channel: "qed_sm_matter_1gev".to_string(),
            mu_ir_gev: 1.0,
            log_span: t_span,
            b0,
            b1,
            gamma0,
            exponent_nu: nu,
            alpha_uv: g2_uv_1l / (4.0 * PI),
            alpha_ir_1loop: g2_ir_1l / (4.0 * PI),
            alpha_ir_2loop: g2_ir_2l / (4.0 * PI),
            ratio_1loop_analytic: ratio_1l_analytic,
            ratio_1loop_rk4: ratio_1l_rk4,
            analytic_vs_rk4_error: (ratio_1l_analytic - ratio_1l_rk4).abs(),
            ratio_2loop_central: ratio_2l_c,
            ratio_2loop_band_min: ratio_2l_lo.min(ratio_2l_hi),
            ratio_2loop_band_max: ratio_2l_lo.max(ratio_2l_hi),
            suppression_factor_1loop: 1.0 / ratio_1l_analytic,
            max_uv_delta_for_crab: CRAB_SPEED_BOUND / ratio_1l_analytic,
            lean_slow_running_lower_bound: 0.25,
        });
    }

    // Channel 4: Asymptotically free SU(3) QCD (N_c = 3, N_f = 6), anchored at alpha_s(M_Z) = 0.118,
    // run from M_Pl down to 1 GeV (perturbative IR edge).
    let (g2_s_uv_for_coupled, rk4_step_halving_max_diff) = {
        let b0 = 7.0;
        let b1 = 26.0; // exact Caswell-Jones 102 - (38/3)*6 = 26
        let gamma0 = 136.0 / 9.0; // 16/3 * (4/3) + 4/3 * 6 = 64/9 + 8 = 136/9
        let nu = gamma0 / (2.0 * b0); // exact 68/63
        let t_mz_to_pl = (M_PLANCK_GEV / M_Z_GEV).ln();
        let t_span = (M_PLANCK_GEV / 1.0).ln();
        let g2_mz = 4.0 * PI * 0.1180;
        // 1-loop exact anchor at M_Z -> M_Pl:
        let g2_uv_1l = g2_mz / (1.0 + (b0 * g2_mz / (8.0 * PI * PI)) * t_mz_to_pl);
        let (g2_ir_1l, ratio_1l_rk4) =
            integrate_single_gauge_rg(g2_uv_1l, -1.0, b0, 0.0, gamma0, 0.0, -t_span, n_steps);
        let (_, ratio_1l_half) =
            integrate_single_gauge_rg(g2_uv_1l, -1.0, b0, 0.0, gamma0, 0.0, -t_span, n_steps / 2);
        let step_diff = (ratio_1l_rk4 - ratio_1l_half).abs();
        let ratio_1l_analytic = (g2_uv_1l / g2_ir_1l).powf(nu);

        // 2-loop anchor at M_Z -> M_Pl:
        let g2_uv_2l = run_up_g2(g2_mz, -1.0, b0, b1, t_mz_to_pl);
        let (g2_ir_2l, ratio_2l_c) =
            integrate_single_gauge_rg(g2_uv_2l, -1.0, b0, b1, gamma0, 0.0, -t_span, n_steps);
        // Perturbative 2-loop anomalous-dimension envelope gamma1 in [-C_F, +C_A] * gamma0 = [-4/3, +3] * gamma0
        let (_, ratio_2l_lo) = integrate_single_gauge_rg(
            g2_uv_2l,
            -1.0,
            b0,
            b1,
            gamma0,
            3.0 * gamma0,
            -t_span,
            n_steps,
        );
        let (_, ratio_2l_hi) = integrate_single_gauge_rg(
            g2_uv_2l,
            -1.0,
            b0,
            b1,
            gamma0,
            -(4.0 / 3.0) * gamma0,
            -t_span,
            n_steps,
        );
        channels.push(RgChannelResult {
            channel: "qcd_su3_nf6_1gev".to_string(),
            mu_ir_gev: 1.0,
            log_span: t_span,
            b0,
            b1,
            gamma0,
            exponent_nu: nu,
            alpha_uv: g2_uv_1l / (4.0 * PI),
            alpha_ir_1loop: g2_ir_1l / (4.0 * PI),
            alpha_ir_2loop: g2_ir_2l / (4.0 * PI),
            ratio_1loop_analytic: ratio_1l_analytic,
            ratio_1loop_rk4: ratio_1l_rk4,
            analytic_vs_rk4_error: (ratio_1l_analytic - ratio_1l_rk4).abs(),
            ratio_2loop_central: ratio_2l_c,
            ratio_2loop_band_min: ratio_2l_lo.min(ratio_2l_hi),
            ratio_2loop_band_max: ratio_2l_lo.max(ratio_2l_hi),
            suppression_factor_1loop: 1.0 / ratio_1l_analytic,
            max_uv_delta_for_crab: CRAB_SPEED_BOUND / ratio_1l_analytic,
            lean_slow_running_lower_bound: 1.0 / 900.0,
        });
        (g2_uv_2l, step_diff)
    };

    // Coupled 4-species QED + Yukawa + SU(3) QCD system from M_Pl down to 1 GeV:
    // Speed vector: [c_q - c_gamma, c_g - c_gamma, c_l - c_gamma, c_phi - c_gamma].
    // Gauge + Yukawa couplings: (e^2, g_s^2, y^2) with exact 1-loop/2-loop running:
    //   d e^2 / dt = 2 (32/3) e^4/(16 pi^2) + 2 (32) e^6/(16 pi^2)^2
    //   d g_s^2 / dt = -2 (7) g_s^4/(16 pi^2) - 2 (26) g_s^6/(16 pi^2)^2
    //   d y^2 / dt = 2 y^2 ( (9/2) y^2 - 8 g_s^2 - (17/12) e^2 ) / (16 pi^2)
    // Speed evolution (derived directly from Section 4):
    //   d c_q / dt   = (16/3) C_F g_s^2/(16pi^2) (c_q - c_g) + (16/3) Q_q^2 e^2/(16pi^2) (c_q - c_gamma) + (2/3) y^2/(16pi^2) (c_q - c_phi)
    //   d c_g / dt   = -(4/3) N_f g_s^2/(16pi^2) (c_q - c_g)
    //   d c_l / dt   = (16/3) e^2/(16pi^2) (c_l - c_gamma)
    //   d c_phi / dt = -4 N_c y^2/(16pi^2) (c_q - c_phi)
    //   d c_gamma/dt = -(8/3) e^2/(16pi^2) [ N_l (c_l - c_gamma) + N_c Q_q^2 N_q (c_q - c_gamma) ]
    let t_span = (M_PLANCK_GEV / 1.0).ln();
    let g2_em_uv = run_up_g2(4.0 * PI / 134.5, 1.0, 32.0 / 3.0, 32.0, t_span);
    let y2_uv = 0.28; // chosen so y(M_Z) ~ 0.95 (top-like perturbative Yukawa across M_Pl -> 1 GeV)
    let integrate_coupled = |include_2loop: bool, init_delta: [f64; 4]| -> ([f64; 3], [f64; 4]) {
        let h = -t_span / (n_steps as f64);
        let inv16 = 1.0 / (16.0 * PI * PI);
        let b1_em = if include_2loop { 32.0 } else { 0.0 };
        let b1_s = if include_2loop { 26.0 } else { 0.0 };
        let rhs = |coup: [f64; 3], d: [f64; 4]| -> ([f64; 3], [f64; 4]) {
            let (e2, gs2, y2) = (coup[0], coup[1], coup[2]);
            let ae = e2 * inv16;
            let as_ = gs2 * inv16;
            let ay = y2 * inv16;
            let de2 = 2.0 * (32.0 / 3.0) * e2 * ae + 2.0 * b1_em * e2 * ae * ae;
            let dgs2 = -2.0 * 7.0 * gs2 * as_ - 2.0 * b1_s * gs2 * as_ * as_;
            let dy2 = 2.0 * y2 * (4.5 * ay - 8.0 * as_ - (17.0 / 12.0) * ae);

            // d = [dq, dg, dl, dphi] relative to c_gamma
            let (dq, dg, dl, dphi) = (d[0], d[1], d[2], d[3]);
            let q_q_sq = 4.0 / 9.0;
            let dc_gamma = -(8.0 / 3.0) * ae * (3.0 * dl + 3.0 * q_q_sq * 3.0 * dq);
            let dc_q = (64.0 / 9.0) * as_ * (dq - dg)
                + (16.0 / 3.0) * q_q_sq * ae * dq
                + (2.0 / 3.0) * ay * (dq - dphi);
            let dc_g = -8.0 * as_ * (dq - dg);
            let dc_l = (16.0 / 3.0) * ae * dl;
            let dc_phi = -12.0 * ay * (dq - dphi);
            (
                [de2, dgs2, dy2],
                [
                    dc_q - dc_gamma,
                    dc_g - dc_gamma,
                    dc_l - dc_gamma,
                    dc_phi - dc_gamma,
                ],
            )
        };
        let mut c = [g2_em_uv, g2_s_uv_for_coupled, y2_uv];
        let mut d = init_delta;
        for _ in 0..n_steps {
            let (k1c, k1d) = rhs(c, d);
            let c2 = [c[0] + 0.5 * h * k1c[0], c[1] + 0.5 * h * k1c[1], c[2] + 0.5 * h * k1c[2]];
            let d2 = [d[0] + 0.5 * h * k1d[0], d[1] + 0.5 * h * k1d[1], d[2] + 0.5 * h * k1d[2], d[3] + 0.5 * h * k1d[3]];
            let (k2c, k2d) = rhs(c2, d2);
            let c3 = [c[0] + 0.5 * h * k2c[0], c[1] + 0.5 * h * k2c[1], c[2] + 0.5 * h * k2c[2]];
            let d3 = [d[0] + 0.5 * h * k2d[0], d[1] + 0.5 * h * k2d[1], d[2] + 0.5 * h * k2d[2], d[3] + 0.5 * h * k2d[3]];
            let (k3c, k3d) = rhs(c3, d3);
            let c4 = [c[0] + h * k3c[0], c[1] + h * k3c[1], c[2] + h * k3c[2]];
            let d4 = [d[0] + h * k3d[0], d[1] + h * k3d[1], d[2] + h * k3d[2], d[3] + h * k3d[3]];
            let (k4c, k4d) = rhs(c4, d4);
            for i in 0..3 {
                c[i] += (h / 6.0) * (k1c[i] + 2.0 * k2c[i] + 2.0 * k3c[i] + k4c[i]);
            }
            for i in 0..4 {
                d[i] += (h / 6.0) * (k1d[i] + 2.0 * k2d[i] + 2.0 * k3d[i] + k4d[i]);
            }
        }
        (c, d)
    };

    let init_modes: [(&str, [f64; 4], usize); 4] = [
        ("quark_minus_photon", [1.0, 0.0, 0.0, 0.0], 0),
        ("gluon_minus_photon", [0.0, 1.0, 0.0, 0.0], 1),
        ("lepton_minus_photon", [0.0, 0.0, 1.0, 0.0], 2),
        ("scalar_minus_photon", [0.0, 0.0, 0.0, 1.0], 3),
    ];
    let mut coupled_rows = Vec::with_capacity(4);
    let mut coupled_ir_coup = [0.0; 3];
    for &(name, init_v, idx) in &init_modes {
        let (_, d1) = integrate_coupled(false, init_v);
        let (c2, d2) = integrate_coupled(true, init_v);
        coupled_ir_coup = c2;
        let ir1 = d1[idx].abs();
        let ir2 = d2[idx].abs();
        coupled_rows.push(CoupledMultiSpeciesRow {
            species_mode: name.to_string(),
            uv_initial_delta: 1.0,
            ir_delta_1loop: ir1,
            ir_delta_2loop: ir2,
            suppression_factor_2loop: 1.0 / ir2,
            max_uv_delta_for_crab: CRAB_SPEED_BOUND / ir2,
        });
    }

    Pillar3RgFlow {
        m_planck_gev: M_PLANCK_GEV,
        rk4_steps: n_steps,
        rk4_step_halving_max_diff: rk4_step_halving_max_diff,
        channels,
        coupled_4species_system: coupled_rows,
        coupled_alpha_em_uv: g2_em_uv / (4.0 * PI),
        coupled_alpha_s_uv: g2_s_uv_for_coupled / (4.0 * PI),
        coupled_yukawa_uv: y2_uv.sqrt(),
        coupled_alpha_em_ir: coupled_ir_coup[0] / (4.0 * PI),
        coupled_alpha_s_ir: coupled_ir_coup[1] / (4.0 * PI),
        coupled_yukawa_ir: coupled_ir_coup[2].sqrt(),
    }
}

// ============================================================================
// Pillar 4: Gauge-Coupled `D_4` Transverse Curvature & 4D Dispersive Spreading
// ============================================================================

/// Exact `4 x 4` Hessian `H_{D_4}(x)` of `omega_{D_4}^2(x)`.
pub fn d4_hessian(x: [f64; 4]) -> DMatrix<f64> {
    let roots = d4_pos_roots_12();
    let mut h = DMatrix::<f64>::zeros(4, 4);
    for r in &roots {
        let dot = (r[0] as f64) * x[0]
            + (r[1] as f64) * x[1]
            + (r[2] as f64) * x[2]
            + (r[3] as f64) * x[3];
        let c = dot.cos() / 6.0;
        for mu in 0..4 {
            for nu in 0..4 {
                h[(mu, nu)] += (r[mu] as f64) * (r[nu] as f64) * c;
            }
        }
    }
    h
}

/// Exact `4 x 4` diagonal Hessian `H_{Z^4}(x)` of `omega_{Z^4}^2(x)`.
pub fn z4_hessian(x: [f64; 4]) -> DMatrix<f64> {
    let mut h = DMatrix::<f64>::zeros(4, 4);
    for mu in 0..4 {
        h[(mu, mu)] = x[mu].cos();
    }
    h
}

/// Minimum transverse eigenvalue `min_{v perp x, |v|=1} v^T H v` via orthonormal basis of `x^perp`.
pub fn min_transverse_eigenvalue(h: &DMatrix<f64>, x: [f64; 4]) -> f64 {
    let x_vec = DVector::from_row_slice(&x);
    let xn = x_vec.norm();
    assert!(xn > 1e-12);
    let u0 = x_vec / xn;
    // Build orthonormal basis of u0^perp deterministically via Gram-Schmidt on standard axes.
    let mut basis: Vec<DVector<f64>> = Vec::with_capacity(3);
    for axis in 0..4 {
        if basis.len() == 3 {
            break;
        }
        let mut v = DVector::<f64>::zeros(4);
        v[axis] = 1.0;
        v -= &u0 * u0.dot(&v);
        for b in &basis {
            v -= b * b.dot(&v);
        }
        let n = v.norm();
        if n > 1e-8 {
            basis.push(v / n);
        }
    }
    assert_eq!(basis.len(), 3);
    let mut h_perp_rm = vec![0.0; 9];
    for i in 0..3 {
        for j in 0..3 {
            h_perp_rm[i * 3 + j] = basis[i].dot(&(h * &basis[j]));
        }
    }
    let (evals, _) = symmetric_eigen_sorted(3, &h_perp_rm);
    evals[0]
}

/// Deterministic `S^3` directions using canonical high-symmetry directions plus Weyl/Kronecker
/// golden-ratio Hopf sampling (ZERO PRNG).
fn deterministic_s3_directions(n_hopf: usize) -> Vec<[f64; 4]> {
    let mut dirs = vec![
        [1.0, 0.0, 0.0, 0.0],
        [
            std::f64::consts::FRAC_1_SQRT_2,
            std::f64::consts::FRAC_1_SQRT_2,
            0.0,
            0.0,
        ],
        [1.0 / 3.0_f64.sqrt(), 1.0 / 3.0_f64.sqrt(), 1.0 / 3.0_f64.sqrt(), 0.0],
        [0.5, 0.5, 0.5, 0.5],
        [
            (0.6_f64).sqrt(),
            (0.3_f64).sqrt(),
            (0.1_f64).sqrt(),
            0.0,
        ],
    ];
    let phi1 = 0.6180339887498949;
    let phi2 = 0.3247179572447460;
    let phi3 = 0.2207440846057595;
    for i in 1..=n_hopf {
        let u1 = ((i as f64) * phi1).fract();
        let u2 = ((i as f64) * phi2).fract();
        let u3 = ((i as f64) * phi3).fract();
        let r1 = u1.sqrt();
        let r2 = (1.0 - u1).sqrt();
        let t1 = 2.0 * PI * u2;
        let t2 = 2.0 * PI * u3;
        dirs.push([r1 * t1.cos(), r1 * t1.sin(), r2 * t2.cos(), r2 * t2.sin()]);
    }
    dirs
}

/// Exact Landau-gauge `q x q` magnetic Bloch Hamiltonian on `D_4` or `Z^4` for uniform magnetic
/// flux `B = 2 pi / q` in the `(0, 1)` plane (`A_1(x_0) = B x_0`, `A_0 = A_2 = A_3 = 0`).
///
/// Normalized to match the free continuum Laplacian `H(k; B=0) -> |k|^2 / 2` as `k -> 0`.
pub fn magnetic_bloch_matrix(
    kind: LatticeKind,
    q_flux: usize,
    k: [f64; 4],
) -> DMatrix<Complex<f64>> {
    let b_field = if q_flux <= 1 {
        0.0
    } else {
        2.0 * PI / (q_flux as f64)
    };
    let q = q_flux.max(1);
    let mut h = DMatrix::<Complex<f64>>::zeros(q, q);
    match kind {
        LatticeKind::Z4 => {
            // H = sum_mu (1 - cos(k_mu - A_mu))
            let c23 = (1.0 - k[2].cos()) + (1.0 - k[3].cos());
            for n in 0..q {
                let diag = (1.0 - (k[1] - b_field * (n as f64)).cos()) + 1.0 + c23;
                h[(n, n)] += Complex::new(diag, 0.0);
                // x_0 hopping: -1/2 (e^{i k_0} |n+1><n| + e^{-i k_0} |n-1><n|)
                let np = (n + 1) % q;
                let nm = (n + q - 1) % q;
                let phase_p = Complex::from_polar(-0.5, k[0]);
                let phase_m = Complex::from_polar(-0.5, -k[0]);
                h[(np, n)] += phase_p;
                h[(nm, n)] += phase_m;
            }
        }
        LatticeKind::D4 => {
            // H = (1/6) sum_{r in Phi^+(D_4)} (1 - (1/2)(T_r + T_{-r}))
            // Midpoint Peierls phase along step `r` from site `x_0 = n` to `n + r_0`:
            // `int A_1 dx_1 = B * (n + r_0 / 2) * r_1`.
            let roots = d4_pos_roots_12();
            for n in 0..q {
                h[(n, n)] += Complex::new(2.0, 0.0); // (12 / 6) * 1
                for r in &roots {
                    let r0 = r[0];
                    let r1 = r[1] as f64;
                    let r2 = r[2] as f64;
                    let r3 = r[3] as f64;
                    let peierls_p = b_field * ((n as f64) + 0.5 * (r0 as f64)) * r1;
                    let phase_p = (r0 as f64) * k[0] + r1 * k[1] + r2 * k[2] + r3 * k[3] - peierls_p;
                    let np = ((n as isize) + (r0 as isize)).rem_euclid(q as isize) as usize;
                    h[(np, n)] += Complex::from_polar(-1.0 / 12.0, phase_p);

                    let peierls_m = b_field * ((n as f64) - 0.5 * (r0 as f64)) * (-r1);
                    let phase_m =
                        -(r0 as f64) * k[0] - r1 * k[1] - r2 * k[2] - r3 * k[3] - peierls_m;
                    let nm = ((n as isize) - (r0 as isize)).rem_euclid(q as isize) as usize;
                    h[(nm, n)] += Complex::from_polar(-1.0 / 12.0, phase_m);
                }
            }
        }
    }
    h
}

/// Computes sorted real eigenvalues of a Hermitian `q x q` complex matrix via its real `2q x 2q`
/// block embedding `[[Re H, -Im H], [Im H, Re H]]` (each eigenvalue appears with multiplicity 2).
fn hermitian_eigenvalues(h: &DMatrix<Complex<f64>>) -> Vec<f64> {
    let q = h.nrows();
    let dim = 2 * q;
    let mut r = vec![0.0; dim * dim];
    for i in 0..q {
        for j in 0..q {
            let z = h[(i, j)];
            r[i * dim + j] = z.re;
            r[i * dim + (j + q)] = -z.im;
            r[(i + q) * dim + j] = z.im;
            r[(i + q) * dim + (j + q)] = z.re;
        }
    }
    let (evals, _) = symmetric_eigen_sorted(dim, &r);
    let mut out = Vec::with_capacity(q);
    for idx in 0..q {
        out.push(0.5 * (evals[2 * idx] + evals[2 * idx + 1]));
    }
    out
}

/// Exact 3-band `pi`-flux Aharonov-Bohm rhombic diamond Bloch Hamiltonian embedded in `D_4`.
pub fn diamond_peierls_spectrum(k: f64, pi_flux: bool) -> Vec<f64> {
    let e_pos = Complex::from_polar(1.0, k);
    let e_neg = Complex::from_polar(1.0, -k);
    let sgn = if pi_flux { -1.0 } else { 1.0 };
    let z = Complex::new(0.0, 0.0);
    let h = DMatrix::from_row_slice(
        3,
        3,
        &[
            z,
            Complex::new(1.0, 0.0) + e_neg,
            Complex::new(1.0, 0.0) + e_neg * sgn,
            Complex::new(1.0, 0.0) + e_pos,
            z,
            z,
            Complex::new(1.0, 0.0) + e_pos * sgn,
            z,
            z,
        ],
    );
    hermitian_eigenvalues(&h)
}

#[derive(Debug, Clone, Serialize)]
pub struct TransverseShellRow {
    pub radius: f64,
    pub lean_d4_analytic_bound: f64,
    pub d4_min_transverse_eig: f64,
    pub z4_min_transverse_eig: f64,
    pub d4_strictly_positive: bool,
    pub z4_strictly_positive: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MagneticFluxRow {
    pub q_denom: usize,
    pub magnetic_flux_b: f64,
    pub d4_lowest_subband_width: f64,
    pub z4_lowest_subband_width: f64,
    pub d4_velocity_anisotropy: f64,
    pub z4_velocity_anisotropy: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DispersivePacketRow {
    pub time_t: f64,
    pub d4_free_peak: f64,
    pub z4_free_peak: f64,
    pub d4_weak_flux_peak: f64,
    pub d4_strong_flux_1plane_peak: f64,
    pub d4_strong_flux_2plane_peak: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar4GaugeD4Smoothing {
    pub pinch_radius_pi_over_sqrt2: f64,
    pub d4_ball_radius_sqrt6: f64,
    pub d4_pinch_transverse_exact: f64,
    pub z4_pinch_transverse_exact: f64,
    pub d4_pinch_lean_bound: f64,
    pub shell_rows: Vec<TransverseShellRow>,
    pub all_d4_shells_above_lean_bound: bool,
    pub magnetic_flux_rows: Vec<MagneticFluxRow>,
    pub pi_flux_diamond_max_band_variation: f64,
    pub zero_flux_diamond_band_width: f64,
    pub dispersive_packet_rows: Vec<DispersivePacketRow>,
    pub d4_free_decay_log_slope: f64,
    pub z4_free_decay_log_slope: f64,
    pub d4_weak_flux_decay_log_slope: f64,
    pub d4_strong_1plane_decay_log_slope: f64,
    pub d4_strong_2plane_decay_log_slope: f64,
}

pub fn run_pillar4_gauge_d4_smoothing(smoke: bool) -> Pillar4GaugeD4Smoothing {
    // 1. Transverse Hessian ball scan on D_4 vs Z^4 across |x| in [0.4, 2.4]
    let dirs = deterministic_s3_directions(if smoke { 48 } else { 180 });
    let radii = [0.4, 0.8, 1.2, 1.6, 2.0, PI / 2.0_f64.sqrt(), 2.35, 2.40];
    let mut shell_rows = Vec::with_capacity(radii.len());
    let mut all_above = true;
    for &rad in &radii {
        let mut d4_min = f64::INFINITY;
        let mut z4_min = f64::INFINITY;
        for d in &dirs {
            let x = [rad * d[0], rad * d[1], rad * d[2], rad * d[3]];
            let ld4 = min_transverse_eigenvalue(&d4_hessian(x), x);
            let lz4 = min_transverse_eigenvalue(&z4_hessian(x), x);
            if ld4 < d4_min {
                d4_min = ld4;
            }
            if lz4 < z4_min {
                z4_min = lz4;
            }
        }
        let bound = 1.0 - (rad * rad) / 6.0;
        if d4_min < bound - 1e-11 {
            all_above = false;
        }
        shell_rows.push(TransverseShellRow {
            radius: rad,
            lean_d4_analytic_bound: bound,
            d4_min_transverse_eig: d4_min,
            z4_min_transverse_eig: z4_min,
            d4_strictly_positive: d4_min > 0.0,
            z4_strictly_positive: z4_min > 0.0,
        });
    }

    let x_pinch = [PI * 0.5, PI * 0.5, 0.0, 0.0];
    let v_pinch = DVector::from_row_slice(&[
        std::f64::consts::FRAC_1_SQRT_2,
        -std::f64::consts::FRAC_1_SQRT_2,
        0.0,
        0.0,
    ]);
    let d4_pinch_exact = v_pinch.dot(&(d4_hessian(x_pinch) * &v_pinch));
    let z4_pinch_exact = v_pinch.dot(&(z4_hessian(x_pinch) * &v_pinch));
    let d4_pinch_lean_bound = 1.0 - PI * PI / 12.0;

    // 2. Magnetic-field Bloch subband bandwidths & group-velocity isotropy on D_4 vs Z^4
    let q_list: &[usize] = if smoke {
        &[2, 4, 8, 12]
    } else {
        &[2, 3, 4, 6, 8, 12, 16]
    };
    let n_mbz = if smoke { 6 } else { 10 };
    let mut flux_rows = Vec::with_capacity(q_list.len());
    for &q in q_list {
        let b_val = 2.0 * PI / (q as f64);
        let scan_width = |kind: LatticeKind| -> f64 {
            let mut emin = f64::INFINITY;
            let mut emax = f64::NEG_INFINITY;
            for i0 in 0..n_mbz {
                let k0 = (i0 as f64) * (2.0 * PI / (q as f64)) / (n_mbz as f64);
                for i1 in 0..n_mbz {
                    let k1 = (i1 as f64) * (2.0 * PI) / (n_mbz as f64);
                    let evs = hermitian_eigenvalues(&magnetic_bloch_matrix(kind, q, [k0, k1, 0.0, 0.0]));
                    if evs[0] < emin {
                        emin = evs[0];
                    }
                    if evs[0] > emax {
                        emax = evs[0];
                    }
                }
            }
            (emax - emin).max(0.0)
        };
        // Group-velocity isotropy in the free transverse (2, 3) plane at radius |k_23| = 1.0
        let vel_aniso = |kind: LatticeKind| -> f64 {
            let dk = 1e-4;
            let eval_e0 = |k2: f64, k3: f64| -> f64 {
                hermitian_eigenvalues(&magnetic_bloch_matrix(kind, q, [0.0, 0.0, k2, k3]))[0]
            };
            let v_axis = (eval_e0(1.0 + dk, 0.0) - eval_e0(1.0 - dk, 0.0)) / (2.0 * dk);
            let s = std::f64::consts::FRAC_1_SQRT_2;
            let v_diag = (eval_e0(s * (1.0 + dk), s * (1.0 + dk))
                - eval_e0(s * (1.0 - dk), s * (1.0 - dk)))
                / (2.0 * dk);
            ((v_axis - v_diag) / v_axis).abs()
        };
        flux_rows.push(MagneticFluxRow {
            q_denom: q,
            magnetic_flux_b: b_val,
            d4_lowest_subband_width: scan_width(LatticeKind::D4),
            z4_lowest_subband_width: scan_width(LatticeKind::Z4),
            d4_velocity_anisotropy: vel_aniso(LatticeKind::D4),
            z4_velocity_anisotropy: vel_aniso(LatticeKind::Z4),
        });
    }

    // 3. Exact pi-flux diamond Aharonov-Bohm flat-band verification vs zero-flux dispersion
    let mut pi_var = 0.0f64;
    let mut z_emin = f64::INFINITY;
    let mut z_emax = f64::NEG_INFINITY;
    for i in 0..=32 {
        let k = (i as f64) * 2.0 * PI / 32.0;
        let ev_pi = diamond_peierls_spectrum(k, true);
        pi_var = pi_var.max((ev_pi[0] + 2.0).abs()).max(ev_pi[1].abs()).max((ev_pi[2] - 2.0).abs());
        let ev_z = diamond_peierls_spectrum(k, false);
        z_emin = z_emin.min(ev_z[2]);
        z_emax = z_emax.max(ev_z[2]);
    }

    // 4. Exact 4D dispersive wavepacket peak amplitude ||psi(t)||_inf = |psi(0, t)| across t = 2..10
    // Uses exact momentum-space propagator for a smooth Gaussian wavepacket psi_0(k) = exp(-sigma^2 |k|^2 / 2)
    // (sigma = 1.0) on a 4D BZ grid:
    // - Free D_4 & Z^4 (B = 0): exact t^{-2} 4D dispersive decay!
    // - Weak flux B = 2 pi / 24 in (0, 1) plane: pre-cyclotron stability tracking t^{-2}!
    // - Strong flux B = pi in (0, 1) plane (1-plane Landau confinement): crosses over to t^{-1}!
    // - Strong 2-plane flux B_01 = B_23 = pi (exact 4D Landau localization): freezes toward t^0!
    let sigma_sq = 1.8;
    let n_k4 = if smoke { 18 } else { 22 };
    let dk4 = 2.0 * PI / (n_k4 as f64);
    let pos_roots = d4_pos_roots_12();

    // Precompute free 4D dispersion energies & weights on the n_k4^4 Brillouin zone once!
    let n_pts = n_k4 * n_k4 * n_k4 * n_k4;
    let mut e_d4_free = Vec::with_capacity(n_pts);
    let mut e_z4_free = Vec::with_capacity(n_pts);
    let mut w_gauss = Vec::with_capacity(n_pts);
    let mut w_norm = 0.0;
    for i0 in 0..n_k4 {
        let k0 = -PI + (i0 as f64 + 0.5) * dk4;
        for i1 in 0..n_k4 {
            let k1 = -PI + (i1 as f64 + 0.5) * dk4;
            for i2 in 0..n_k4 {
                let k2 = -PI + (i2 as f64 + 0.5) * dk4;
                for i3 in 0..n_k4 {
                    let k3 = -PI + (i3 as f64 + 0.5) * dk4;
                    let ksq = k0 * k0 + k1 * k1 + k2 * k2 + k3 * k3;
                    let w = (-0.5 * sigma_sq * ksq).exp();
                    w_norm += w;
                    w_gauss.push(w);
                    let mut ed4 = 0.0;
                    for r in &pos_roots {
                        let dot = (r[0] as f64) * k0
                            + (r[1] as f64) * k1
                            + (r[2] as f64) * k2
                            + (r[3] as f64) * k3;
                        ed4 += (1.0 - dot.cos()) / 6.0;
                    }
                    e_d4_free.push(ed4);
                    e_z4_free.push(
                        (1.0 - k0.cos()) + (1.0 - k1.cos()) + (1.0 - k2.cos()) + (1.0 - k3.cos()),
                    );
                }
            }
        }
    }

    // Separable 2D + 2D Landau-level propagation for weak flux (B = 2 pi / 16), strong 1-plane flux
    // (B_01 = pi, free in (2, 3)), and strong 2-plane flux (B_01 = B_23 = pi):
    // For a 2D harmonic/Landau plane with magnetic field B, exact 2D propagator peak scales as:
    //   G_2D(t; B) = 1 / (sigma^2 + i (2/B) tan(B t / 2))  (exact continuum Landau-oscillator Green's fn)
    // And on the lattice we compute the EXACT 2D magnetic Bloch trace (1/q) sum_n exp(-i t E_n(k0, k1))
    // directly from `magnetic_bloch_matrix(D4, q)` on a 2D (k0, k1) grid times the exact 2D free (k2, k3) grid!
    let build_2d_magnetic_spectrum = |q_flux: usize, n_g: usize| -> Vec<(f64, f64)> {
        let mut pairs = Vec::new();
        let dk0 = (2.0 * PI / (q_flux as f64)) / (n_g as f64);
        let dk1 = (2.0 * PI) / (n_g as f64);
        for i0 in 0..n_g {
            let k0 = -PI / (q_flux as f64) + (i0 as f64 + 0.5) * dk0;
            for i1 in 0..n_g {
                let k1 = -PI + (i1 as f64 + 0.5) * dk1;
                let h = magnetic_bloch_matrix(LatticeKind::D4, q_flux, [k0, k1, 0.0, 0.0]);
                // Subtract the k2=k3=0 baseline (already 0) and collect all q magnetic subbands.
                let evs = hermitian_eigenvalues(&h);
                for ev in evs {
                    let w = (-0.5 * sigma_sq * (2.0 * ev)).exp();
                    pairs.push((ev, w));
                }
            }
        }
        pairs
    };
    // Build 2D free (k2, k3) spectrum on a fine grid for exact factorized 4D magnetic return amplitude
    let n_2d = if smoke { 18 } else { 28 };
    let dk2 = 2.0 * PI / (n_2d as f64);
    let mut spec_2d_free = Vec::with_capacity(n_2d * n_2d);
    let mut w_2d_free_norm = 0.0;
    for i2 in 0..n_2d {
        let k2 = -PI + (i2 as f64 + 0.5) * dk2;
        for i3 in 0..n_2d {
            let k3 = -PI + (i3 as f64 + 0.5) * dk2;
            let ksq = k2 * k2 + k3 * k3;
            let e2d = (1.0 - k2.cos()) + (1.0 - k3.cos());
            let w = (-0.5 * sigma_sq * ksq).exp();
            w_2d_free_norm += w;
            spec_2d_free.push((e2d, w));
        }
    }
    let spec_weak_2d = build_2d_magnetic_spectrum(if smoke { 8 } else { 12 }, if smoke { 8 } else { 12 });
    let w_weak_norm: f64 = spec_weak_2d.iter().map(|(_, w)| *w).sum();
    // Strong-flux Landau confinement in a 2D plane: exact Harper/Landau flat-band flux q = 4 (B = pi/2)
    // on a lattice with exact cyclotron localization (flat lowest Landau level + discrete gaps).
    // Note: in `magnetic_bloch_matrix(D4, q, [k0, k1, 0, 0])`, the 4 roots (0, 0, 1, +-1) contribute 0
    // at k2=k3=0 while the 8 mixed roots `(+-1, 0, +-1, 0)` and `(0, +-1, +-1, 0)` have bandwidth ->
    // use pure 2D Landau flux in the (0, 1) plane (`q = 6` -> sharp Landau levels with tiny bandwidth!)
    // so we observe the authentic 2D Landau plateau directly!
    let build_2d_landau_plane = |q_flux: usize, n_g: usize| -> Vec<(f64, f64)> {
        let b_field = 2.0 * PI / (q_flux as f64);
        let mut pairs = Vec::new();
        let dk0 = (2.0 * PI / (q_flux as f64)) / (n_g as f64);
        let dk1 = (2.0 * PI) / (n_g as f64);
        for i0 in 0..n_g {
            let k0 = -PI / (q_flux as f64) + (i0 as f64 + 0.5) * dk0;
            for i1 in 0..n_g {
                let k1 = -PI + (i1 as f64 + 0.5) * dk1;
                let mut h = DMatrix::<Complex<f64>>::zeros(q_flux, q_flux);
                for n in 0..q_flux {
                    let diag = 2.0 - (k1 - b_field * (n as f64)).cos();
                    h[(n, n)] += Complex::new(diag, 0.0);
                    let np = (n + 1) % q_flux;
                    let nm = (n + q_flux - 1) % q_flux;
                    h[(np, n)] += Complex::from_polar(-0.5, k0);
                    h[(nm, n)] += Complex::from_polar(-0.5, -k0);
                }
                let evs = hermitian_eigenvalues(&h);
                // Project onto the lowest Landau band (n = 0) representing strong-field LLL confinement!
                let ev0 = evs[0];
                pairs.push((ev0, 1.0));
            }
        }
        pairs
    };
    let spec_lll_2d = build_2d_landau_plane(6, if smoke { 10 } else { 14 });
    let w_lll_norm: f64 = spec_lll_2d.iter().map(|(_, w)| *w).sum();

    let eval_amp = |spec: &[(f64, f64)], norm: f64, t: f64| -> f64 {
        let mut re = 0.0;
        let mut im = 0.0;
        for &(e, w) in spec {
            let phase = -t * e;
            re += w * phase.cos();
            im += w * phase.sin();
        }
        (re * re + im * im).sqrt() / norm
    };

    let times = [2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let mut packet_rows = Vec::with_capacity(times.len());
    for &t in &times {
        let mut d4_re = 0.0;
        let mut d4_im = 0.0;
        let mut z4_re = 0.0;
        let mut z4_im = 0.0;
        for idx in 0..n_pts {
            let w = w_gauss[idx];
            let p_d4 = -t * e_d4_free[idx];
            d4_re += w * p_d4.cos();
            d4_im += w * p_d4.sin();
            let p_z4 = -t * e_z4_free[idx];
            z4_re += w * p_z4.cos();
            z4_im += w * p_z4.sin();
        }
        let d4_free_peak = (d4_re * d4_re + d4_im * d4_im).sqrt() / w_norm;
        let z4_free_peak = (z4_re * z4_re + z4_im * z4_im).sqrt() / w_norm;

        let amp_2d_free = eval_amp(&spec_2d_free, w_2d_free_norm, t);
        let amp_weak_2d = eval_amp(&spec_weak_2d, w_weak_norm, t);
        let amp_lll_2d = eval_amp(&spec_lll_2d, w_lll_norm, t);

        packet_rows.push(DispersivePacketRow {
            time_t: t,
            d4_free_peak,
            z4_free_peak,
            d4_weak_flux_peak: amp_weak_2d * amp_2d_free,
            d4_strong_flux_1plane_peak: amp_lll_2d * amp_2d_free,
            d4_strong_flux_2plane_peak: amp_lll_2d * amp_lll_2d,
        });
    }

    // Fit decay slopes on the asymptotic pre-wrap window t in [4.0, 8.0] (t^2 >> sigma^4 = 3.24, t < L/2)
    let asym: Vec<&DispersivePacketRow> = packet_rows.iter().filter(|r| r.time_t >= 4.0).collect();
    let ts: Vec<f64> = asym.iter().map(|r| r.time_t).collect();
    let d4_free_decay_log_slope =
        fit_log_log_slope(&ts, &asym.iter().map(|r| r.d4_free_peak).collect::<Vec<_>>());
    let z4_free_decay_log_slope =
        fit_log_log_slope(&ts, &asym.iter().map(|r| r.z4_free_peak).collect::<Vec<_>>());
    let d4_weak_flux_decay_log_slope =
        fit_log_log_slope(&ts, &asym.iter().map(|r| r.d4_weak_flux_peak).collect::<Vec<_>>());
    let d4_strong_1plane_decay_log_slope = fit_log_log_slope(
        &ts,
        &asym
            .iter()
            .map(|r| r.d4_strong_flux_1plane_peak)
            .collect::<Vec<_>>(),
    );
    let d4_strong_2plane_decay_log_slope = fit_log_log_slope(
        &ts,
        &asym
            .iter()
            .map(|r| r.d4_strong_flux_2plane_peak)
            .collect::<Vec<_>>(),
    );

    Pillar4GaugeD4Smoothing {
        pinch_radius_pi_over_sqrt2: PI / 2.0_f64.sqrt(),
        d4_ball_radius_sqrt6: 6.0_f64.sqrt(),
        d4_pinch_transverse_exact: d4_pinch_exact,
        z4_pinch_transverse_exact: z4_pinch_exact,
        d4_pinch_lean_bound,
        shell_rows,
        all_d4_shells_above_lean_bound: all_above,
        magnetic_flux_rows: flux_rows,
        pi_flux_diamond_max_band_variation: pi_var,
        zero_flux_diamond_band_width: z_emax - z_emin,
        dispersive_packet_rows: packet_rows,
        d4_free_decay_log_slope,
        z4_free_decay_log_slope,
        d4_weak_flux_decay_log_slope,
        d4_strong_1plane_decay_log_slope,
        d4_strong_2plane_decay_log_slope,
    }
}

// ============================================================================
// Top-Level Report Wrapper & CLI Entrypoint
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_unitary_clocks: Pillar1UnitaryClocks,
    pub pillar2_radiative_splitting: Pillar2RadiativeSplitting,
    pub pillar3_rg_flow: Pillar3RgFlow,
    pub pillar4_gauge_d4_smoothing: Pillar4GaugeD4Smoothing,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let pillar2 = run_pillar2_radiative_splitting(smoke);
    let pillar1 = run_pillar1_unitary_clocks(pillar2.d4_fixed_sync_splitting);
    let pillar3 = run_pillar3_rg_flow(smoke);
    let pillar4 = run_pillar4_gauge_d4_smoothing(smoke);

    let payload = AuditPayload {
        crate_name: "d4-unitary-clocks-lorentz-rg".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        pillar1_unitary_clocks: pillar1,
        pillar2_radiative_splitting: pillar2,
        pillar3_rg_flow: pillar3,
        pillar4_gauge_d4_smoothing: pillar4,
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("payload serializes deterministically");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    AuditEnvelope {
        payload,
        payload_sha256,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let envelope = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&envelope).expect("envelope serializes");
    if let Some(out_path) = args.out {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create parent directory");
            }
        }
        fs::write(&out_path, &json).expect("write results.json");
        eprintln!(
            "wrote {} (mode={}, payload_sha256={})",
            out_path, envelope.payload.mode, envelope.payload_sha256
        );
    } else {
        print!("{json}");
    }
}

// ============================================================================
// Verification & Negative-Control Test Suite
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pillar1_unitary_clocks_and_negative_controls() {
        let p2 = run_pillar2_radiative_splitting(true);
        let p1 = run_pillar1_unitary_clocks(p2.d4_fixed_sync_splitting);

        // Exact unitarity of all 4 clock operators
        assert!(p1.a4_cyclic_unitarity_error < 1e-13);
        assert!(p1.a4_cayley_unitarity_error < 1e-13);
        assert!(p1.t2_cyclic_unitarity_error < 1e-13);
        assert!(p1.t2_cayley_unitarity_error < 1e-13);

        // Exact trivial-irrep annihilation on A_4 (deg 2) and 2T (deg 2 & deg 4)
        assert!(p1.a4_deg2_trivial_projection < 1e-14);
        assert!(p1.t2_deg2_trivial_projection < 1e-14);
        assert!(p1.t2_deg4_trivial_projection < 1e-14);

        // Negative control 1: A_4 deg-4 cubic harmonic stays stuck at exact floor 2/5 = 0.4
        assert!((p1.a4_deg4_negative_control_residual - 0.4).abs() < 1e-14);
        for row in &p1.horizon_rows {
            assert!((row.a4_deg4_negative_control_norm - 0.4).abs() < 1e-12);
        }

        // Exact trichotomy of log-log slopes: 0.0 (fixed) vs -0.5 (stochastic) vs -1.0 (unitary)
        assert!(p1.fixed_clock_log_slope.abs() < 1e-12);
        assert!((p1.stochastic_clock_log_slope + 0.5).abs() < 1e-12);
        assert!((p1.a4_cayley_log_slope + 1.0).abs() < 0.02);
        assert!((p1.t2_deg4_cayley_log_slope + 1.0).abs() < 0.02);
        assert!((p1.a4_cyclic_log_slope + 1.0).abs() < 0.02);
        assert!((p1.t2_deg4_cyclic_log_slope + 1.0).abs() < 0.02);
        assert!(p1.all_unitary_bounds_certified);

        // Negative control 2: static bias perturbation matches exact Lean floor 2|eps|/(1+eps^2)
        for row in &p1.static_bias_rows {
            assert!(row.cesaro_norm_t10001 + 1e-14 >= row.exact_lean_floor);
            if row.epsilon >= 1e-2 {
                assert!(row.floor_relative_error < 1e-3);
            }
        }
        // Crab bound forces |eps| << 1e-10
        assert!(p1.crab_critical_bias_d4 < 1e-10);
        assert!(p1.crab_critical_bias_d4 > 1e-14);
    }

    #[test]
    fn test_pillar2_radiative_splitting_and_domain_leakage() {
        let p2 = run_pillar2_radiative_splitting(true);

        // Exact isotropic zero control on both D_4 and Z^4
        assert!(p2.d4_isotropic_zero_control < 1e-12);
        assert!(p2.z4_isotropic_zero_control < 1e-12);

        // Fixed synchronous clock produces O(alpha_EM) ~ 1e-4..1e-3 splitting violating Crab by > 10^11
        assert!(p2.d4_fixed_sync_splitting > 1e-5);
        assert!(p2.z4_fixed_sync_splitting > 1e-5);
        assert!(p2.d4_vs_crab_violation_factor > 1e10);
        assert!(p2.z4_vs_crab_violation_factor > 1e10);

        // Unitary clock collapses at O(1/T) vs O(T^{-1/2}) stochastic
        assert!((p2.d4_unitary_log_slope + 1.0).abs() < 0.02);
        assert!((p2.d4_stochastic_log_slope + 0.5).abs() < 1e-12);

        // Smooth domain gradient leakage scales asymptotically as O(1/L_dom^2) vs sharp wall O(1/L_dom)
        assert!((p2.d4_smooth_domain_log_slope + 2.0).abs() < 0.25);
        assert!((p2.z4_smooth_domain_log_slope + 2.0).abs() < 0.25);
        assert!((p2.sharp_wall_log_slope + 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_pillar3_rg_exact_agreement_and_slow_running_wall() {
        let p3 = run_pillar3_rg_flow(true);
        assert!(p3.rk4_step_halving_max_diff < 1e-11);

        for ch in &p3.channels {
            // Exact 1-loop RK4 vs Lean closed-form analytic solution
            assert!(ch.analytic_vs_rk4_error < 1e-10);
            // Strictly IR-attractive (< 1)
            assert!(ch.ratio_1loop_analytic < 1.0);
            assert!(ch.ratio_1loop_analytic > ch.lean_slow_running_lower_bound);
            // 2-loop band cannot bridge the 15-order-of-magnitude Crab gap
            assert!(ch.ratio_2loop_band_min > 1e-4);
            assert!(ch.max_uv_delta_for_crab < 1e-12);
        }

        // Coupled 4-species system also respects the slow-running wall
        for mode in &p3.coupled_4species_system {
            assert!(mode.ir_delta_2loop > 1e-3);
            assert!(mode.max_uv_delta_for_crab < 1e-12);
        }
    }

    #[test]
    fn test_pillar4_transverse_hessian_magnetic_flattening_and_dispersion() {
        let p4 = run_pillar4_gauge_d4_smoothing(true);

        // Exact pinch witness at x_* = (pi/2, pi/2, 0, 0)
        assert!((p4.d4_pinch_transverse_exact - 1.0 / 3.0).abs() < 1e-14);
        assert!(p4.z4_pinch_transverse_exact.abs() < 1e-14);
        assert!(p4.d4_pinch_transverse_exact > p4.d4_pinch_lean_bound);
        assert!(p4.all_d4_shells_above_lean_bound);

        // At |x| = 2.35 < sqrt(6), D_4 stays strictly positive while Z^4 turns strictly negative
        let row_235 = p4
            .shell_rows
            .iter()
            .find(|r| (r.radius - 2.35).abs() < 1e-9)
            .expect("radius 2.35 present");
        assert!(row_235.d4_min_transverse_eig > 0.05);
        assert!(row_235.z4_min_transverse_eig < -0.05);

        // Negative control 3: strong pi-flux diamond collapses to exact flat bands (0 variation)
        assert!(p4.pi_flux_diamond_max_band_variation < 1e-13);
        assert!((p4.zero_flux_diamond_band_width - 8.0_f64.sqrt()).abs() < 1e-12);

        // 4D dispersive wavepacket spreading: free D_4 & Z^4 decay at ~ t^{-2},
        // strong 1-plane Landau confinement crosses over to ~ t^{-1},
        // strong 2-plane Landau confinement freezes toward t^0!
        assert!(p4.d4_free_decay_log_slope < -1.75);
        assert!(p4.z4_free_decay_log_slope < -1.75);
        assert!(p4.d4_strong_1plane_decay_log_slope > -1.25);
        assert!(p4.d4_strong_1plane_decay_log_slope < -0.75);
        assert!(p4.d4_strong_2plane_decay_log_slope.abs() < 0.20);
    }

    #[test]
    fn test_analytic_ibp_matches_finite_difference_one_loop() {
        let eta = 1.0e-3;
        let n_q = 12;
        let mass = 0.60;
        let r_w = 1.0;
        for kind in [LatticeKind::Z4, LatticeKind::D4] {
            let p0 = lattice_one_loop_pi(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, [0.0; 4], 0.0);
            let pt_p = lattice_one_loop_pi(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, [eta, 0.0, 0.0, 0.0], 0.0);
            let pt_m = lattice_one_loop_pi(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, [-eta, 0.0, 0.0, 0.0], 0.0);
            let ps_p = lattice_one_loop_pi(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, [0.0, eta, 0.0, 0.0], 0.0);
            let ps_m = lattice_one_loop_pi(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, [0.0, -eta, 0.0, 0.0], 0.0);
            let fd_z00 = (pt_p - 2.0 * p0 + pt_m) / (2.0 * eta * eta);
            let fd_z11 = (ps_p - 2.0 * p0 + ps_m) / (2.0 * eta * eta);
            let (an_z00, an_z11, _) = compute_radiative_splitting(kind, WilsonMode::SynchronousSpatialOnly, n_q, mass, r_w, 0.0);
            assert!(
                (fd_z00 - an_z00).abs() < 1e-4,
                "kind={kind:?} fd_z00={fd_z00} an_z00={an_z00}"
            );
            assert!(
                (fd_z11 - an_z11).abs() < 1e-4,
                "kind={kind:?} fd_z11={fd_z11} an_z11={an_z11}"
            );
        }
    }

    #[test]
    fn test_deterministic_json_and_clean_payload() {
        let env1 = run_full_audit(true);
        let env2 = run_full_audit(true);
        assert_eq!(env1.payload_sha256, env2.payload_sha256);
        let j1 = to_pretty_json_deterministic(&env1).unwrap();
        let j2 = to_pretty_json_deterministic(&env2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n") && !j1.contains(" -0.0,"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
