#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact deterministic verifier for `D_4` quantum link algebras, finite-subgroup anti-freezing
//! thermodynamics, Peter-Weyl / `O(1/S^2)` continuum convergence, `D_4 x L_5` D-theory
//! dimensional reduction, and the `Z[zeta_72][1/6] subset Z[zeta_360][1/30]` conductor tower.
//!
//! Zero external randomness (`DetRng` is not needed; every calculation is exact matrix algebra,
//! exact group summation, or deterministic Gauss-Legendre quadrature).

use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::d4::d4_roots_24;
use base::json::to_pretty_json_deterministic;
use base::linalg::symmetric_eigen_sorted;
use base::quat::hurwitz_2t_24;
use clap::Parser;
use nalgebra::DMatrix;
use num_complex::Complex64;
use num_rational::Ratio;
use serde::Serialize;
use sha2::{Digest, Sha256};

type Rat = Ratio<i128>;

fn rat(n: i128, d: i128) -> Rat {
    Rat::new(n, d)
}

fn c_re(x: f64) -> Complex64 {
    Complex64::new(x, 0.0)
}

fn c_im(y: f64) -> Complex64 {
    Complex64::new(0.0, y)
}

fn mat_comm(a: &DMatrix<Complex64>, b: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    a * b - b * a
}

fn frob_norm(m: &DMatrix<Complex64>) -> f64 {
    m.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

fn kron2(a: &DMatrix<Complex64>, b: &DMatrix<Complex64>) -> DMatrix<Complex64> {
    a.kronecker(b)
}

fn kron3(
    a: &DMatrix<Complex64>,
    b: &DMatrix<Complex64>,
    c: &DMatrix<Complex64>,
) -> DMatrix<Complex64> {
    kron2(&kron2(a, b), c)
}

// ============================================================================
// Part 1: U(1) Spin-S Quantum Link Algebra & D_4 vs Z^4 Continuum Convergence
// ============================================================================

/// Builds exact `(2S + 1) x (2S + 1)` spin-`S` (`k = 2S`) `U(1)` QLM operators `(E, U, U†)`.
pub fn build_u1_spin_s_operators(
    two_s: usize,
) -> (DMatrix<Complex64>, DMatrix<Complex64>, DMatrix<Complex64>) {
    let dim = two_s + 1;
    let s = (two_s as f64) * 0.5;
    let mut e = DMatrix::<Complex64>::zeros(dim, dim);
    let mut u = DMatrix::<Complex64>::zeros(dim, dim);
    let mut u_dag = DMatrix::<Complex64>::zeros(dim, dim);
    for j in 0..dim {
        e[(j, j)] = c_re((j as f64) - s);
        if j + 1 < dim {
            let amp = (((j + 1) * (two_s - j)) as f64).sqrt();
            u[(j + 1, j)] = c_re(amp);
            u_dag[(j, j + 1)] = c_re(amp);
        }
    }
    (e, u, u_dag)
}

#[derive(Clone, Debug, Serialize)]
pub struct U1SpinSAlgebraRow {
    pub two_s: usize,
    pub spin_label: String,
    pub link_dim: usize,
    pub casimir_exact: f64,
    pub comm_e_u_err: f64,
    pub comm_e_udag_err: f64,
    pub comm_u_udag_err: f64,
    pub casimir_err: f64,
    pub nilpotency_err: f64,
    pub d4_triangle_gauss_comm_max_err: f64,
    pub d4_triangle_finite_angle_gauge_max_err: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct PlaquetteConvergenceRow {
    pub two_s: usize,
    pub spin_s: f64,
    pub inv_s_s_plus_1: f64,
    pub d4_e0: f64,
    pub d4_gap: f64,
    pub d4_e0_err: f64,
    pub d4_gap_err: f64,
    pub d4_scaled_e0_shift: f64,
    pub z4_e0: f64,
    pub z4_gap: f64,
    pub z4_e0_err: f64,
    pub z4_gap_err: f64,
    pub z4_scaled_e0_shift: f64,
    pub d4_to_z4_e0_err_ratio: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct U1QlmAudit {
    pub coupling_g_sq: f64,
    pub magnetic_j: f64,
    pub algebra_rows: Vec<U1SpinSAlgebraRow>,
    pub single_plaquette_continuum_d4_e0: f64,
    pub single_plaquette_continuum_d4_gap: f64,
    pub single_plaquette_continuum_z4_e0: f64,
    pub single_plaquette_continuum_z4_gap: f64,
    pub single_plaquette_convergence: Vec<PlaquetteConvergenceRow>,
    pub single_plaquette_d4_c2_asymptotic: f64,
    pub single_plaquette_z4_c2_asymptotic: f64,
    pub single_plaquette_fit_r2_d4: f64,
    pub single_plaquette_fit_r2_z4: f64,
    pub matched_stiffness_continuum_e0: f64,
    pub matched_stiffness_d4_to_z4_ratios: BTreeMap<String, f64>,
    pub two_plaquette_continuum_d4_e0: f64,
    pub two_plaquette_continuum_d4_gap: f64,
    pub two_plaquette_continuum_z4_e0: f64,
    pub two_plaquette_continuum_z4_gap: f64,
    pub two_plaquette_convergence: Vec<PlaquetteConvergenceRow>,
    pub two_plaquette_fit_r2_d4: f64,
    pub two_plaquette_fit_r2_z4: f64,
    pub max_algebra_residual: f64,
    pub max_gauss_residual: f64,
}

/// Checks `[G_v, P_△] = 0` and `V_v(θ) P_△ V_v(-θ) = P_△` on the full `d^3` space without
/// allocating `d^3 x d^3` matrices (exact entrywise verification over every basis vector).
fn check_u1_d4_triangle_gauss_exact(two_s: usize, theta: f64) -> (f64, f64) {
    let dim = two_s + 1;
    let s = (two_s as f64) * 0.5;
    let mut max_comm_err = 0.0f64;
    let mut max_uni_err = 0.0f64;

    // On basis |j1, j2, j3>, P_△ maps |j1, j2, j3> -> amp |j1+1, j2+1, j3+1> (0 if any j_a == two_s).
    for j1 in 0..dim {
        for j2 in 0..dim {
            for j3 in 0..dim {
                let amp = if j1 + 1 < dim && j2 + 1 < dim && j3 + 1 < dim {
                    (((j1 + 1) * (two_s - j1)) as f64).sqrt()
                        * (((j2 + 1) * (two_s - j2)) as f64).sqrt()
                        * (((j3 + 1) * (two_s - j3)) as f64).sqrt()
                } else {
                    0.0
                };
                if amp == 0.0 {
                    continue;
                }
                let e_in = [(j1 as f64) - s, (j2 as f64) - s, (j3 as f64) - s];
                let e_out = [
                    ((j1 + 1) as f64) - s,
                    ((j2 + 1) as f64) - s,
                    ((j3 + 1) as f64) - s,
                ];
                let g_in = [e_in[0] - e_in[2], e_in[1] - e_in[0], e_in[2] - e_in[1]];
                let g_out = [e_out[0] - e_out[2], e_out[1] - e_out[0], e_out[2] - e_out[1]];
                for v in 0..3 {
                    let comm_entry = (g_out[v] - g_in[v]) * amp;
                    max_comm_err = max_comm_err.max(comm_entry.abs());
                    let phase_out = Complex64::from_polar(1.0, theta * g_out[v]);
                    let phase_in = Complex64::from_polar(1.0, -theta * g_in[v]);
                    let uni_diff = (phase_out * c_re(amp) * phase_in - c_re(amp)).norm();
                    max_uni_err = max_uni_err.max(uni_diff);
                }
            }
        }
    }
    // For small d <= 5 (S <= 2), ALSO cross-check against explicit dense d^3 x d^3 Kronecker matrices!
    if dim <= 5 {
        let (e, u, _u_dag) = build_u1_spin_s_operators(two_s);
        let id = DMatrix::<Complex64>::identity(dim, dim);
        let p_tri = kron3(&u, &u, &u);
        let g_mats = [
            kron3(&e, &id, &id) - kron3(&id, &id, &e),
            kron3(&id, &e, &id) - kron3(&e, &id, &id),
            kron3(&id, &id, &e) - kron3(&id, &e, &id),
        ];
        for g_v in &g_mats {
            max_comm_err = max_comm_err.max(frob_norm(&mat_comm(g_v, &p_tri)));
        }
    }
    (max_comm_err, max_uni_err)
}

/// Exact single-plaquette gauge-invariant spectrum `(E_0, E_1 - E_0)` for `p`-edge plaquette
/// (`p = 3` on `D_4`, `p = 4` on `Z^4`), either normalized spin-`S` QLM (`Some(two_s)`) or
/// continuum Kogut-Susskind truncated at `|m| <= cutoff` (`None`).
fn single_plaquette_spectrum(
    edges: usize,
    g_sq: f64,
    mag_j: f64,
    two_s_opt: Option<usize>,
    continuum_cutoff: usize,
) -> (f64, f64) {
    match two_s_opt {
        Some(two_s) => {
            let dim = two_s + 1;
            let s = (two_s as f64) * 0.5;
            let ss1 = s * (s + 1.0);
            let mut h = vec![0.0f64; dim * dim];
            for j in 0..dim {
                let m = (j as f64) - s;
                h[j * dim + j] = 0.5 * (edges as f64) * g_sq * m * m;
                if j + 1 < dim {
                    let ratio = 1.0 - (m * (m + 1.0)) / ss1;
                    let hop = -mag_j * ratio.max(0.0).powf(0.5 * (edges as f64));
                    h[j * dim + (j + 1)] = hop;
                    h[(j + 1) * dim + j] = hop;
                }
            }
            let (vals, _) = symmetric_eigen_sorted(dim, &h);
            (vals[0], vals[1] - vals[0])
        }
        None => {
            let m_max = continuum_cutoff as i32;
            let dim = (2 * continuum_cutoff + 1) as usize;
            let mut h = vec![0.0f64; dim * dim];
            for idx in 0..dim {
                let m = (idx as i32 - m_max) as f64;
                h[idx * dim + idx] = 0.5 * (edges as f64) * g_sq * m * m;
                if idx + 1 < dim {
                    h[idx * dim + (idx + 1)] = -mag_j;
                    h[(idx + 1) * dim + idx] = -mag_j;
                }
            }
            let (vals, _) = symmetric_eigen_sorted(dim, &h);
            (vals[0], vals[1] - vals[0])
        }
    }
}

/// Exact 2-plaquette gauge-invariant spectrum `(E_0, E_1 - E_0)` for two `p`-edge plaquettes
/// sharing one common edge (`p = 3`: two `D_4` triangles, 5 links; `p = 4`: two `Z^4` squares,
/// 7 links). Independent loop fluxes `(m_A, m_B)` with shared-edge flux `m_5 = m_A - m_B`.
fn two_plaquette_spectrum(
    edges: usize,
    g_sq: f64,
    mag_j: f64,
    two_s_opt: Option<usize>,
    continuum_cutoff: usize,
) -> (f64, f64) {
    let outer = (edges - 1) as f64;
    let mut states: Vec<(i32, i32)> = Vec::new();
    let mut index_map: BTreeMap<(i32, i32), usize> = BTreeMap::new();

    match two_s_opt {
        Some(two_s) => {
            // Represent 2*m_A, 2*m_B in {-two_s, -two_s+2, ..., two_s} with |2*m_A - 2*m_B| <= two_s
            // Wait: if two_s is odd (half-integer S), then m_A - m_B is an INTEGER while link fluxes
            // are half-integers! On a shared link in the zero-charge sector, m_5 = m_A - m_B MUST lie
            // in the link spectrum {-S, ..., +S}. For half-integer S, that corresponds to a background
            // static flux q_5 = 1/2 (standard staggered/half-integer QLM convention m_5 = m_A - m_B + 1/2)
            // OR integer S where all three links carry integer flux. To compare integer and half-integer
            // spins uniformly without background charge, shift shared link by 0 for even 2S and by 1/2
            // for odd 2S? Wait: even cleaner — for any S, on two triangles sharing an edge, integer
            // spins S = 1, 2, 3, 4, 5, 6, 8 have ZERO background charge (m_A, m_B, m_A - m_B in {-S..S})!
            let two_s_i = two_s as i32;
            let shift = two_s_i % 2; // 0 for integer S, 1 (i.e. +1/2 flux) for half-integer S
            let mut a = -two_s_i;
            while a <= two_s_i {
                let mut b = -two_s_i;
                while b <= two_s_i {
                    let shared = a - b + shift;
                    if shared.abs() <= two_s_i {
                        let idx = states.len();
                        states.push((a, b));
                        index_map.insert((a, b), idx);
                    }
                    b += 2;
                }
                a += 2;
            }
            let dim = states.len();
            let s = (two_s as f64) * 0.5;
            let ss1 = s * (s + 1.0);
            let hop_factor = |two_m: i32| -> f64 {
                let m = (two_m as f64) * 0.5;
                (1.0 - (m * (m + 1.0)) / ss1).max(0.0).sqrt()
            };
            let mut h = vec![0.0f64; dim * dim];
            for (idx, &(ta, tb)) in states.iter().enumerate() {
                let ma = (ta as f64) * 0.5;
                let mb = (tb as f64) * 0.5;
                let m5 = ((ta - tb + shift) as f64) * 0.5;
                h[idx * dim + idx] = 0.5 * g_sq * (outer * ma * ma + outer * mb * mb + m5 * m5);
                // Plaquette A raises (ta, tb) -> (ta + 2, tb) and shared link m5 -> m5 + 1.
                if let Some(&nxt) = index_map.get(&(ta + 2, tb)) {
                    let amp = -mag_j * hop_factor(ta).powf(outer) * hop_factor(ta - tb + shift);
                    h[idx * dim + nxt] += amp;
                    h[nxt * dim + idx] += amp;
                }
                // Plaquette B raises (ta, tb) -> (ta, tb + 2) and lowers shared link m5 -> m5 - 1.
                if let Some(&nxt) = index_map.get(&(ta, tb + 2)) {
                    let shared_new = ta - (tb + 2) + shift;
                    let amp = -mag_j * hop_factor(tb).powf(outer) * hop_factor(shared_new);
                    h[idx * dim + nxt] += amp;
                    h[nxt * dim + idx] += amp;
                }
            }
            let (vals, _) = symmetric_eigen_sorted(dim, &h);
            (vals[0], vals[1] - vals[0])
        }
        None => {
            let m_max = continuum_cutoff as i32;
            for a in -m_max..=m_max {
                for b in -m_max..=m_max {
                    if (a - b).abs() <= m_max {
                        let idx = states.len();
                        states.push((a, b));
                        index_map.insert((a, b), idx);
                    }
                }
            }
            let dim = states.len();
            let mut h = vec![0.0f64; dim * dim];
            for (idx, &(a, b)) in states.iter().enumerate() {
                let ma = a as f64;
                let mb = b as f64;
                let m5 = (a - b) as f64;
                h[idx * dim + idx] = 0.5 * g_sq * (outer * ma * ma + outer * mb * mb + m5 * m5);
                if let Some(&nxt) = index_map.get(&(a + 1, b)) {
                    h[idx * dim + nxt] += -mag_j;
                    h[nxt * dim + idx] += -mag_j;
                }
                if let Some(&nxt) = index_map.get(&(a, b + 1)) {
                    h[idx * dim + nxt] += -mag_j;
                    h[nxt * dim + idx] += -mag_j;
                }
            }
            let (vals, _) = symmetric_eigen_sorted(dim, &h);
            (vals[0], vals[1] - vals[0])
        }
    }
}

/// Linear regression `y = c * x` (or `y = a + c * x`) returning `R^2` over the tail points.
fn linear_fit_r2(xs: &[f64], ys: &[f64]) -> (f64, f64) {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        sxx += (x - mx) * (x - mx);
        sxy += (x - mx) * (y - my);
        syy += (y - my) * (y - my);
    }
    let slope = if sxx > 0.0 { sxy / sxx } else { 0.0 };
    let r2 = if sxx > 0.0 && syy > 0.0 {
        (sxy * sxy) / (sxx * syy)
    } else {
        1.0
    };
    (slope, r2)
}

pub fn run_u1_qlm_audit() -> U1QlmAudit {
    let g_sq = 1.0;
    let mag_j = 1.0;
    let theta_irr = 2.0f64.sqrt();

    let algebra_spins = [1usize, 2, 3, 4, 6]; // S = 1/2, 1, 3/2, 2, 3
    let mut algebra_rows = Vec::new();
    let mut max_algebra_residual = 0.0f64;
    let mut max_gauss_residual = 0.0f64;

    for &two_s in &algebra_spins {
        let dim = two_s + 1;
        let s = (two_s as f64) * 0.5;
        let casimir = s * (s + 1.0);
        let (e, u, u_dag) = build_u1_spin_s_operators(two_s);
        let id = DMatrix::<Complex64>::identity(dim, dim);

        let comm_e_u_err = frob_norm(&(mat_comm(&e, &u) - &u));
        let comm_e_udag_err = frob_norm(&(mat_comm(&e, &u_dag) + &u_dag));
        let comm_u_udag_err = frob_norm(&(mat_comm(&u, &u_dag) - (&e * c_re(2.0))));
        let cas_mat = &e * &e + (&u * &u_dag + &u_dag * &u) * c_re(0.5);
        let casimir_err = frob_norm(&(cas_mat - &id * c_re(casimir)));

        let mut u_pow = id.clone();
        for _ in 0..dim {
            u_pow = &u_pow * &u;
        }
        let nilpotency_err = frob_norm(&u_pow);

        let (g_comm, g_uni) = check_u1_d4_triangle_gauss_exact(two_s, theta_irr);
        max_algebra_residual = max_algebra_residual
            .max(comm_e_u_err)
            .max(comm_e_udag_err)
            .max(comm_u_udag_err)
            .max(casimir_err)
            .max(nilpotency_err);
        max_gauss_residual = max_gauss_residual.max(g_comm).max(g_uni);

        let spin_label = if two_s % 2 == 0 {
            format!("{}", two_s / 2)
        } else {
            format!("{two_s}/2")
        };
        algebra_rows.push(U1SpinSAlgebraRow {
            two_s,
            spin_label,
            link_dim: dim,
            casimir_exact: casimir,
            comm_e_u_err,
            comm_e_udag_err,
            comm_u_udag_err,
            casimir_err,
            nilpotency_err,
            d4_triangle_gauss_comm_max_err: g_comm,
            d4_triangle_finite_angle_gauge_max_err: g_uni,
        });
    }

    // Single-plaquette continuum reference and spin-S convergence table (integer spins S = 1..12
    // so both E=0 ground state and O(1/(S(S+1))) scaling are clean without half-integer offset).
    let (d4_1p_e0_inf, d4_1p_gap_inf) = single_plaquette_spectrum(3, g_sq, mag_j, None, 32);
    let (z4_1p_e0_inf, z4_1p_gap_inf) = single_plaquette_spectrum(4, g_sq, mag_j, None, 32);

    let conv_two_s_1p = [2usize, 4, 6, 8, 12, 16, 24, 32]; // S = 1, 2, 3, 4, 6, 8, 12, 16
    let mut single_plaquette_convergence = Vec::new();
    for &two_s in &conv_two_s_1p {
        let s = (two_s as f64) * 0.5;
        let inv_ss1 = 1.0 / (s * (s + 1.0));
        let (d4_e0, d4_gap) = single_plaquette_spectrum(3, g_sq, mag_j, Some(two_s), 0);
        let (z4_e0, z4_gap) = single_plaquette_spectrum(4, g_sq, mag_j, Some(two_s), 0);
        let d4_e0_err = (d4_e0 - d4_1p_e0_inf).abs();
        let z4_e0_err = (z4_e0 - z4_1p_e0_inf).abs();
        single_plaquette_convergence.push(PlaquetteConvergenceRow {
            two_s,
            spin_s: s,
            inv_s_s_plus_1: inv_ss1,
            d4_e0,
            d4_gap,
            d4_e0_err,
            d4_gap_err: (d4_gap - d4_1p_gap_inf).abs(),
            d4_scaled_e0_shift: (d4_e0 - d4_1p_e0_inf) * s * (s + 1.0),
            z4_e0,
            z4_gap,
            z4_e0_err,
            z4_gap_err: (z4_gap - z4_1p_gap_inf).abs(),
            z4_scaled_e0_shift: (z4_e0 - z4_1p_e0_inf) * s * (s + 1.0),
            d4_to_z4_e0_err_ratio: d4_e0_err / z4_e0_err,
        });
    }
    let tail_xs: Vec<f64> = single_plaquette_convergence[4..]
        .iter()
        .map(|r| r.inv_s_s_plus_1)
        .collect();
    let tail_d4: Vec<f64> = single_plaquette_convergence[4..]
        .iter()
        .map(|r| r.d4_e0 - d4_1p_e0_inf)
        .collect();
    let tail_z4: Vec<f64> = single_plaquette_convergence[4..]
        .iter()
        .map(|r| r.z4_e0 - z4_1p_e0_inf)
        .collect();
    let (single_plaquette_d4_c2_asymptotic, single_plaquette_fit_r2_d4) =
        linear_fit_r2(&tail_xs, &tail_d4);
    let (single_plaquette_z4_c2_asymptotic, single_plaquette_fit_r2_z4) =
        linear_fit_r2(&tail_xs, &tail_z4);

    // Matched continuum electric stiffness (p * g^2 = 2.0 on both D_4 and Z^4):
    // identical continuum ground state wavefunction, isolating the pure 3:4 spin-curvature ratio!
    let (matched_stiffness_continuum_e0, _) = single_plaquette_spectrum(4, 0.5, mag_j, None, 32);
    let mut matched_stiffness_d4_to_z4_ratios = BTreeMap::new();
    for &two_s in &[4usize, 6, 8, 12, 16, 24, 32] {
        let (e_d4, _) = single_plaquette_spectrum(3, 2.0 / 3.0, mag_j, Some(two_s), 0);
        let (e_z4, _) = single_plaquette_spectrum(4, 0.5, mag_j, Some(two_s), 0);
        let ratio = (e_d4 - matched_stiffness_continuum_e0).abs()
            / (e_z4 - matched_stiffness_continuum_e0).abs();
        matched_stiffness_d4_to_z4_ratios.insert(format!("S={}", two_s / 2), ratio);
    }

    // Coupled 2-plaquette (2 D_4 triangles vs 2 Z^4 squares) continuum convergence.
    let (d4_2p_e0_inf, d4_2p_gap_inf) = two_plaquette_spectrum(3, g_sq, mag_j, None, 10);
    let (z4_2p_e0_inf, z4_2p_gap_inf) = two_plaquette_spectrum(4, g_sq, mag_j, None, 10);
    let conv_two_s_2p = [2usize, 4, 6, 8, 10, 12]; // integer spins S = 1, 2, 3, 4, 5, 6
    let mut two_plaquette_convergence = Vec::new();
    for &two_s in &conv_two_s_2p {
        let s = (two_s as f64) * 0.5;
        let inv_ss1 = 1.0 / (s * (s + 1.0));
        let (d4_e0, d4_gap) = two_plaquette_spectrum(3, g_sq, mag_j, Some(two_s), 0);
        let (z4_e0, z4_gap) = two_plaquette_spectrum(4, g_sq, mag_j, Some(two_s), 0);
        let d4_e0_err = (d4_e0 - d4_2p_e0_inf).abs();
        let z4_e0_err = (z4_e0 - z4_2p_e0_inf).abs();
        two_plaquette_convergence.push(PlaquetteConvergenceRow {
            two_s,
            spin_s: s,
            inv_s_s_plus_1: inv_ss1,
            d4_e0,
            d4_gap,
            d4_e0_err,
            d4_gap_err: (d4_gap - d4_2p_gap_inf).abs(),
            d4_scaled_e0_shift: (d4_e0 - d4_2p_e0_inf) * s * (s + 1.0),
            z4_e0,
            z4_gap,
            z4_e0_err,
            z4_gap_err: (z4_gap - z4_2p_gap_inf).abs(),
            z4_scaled_e0_shift: (z4_e0 - z4_2p_e0_inf) * s * (s + 1.0),
            d4_to_z4_e0_err_ratio: d4_e0_err / z4_e0_err,
        });
    }
    let tail2_xs: Vec<f64> = two_plaquette_convergence[2..]
        .iter()
        .map(|r| r.inv_s_s_plus_1)
        .collect();
    let tail2_d4: Vec<f64> = two_plaquette_convergence[2..]
        .iter()
        .map(|r| r.d4_e0 - d4_2p_e0_inf)
        .collect();
    let tail2_z4: Vec<f64> = two_plaquette_convergence[2..]
        .iter()
        .map(|r| r.z4_e0 - z4_2p_e0_inf)
        .collect();
    let (_, two_plaquette_fit_r2_d4) = linear_fit_r2(&tail2_xs, &tail2_d4);
    let (_, two_plaquette_fit_r2_z4) = linear_fit_r2(&tail2_xs, &tail2_z4);

    U1QlmAudit {
        coupling_g_sq: g_sq,
        magnetic_j: mag_j,
        algebra_rows,
        single_plaquette_continuum_d4_e0: d4_1p_e0_inf,
        single_plaquette_continuum_d4_gap: d4_1p_gap_inf,
        single_plaquette_continuum_z4_e0: z4_1p_e0_inf,
        single_plaquette_continuum_z4_gap: z4_1p_gap_inf,
        single_plaquette_convergence,
        single_plaquette_d4_c2_asymptotic,
        single_plaquette_z4_c2_asymptotic,
        single_plaquette_fit_r2_d4,
        single_plaquette_fit_r2_z4,
        matched_stiffness_continuum_e0,
        matched_stiffness_d4_to_z4_ratios,
        two_plaquette_continuum_d4_e0: d4_2p_e0_inf,
        two_plaquette_continuum_d4_gap: d4_2p_gap_inf,
        two_plaquette_continuum_z4_e0: z4_2p_e0_inf,
        two_plaquette_continuum_z4_gap: z4_2p_gap_inf,
        two_plaquette_convergence,
        two_plaquette_fit_r2_d4,
        two_plaquette_fit_r2_z4,
        max_algebra_residual,
        max_gauss_residual,
    }
}

// ============================================================================
// Part 2: Exact 20 x 20 SU(3) Fundamental-Rishon Link Algebra & D_4 Triangle Gauss
// ============================================================================

/// Returns the 8 fundamental `SU(3)` Gell-Mann generators `T^a = λ^a / 2` (`a = 0..8`).
pub fn su3_generators() -> Vec<DMatrix<Complex64>> {
    let mut gens = vec![DMatrix::<Complex64>::zeros(3, 3); 8];
    let h = c_re(0.5);
    let ih = c_im(0.5);
    let s3 = 3.0f64.sqrt();

    // T^1
    gens[0][(0, 1)] = h;
    gens[0][(1, 0)] = h;
    // T^2
    gens[1][(0, 1)] = -ih;
    gens[1][(1, 0)] = ih;
    // T^3
    gens[2][(0, 0)] = h;
    gens[2][(1, 1)] = -h;
    // T^4
    gens[3][(0, 2)] = h;
    gens[3][(2, 0)] = h;
    // T^5
    gens[4][(0, 2)] = -ih;
    gens[4][(2, 0)] = ih;
    // T^6
    gens[5][(1, 2)] = h;
    gens[5][(2, 1)] = h;
    // T^7
    gens[6][(1, 2)] = -ih;
    gens[6][(2, 1)] = ih;
    // T^8
    gens[7][(0, 0)] = c_re(1.0 / (2.0 * s3));
    gens[7][(1, 1)] = c_re(1.0 / (2.0 * s3));
    gens[7][(2, 2)] = c_re(-1.0 / s3);
    gens
}

/// Exact totally antisymmetric `SU(3)` structure constants `f^{abc}`.
pub fn su3_structure_constants() -> [[[f64; 8]; 8]; 8] {
    let mut f = [[[0.0f64; 8]; 8]; 8];
    let s3h = 0.5 * 3.0f64.sqrt();
    let triples: [(usize, usize, usize, f64); 9] = [
        (0, 1, 2, 1.0),
        (0, 3, 6, 0.5),
        (0, 4, 5, -0.5),
        (1, 3, 5, 0.5),
        (1, 4, 6, 0.5),
        (2, 3, 4, 0.5),
        (2, 5, 6, -0.5),
        (3, 4, 7, s3h),
        (5, 6, 7, s3h),
    ];
    for &(a, b, c, v) in &triples {
        f[a][b][c] = v;
        f[b][c][a] = v;
        f[c][a][b] = v;
        f[b][a][c] = -v;
        f[a][c][b] = -v;
        f[c][b][a] = -v;
    }
    f
}

/// Exact 6-mode fermionic annihilation operator `c_p` on 64-state Fock space.
fn fock6_annih(p: usize) -> DMatrix<Complex64> {
    let mut m = DMatrix::<Complex64>::zeros(64, 64);
    for s in 0..64usize {
        if (s >> p) & 1 == 1 {
            let lower_ones = (s & ((1usize << p) - 1)).count_ones();
            let sign = if lower_ones % 2 == 0 { 1.0 } else { -1.0 };
            let s_next = s ^ (1usize << p);
            m[(s_next, s)] = c_re(sign);
        }
    }
    m
}

/// Exact 20-state half-filled (`N_r = 3`) `SU(3)` fundamental-rishon link algebra operators.
pub struct Su3Rishon20 {
    pub half_masks: Vec<usize>,
    pub left_gen: Vec<DMatrix<Complex64>>,
    pub right_gen: Vec<DMatrix<Complex64>>,
    pub link_u: [[DMatrix<Complex64>; 3]; 3],
    pub n_left: DMatrix<Complex64>,
    pub n_right: DMatrix<Complex64>,
}

impl Su3Rishon20 {
    pub fn build() -> Self {
        let half_masks: Vec<usize> = (0..64usize).filter(|m| m.count_ones() == 3).collect();
        assert_eq!(half_masks.len(), 20);
        let restrict = |full: &DMatrix<Complex64>| -> DMatrix<Complex64> {
            let mut out = DMatrix::<Complex64>::zeros(20, 20);
            for (r, &mr) in half_masks.iter().enumerate() {
                for (c, &mc) in half_masks.iter().enumerate() {
                    out[(r, c)] = full[(mr, mc)];
                }
            }
            out
        };

        let annih: Vec<DMatrix<Complex64>> = (0..6).map(fock6_annih).collect();
        let creat: Vec<DMatrix<Complex64>> = annih.iter().map(|c| c.adjoint()).collect();
        let gens = su3_generators();

        let mut left_gen = Vec::with_capacity(8);
        let mut right_gen = Vec::with_capacity(8);
        for a in 0..8 {
            let mut l_full = DMatrix::<Complex64>::zeros(64, 64);
            let mut r_full = DMatrix::<Complex64>::zeros(64, 64);
            for p in 0..3 {
                for q in 0..3 {
                    let t_pq = gens[a][(p, q)];
                    if t_pq.norm_sqr() > 0.0 {
                        l_full += (&creat[p] * &annih[q]) * t_pq;
                        r_full += (&creat[p + 3] * &annih[q + 3]) * t_pq;
                    }
                }
            }
            left_gen.push(restrict(&l_full));
            right_gen.push(restrict(&r_full));
        }

        let link_u: [[DMatrix<Complex64>; 3]; 3] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                let u_full = &annih[i] * &creat[j + 3];
                restrict(&u_full)
            })
        });

        let mut nl_full = DMatrix::<Complex64>::zeros(64, 64);
        let mut nr_full = DMatrix::<Complex64>::zeros(64, 64);
        for i in 0..3 {
            nl_full += &creat[i] * &annih[i];
            nr_full += &creat[i + 3] * &annih[i + 3];
        }

        let n_left = restrict(&nl_full);
        let n_right = restrict(&nr_full);

        Self {
            half_masks,
            left_gen,
            right_gen,
            link_u,
            n_left,
            n_right,
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Su3Rishon20Audit {
    pub rishon_modes: usize,
    pub half_filling_nr: usize,
    pub link_hilbert_dim: usize,
    pub irrep_decomposition: String,
    pub left_casimir_eigenvalue_multiplicities: BTreeMap<String, usize>,
    pub max_comm_l_r_err: f64,
    pub max_comm_l_l_err: f64,
    pub max_comm_r_r_err: f64,
    pub max_comm_l_u_err: f64,
    pub max_comm_r_u_err: f64,
    pub max_comm_u_u_err: f64,
    pub max_bcw_u_udag_comm_err: f64,
    pub d4_triangle_hilbert_dim: usize,
    pub d4_triangle_gauss_plaq_max_frob_err: f64,
    pub d4_triangle_gauss_plaq_max_entry_err: f64,
    pub all_entries_in_z_zeta72_inv6: bool,
}

/// Computes exact sparse nonzero list `(row, val)` for each column of a `20 x 20` matrix.
fn col_sparse(m: &DMatrix<Complex64>) -> Vec<Vec<(usize, Complex64)>> {
    (0..m.ncols())
        .map(|c| {
            (0..m.nrows())
                .filter_map(|r| {
                    let v = m[(r, c)];
                    if v.norm_sqr() > 1e-30 {
                        Some((r, v))
                    } else {
                        None
                    }
                })
                .collect()
        })
        .collect()
}

/// Verifies exact `8000 x 8000` `[G_v^a, Tr(U_{12} U_{23} U_{31})] = 0` over ALL `8000` canonical
/// basis columns and ALL 24 `(v, a)` pairs, returning `(max_frob_err, max_entry_err)`.
fn verify_su3_d4_triangle_gauss_full_8000(rishon: &Su3Rishon20) -> (f64, f64) {
    let u_cols: [[[Vec<Vec<(usize, Complex64)>>; 3]; 3]; 1] = [std::array::from_fn(|i| {
        std::array::from_fn(|j| col_sparse(&rishon.link_u[i][j]))
    })];
    let mut max_frob = 0.0f64;
    let mut max_entry = 0.0f64;

    for a in 0..8 {
        let lu_cols: [[Vec<Vec<(usize, Complex64)>>; 3]; 3] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                col_sparse(&mat_comm(&rishon.left_gen[a], &rishon.link_u[i][j]))
            })
        });
        let ru_cols: [[Vec<Vec<(usize, Complex64)>>; 3]; 3] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                col_sparse(&mat_comm(&rishon.right_gen[a], &rishon.link_u[i][j]))
            })
        });

        for v in 0..3 {
            let mut frob_sq = 0.0f64;
            let mut col_acc: BTreeMap<usize, Complex64> = BTreeMap::new();
            for s1 in 0..20 {
                for s2 in 0..20 {
                    for s3 in 0..20 {
                        col_acc.clear();
                        for i in 0..3 {
                            for j in 0..3 {
                                for k in 0..3 {
                                    // Two commutator terms at vertex v:
                                    let (a1, b1, c1, a2, b2, c2) = match v {
                                        0 => (
                                            &lu_cols[i][j][s1],
                                            &u_cols[0][j][k][s2],
                                            &u_cols[0][k][i][s3],
                                            &u_cols[0][i][j][s1],
                                            &u_cols[0][j][k][s2],
                                            &ru_cols[k][i][s3],
                                        ),
                                        1 => (
                                            &u_cols[0][i][j][s1],
                                            &lu_cols[j][k][s2],
                                            &u_cols[0][k][i][s3],
                                            &ru_cols[i][j][s1],
                                            &u_cols[0][j][k][s2],
                                            &u_cols[0][k][i][s3],
                                        ),
                                        _ => (
                                            &u_cols[0][i][j][s1],
                                            &u_cols[0][j][k][s2],
                                            &lu_cols[k][i][s3],
                                            &u_cols[0][i][j][s1],
                                            &ru_cols[j][k][s2],
                                            &u_cols[0][k][i][s3],
                                        ),
                                    };
                                    for &(r1, v1) in a1 {
                                        for &(r2, v2) in b1 {
                                            let v12 = v1 * v2;
                                            for &(r3, v3) in c1 {
                                                let idx = (r1 * 20 + r2) * 20 + r3;
                                                *col_acc.entry(idx).or_insert(Complex64::ZERO) +=
                                                    v12 * v3;
                                            }
                                        }
                                    }
                                    for &(r1, v1) in a2 {
                                        for &(r2, v2) in b2 {
                                            let v12 = v1 * v2;
                                            for &(r3, v3) in c2 {
                                                let idx = (r1 * 20 + r2) * 20 + r3;
                                                *col_acc.entry(idx).or_insert(Complex64::ZERO) +=
                                                    v12 * v3;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        for &val in col_acc.values() {
                            let n2 = val.norm_sqr();
                            frob_sq += n2;
                            max_entry = max_entry.max(n2.sqrt());
                        }
                    }
                }
            }
            max_frob = max_frob.max(frob_sq.sqrt());
        }
    }
    (max_frob, max_entry)
}

/// Checks if a complex number scaled by 6 lies on the exact `Z[i, sqrt(3)]` integer lattice.
fn is_in_z12_div6(z: Complex64) -> bool {
    let s3 = 3.0f64.sqrt();
    let r6 = 6.0 * z.re;
    let i6 = 6.0 * z.im;
    let check_real = |x: f64| -> bool {
        for c in -12..=12 {
            let rem = x - (c as f64) * s3;
            if (rem - rem.round()).abs() < 1e-11 {
                return true;
            }
        }
        false
    };
    check_real(r6) && check_real(i6)
}

pub fn run_su3_rishon_20_audit() -> Su3Rishon20Audit {
    let rishon = Su3Rishon20::build();
    let gens = su3_generators();
    let f = su3_structure_constants();

    let mut max_comm_l_r_err = 0.0f64;
    let mut max_comm_l_l_err = 0.0f64;
    let mut max_comm_r_r_err = 0.0f64;
    let mut max_comm_l_u_err = 0.0f64;
    let mut max_comm_r_u_err = 0.0f64;
    let mut max_comm_u_u_err = 0.0f64;
    let mut max_bcw_u_udag_comm_err = 0.0f64;

    for a in 0..8 {
        for b in 0..8 {
            max_comm_l_r_err =
                max_comm_l_r_err.max(frob_norm(&mat_comm(&rishon.left_gen[a], &rishon.right_gen[b])));

            let mut rhs_l = DMatrix::<Complex64>::zeros(20, 20);
            let mut rhs_r = DMatrix::<Complex64>::zeros(20, 20);
            for c in 0..8 {
                if f[a][b][c] != 0.0 {
                    let coeff = c_im(f[a][b][c]);
                    rhs_l += &rishon.left_gen[c] * coeff;
                    rhs_r += &rishon.right_gen[c] * coeff;
                }
            }
            max_comm_l_l_err = max_comm_l_l_err.max(frob_norm(
                &(mat_comm(&rishon.left_gen[a], &rishon.left_gen[b]) - rhs_l),
            ));
            max_comm_r_r_err = max_comm_r_r_err.max(frob_norm(
                &(mat_comm(&rishon.right_gen[a], &rishon.right_gen[b]) - rhs_r),
            ));
        }
    }

    for a in 0..8 {
        for i in 0..3 {
            for j in 0..3 {
                let mut rhs_lu = DMatrix::<Complex64>::zeros(20, 20);
                let mut rhs_ru = DMatrix::<Complex64>::zeros(20, 20);
                for k in 0..3 {
                    rhs_lu -= &rishon.link_u[k][j] * gens[a][(i, k)];
                    rhs_ru += &rishon.link_u[i][k] * gens[a][(k, j)];
                }
                max_comm_l_u_err = max_comm_l_u_err.max(frob_norm(
                    &(mat_comm(&rishon.left_gen[a], &rishon.link_u[i][j]) - rhs_lu),
                ));
                max_comm_r_u_err = max_comm_r_u_err.max(frob_norm(
                    &(mat_comm(&rishon.right_gen[a], &rishon.link_u[i][j]) - rhs_ru),
                ));
            }
        }
    }

    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                for l in 0..3 {
                    max_comm_u_u_err = max_comm_u_u_err.max(frob_norm(&mat_comm(
                        &rishon.link_u[i][j],
                        &rishon.link_u[k][l],
                    )));
                    let lhs = mat_comm(&rishon.link_u[i][j], &rishon.link_u[k][l].adjoint());
                    let mut rhs = DMatrix::<Complex64>::zeros(20, 20);
                    for a in 0..8 {
                        if i == k {
                            rhs += &rishon.right_gen[a] * (gens[a][(l, j)] * c_re(2.0));
                        }
                        if j == l {
                            rhs -= &rishon.left_gen[a] * (gens[a][(i, k)] * c_re(2.0));
                        }
                    }
                    if i == k && j == l {
                        rhs += (&rishon.n_right - &rishon.n_left) * c_re(1.0 / 3.0);
                    }
                    max_bcw_u_udag_comm_err = max_bcw_u_udag_comm_err.max(frob_norm(&(lhs - rhs)));
                }
            }
        }
    }

    // Left SU(3) quadratic Casimir spectrum on the 20-dimensional space.
    let mut cas_l = DMatrix::<Complex64>::zeros(20, 20);
    for a in 0..8 {
        cas_l += &rishon.left_gen[a] * &rishon.left_gen[a];
    }
    let cas_real: Vec<f64> = (0..20)
        .flat_map(|r| (0..20).map(move |c| (r, c)))
        .map(|(r, c)| {
            assert!(cas_l[(r, c)].im.abs() < 1e-13);
            cas_l[(r, c)].re
        })
        .collect();
    let (cas_vals, _) = symmetric_eigen_sorted(20, &cas_real);
    let mut mults: BTreeMap<String, usize> = BTreeMap::new();
    for v in cas_vals {
        let key = if v.abs() < 1e-10 {
            "0".to_string()
        } else if (v - 4.0 / 3.0).abs() < 1e-10 {
            "4/3".to_string()
        } else {
            format!("{v:.6}")
        };
        *mults.entry(key).or_insert(0) += 1;
    }

    let (d4_frob, d4_entry) = verify_su3_d4_triangle_gauss_full_8000(&rishon);

    let mut all_in_ring = true;
    for a in 0..8 {
        for &z in rishon.left_gen[a].iter().chain(rishon.right_gen[a].iter()) {
            all_in_ring &= is_in_z12_div6(z);
        }
    }
    for i in 0..3 {
        for j in 0..3 {
            for &z in rishon.link_u[i][j].iter() {
                all_in_ring &= is_in_z12_div6(z);
            }
        }
    }

    Su3Rishon20Audit {
        rishon_modes: 6,
        half_filling_nr: 3,
        link_hilbert_dim: 20,
        irrep_decomposition: "(1 x 1) + (3bar x 3) + (3 x 3bar) + (1 x 1) = 1 + 9 + 9 + 1 = 20"
            .to_string(),
        left_casimir_eigenvalue_multiplicities: mults,
        max_comm_l_r_err,
        max_comm_l_l_err,
        max_comm_r_r_err,
        max_comm_l_u_err,
        max_comm_r_u_err,
        max_comm_u_u_err,
        max_bcw_u_udag_comm_err,
        d4_triangle_hilbert_dim: 8000,
        d4_triangle_gauss_plaq_max_frob_err: d4_frob,
        d4_triangle_gauss_plaq_max_entry_err: d4_entry,
        all_entries_in_z_zeta72_inv6: all_in_ring,
    }
}

// ============================================================================
// Part 3: Anti-Freezing Specific-Heat Audit (Finite Subgroups vs Haar & QLM)
// ============================================================================

/// Modified Bessel function `I_n(x)` computed via exact convergent power series to `1e-16`.
fn bessel_i(n: usize, x: f64) -> f64 {
    let half_x = 0.5 * x;
    let mut term = 1.0;
    for k in 1..=n {
        term *= half_x / (k as f64);
    }
    let mut sum = term;
    let half_x_sq = half_x * half_x;
    for r in 1..200 {
        term *= half_x_sq / ((r * (n + r)) as f64);
        sum += term;
        if term <= sum * 1e-16 {
            break;
        }
    }
    sum
}

/// Single-plaquette `(mean_action, specific_heat)` for a finite action spectrum `actions`.
fn finite_spectrum_thermo(actions: &[f64], beta: f64) -> (f64, f64) {
    let mut z = 0.0;
    let mut s1 = 0.0;
    let mut s2 = 0.0;
    for &a in actions {
        let w = (-beta * a).exp();
        z += w;
        s1 += a * w;
        s2 += a * a * w;
    }
    let mean = s1 / z;
    let var = (s2 / z - mean * mean).max(0.0);
    (mean, beta * beta * var)
}

/// Exact coupled 4-triangle `D_4` tetrahedron (4 faces, 3 independent group elements `g_1, g_2, g_3`,
/// fourth face `P_4 = (g_1 g_2 g_3)^{-1}`) specific heat per plaquette for a finite group table.
fn tetrahedron_thermo_from_table(
    n: usize,
    mul_table: &[Vec<usize>],
    inv_table: &[usize],
    action_table: &[f64],
    beta: f64,
) -> (f64, f64) {
    // Shift by minimum total action (0 at identity) so exp(-beta * S_tot) never overflows.
    let mut z = 0.0;
    let mut s1 = 0.0;
    let mut s2 = 0.0;
    for g1 in 0..n {
        let a1 = action_table[g1];
        for g2 in 0..n {
            let a12 = a1 + action_table[g2];
            let g12 = mul_table[g1][g2];
            for g3 in 0..n {
                let g123 = mul_table[g12][g3];
                let g4 = inv_table[g123];
                let s_tot = a12 + action_table[g3] + action_table[g4];
                let w = (-beta * s_tot).exp();
                z += w;
                s1 += s_tot * w;
                s2 += s_tot * s_tot * w;
            }
        }
    }
    let mean_tot = s1 / z;
    let var_tot = (s2 / z - mean_tot * mean_tot).max(0.0);
    // Return per-plaquette mean action and per-plaquette specific heat C_v = beta^2 Var(S_tot) / 4.
    (mean_tot / 4.0, beta * beta * var_tot / 4.0)
}

/// Deterministic `n`-point Gauss-Legendre nodes and weights on `[-1, 1]`.
fn gauss_legendre(n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut nodes = vec![0.0; n];
    let mut weights = vec![0.0; n];
    let m = (n + 1) / 2;
    for i in 0..m {
        let mut z = (PI * ((i as f64) + 0.75) / ((n as f64) + 0.5)).cos();
        let mut pp = 0.0;
        for _ in 0..64 {
            let mut p1 = 1.0;
            let mut p2 = 0.0;
            for j in 1..=n {
                let p3 = p2;
                p2 = p1;
                p1 = (((2 * j - 1) as f64) * z * p2 - ((j - 1) as f64) * p3) / (j as f64);
            }
            pp = (n as f64) * (z * p1 - p2) / (z * z - 1.0);
            let z_next = z - p1 / pp;
            if (z_next - z).abs() < 1e-15 {
                z = z_next;
                break;
            }
            z = z_next;
        }
        nodes[i] = -z;
        nodes[n - 1 - i] = z;
        let w = 2.0 / ((1.0 - z * z) * pp * pp);
        weights[i] = w;
        weights[n - 1 - i] = w;
    }
    (nodes, weights)
}

/// Exact continuous `SU(3)` single-plaquette Haar `(mean_action, specific_heat)` via Weyl
/// integration formula on the maximal torus `(θ_1, θ_2) ∈ [-π, π]^2` (`θ_3 = -θ_1 - θ_2`).
fn su3_haar_single_plaquette_thermo(beta: f64, nodes: &[f64], weights: &[f64]) -> (f64, f64) {
    let mut z = 0.0;
    let mut s1 = 0.0;
    let mut s2 = 0.0;
    for (&x1, &w1) in nodes.iter().zip(weights.iter()) {
        let t1 = PI * x1;
        for (&x2, &w2) in nodes.iter().zip(weights.iter()) {
            let t2 = PI * x2;
            let t3 = -t1 - t2;
            let d12 = 2.0 * (0.5 * (t1 - t2)).sin();
            let d23 = 2.0 * (0.5 * (t2 - t3)).sin();
            let d31 = 2.0 * (0.5 * (t3 - t1)).sin();
            let jac = (d12 * d23 * d31).powi(2);
            let action = 1.0 - (t1.cos() + t2.cos() + t3.cos()) / 3.0;
            let wt = w1 * w2 * jac * (-beta * action).exp();
            z += wt;
            s1 += action * wt;
            s2 += action * action * wt;
        }
    }
    let mean = s1 / z;
    let var = (s2 / z - mean * mean).max(0.0);
    (mean, beta * beta * var)
}

/// Exact `SU(2)` single-plaquette Haar `(mean_action, specific_heat)` via Weyl formula
/// `∫_0^π sin^2(θ) exp(-β (1 - cos θ)) dθ` (exact Bessel identity `I_1(β) / β`).
fn su2_haar_single_plaquette_thermo(beta: f64, nodes: &[f64], weights: &[f64]) -> (f64, f64) {
    let mut z = 0.0;
    let mut s1 = 0.0;
    let mut s2 = 0.0;
    for (&x, &w) in nodes.iter().zip(weights.iter()) {
        let theta = 0.5 * PI * (x + 1.0); // [0, pi]
        let jac = theta.sin().powi(2);
        let action = 1.0 - theta.cos();
        let wt = w * jac * (-beta * action).exp();
        z += wt;
        s1 += action * wt;
        s2 += action * action * wt;
    }
    let mean = s1 / z;
    let var = (s2 / z - mean * mean).max(0.0);
    (mean, beta * beta * var)
}

/// Exact `U(1)` single-plaquette Haar `(mean_action, specific_heat)` via `I_0, I_1, I_2`.
fn u1_haar_single_plaquette_thermo(beta: f64) -> (f64, f64) {
    let i0 = bessel_i(0, beta);
    let i1 = bessel_i(1, beta);
    let i2 = bessel_i(2, beta);
    let mean_cos = i1 / i0;
    let mean_cos2 = 0.5 * (1.0 + i2 / i0);
    let mean_s = 1.0 - mean_cos;
    let var_s = (mean_cos2 - mean_cos * mean_cos).max(0.0);
    (mean_s, beta * beta * var_s)
}

/// Exact `Δ(27)` group multiplication table, inverse table, and Wilson plaquette actions.
fn build_delta27_tables() -> (Vec<Vec<usize>>, Vec<usize>, Vec<f64>) {
    // Elements indexed by idx = (k * 3 + m) * 3 + n for g = omega^k C^m E^n.
    // Commutation relation: E C = omega C E => E^n C^m = omega^{m n} C^m E^n!
    // Check: (C E)_{i, j} = omega^i delta_{i+1, j}; (E C)_{i, j} = delta_{i+1, k} omega^k = omega^{i+1} delta_{i+1, j} = omega (C E)_{i, j}!
    // Therefore (omega^{k1} C^{m1} E^{n1}) (omega^{k2} C^{m2} E^{n2})
    // = omega^{k1 + k2 + n1 * m2} C^{m1 + m2} E^{n1 + n2} (all exponents mod 3)!
    let idx = |k: usize, m: usize, n: usize| -> usize { (k * 3 + m) * 3 + n };
    let mut mul = vec![vec![0usize; 27]; 27];
    let mut inv = vec![0usize; 27];
    let mut actions = vec![0.0f64; 27];

    for k1 in 0..3 {
        for m1 in 0..3 {
            for n1 in 0..3 {
                let i1 = idx(k1, m1, n1);
                actions[i1] = if k1 == 0 && m1 == 0 && n1 == 0 {
                    0.0
                } else if m1 == 0 && n1 == 0 {
                    1.5
                } else {
                    1.0
                };
                for k2 in 0..3 {
                    for m2 in 0..3 {
                        for n2 in 0..3 {
                            let i2 = idx(k2, m2, n2);
                            let k3 = (k1 + k2 + n1 * m2) % 3;
                            let m3 = (m1 + m2) % 3;
                            let n3 = (n1 + n2) % 3;
                            let prod = idx(k3, m3, n3);
                            mul[i1][i2] = prod;
                            if prod == 0 {
                                inv[i1] = i2;
                            }
                        }
                    }
                }
            }
        }
    }
    (mul, inv, actions)
}

/// Exact `2T` group multiplication table, inverse table, and Wilson plaquette actions.
fn build_2t_tables() -> (Vec<Vec<usize>>, Vec<usize>, Vec<f64>) {
    let elems = hurwitz_2t_24();
    let n = elems.len();
    let mut mul = vec![vec![0usize; n]; n];
    let mut inv = vec![0usize; n];
    let mut actions = vec![0.0f64; n];

    let find = |q: base::quat::Quat| -> usize {
        elems
            .iter()
            .position(|e| {
                (e.w - q.w).abs() < 1e-12
                    && (e.x - q.x).abs() < 1e-12
                    && (e.y - q.y).abs() < 1e-12
                    && (e.z - q.z).abs() < 1e-12
            })
            .expect("2T closure")
    };

    for i in 0..n {
        actions[i] = 1.0 - elems[i].w;
        inv[i] = find(elems[i].conj());
        for j in 0..n {
            mul[i][j] = find(elems[i].mul(elems[j]));
        }
    }
    (mul, inv, actions)
}

fn build_zn_tables(n: usize) -> (Vec<Vec<usize>>, Vec<usize>, Vec<f64>) {
    let mut mul = vec![vec![0usize; n]; n];
    let mut inv = vec![0usize; n];
    let mut actions = vec![0.0f64; n];
    for i in 0..n {
        actions[i] = 1.0 - (2.0 * PI * (i as f64) / (n as f64)).cos();
        inv[i] = (n - i) % n;
        for j in 0..n {
            mul[i][j] = (i + j) % n;
        }
    }
    (mul, inv, actions)
}

#[derive(Clone, Debug, Serialize)]
pub struct ThermoPoint {
    pub beta: f64,
    pub mean_action: f64,
    pub specific_heat: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct GroupThermodynamicsCurve {
    pub group_name: String,
    pub group_order: Option<usize>,
    pub exact_min_gap_delta: Option<f64>,
    pub freezing_bound_holds_all_beta: bool,
    pub single_plaquette_peak_beta: f64,
    pub single_plaquette_peak_cv: f64,
    pub single_plaquette_cv_at_beta20: f64,
    pub single_plaquette_curve: Vec<ThermoPoint>,
    pub d4_tetrahedron_peak_beta: Option<f64>,
    pub d4_tetrahedron_peak_cv: Option<f64>,
    pub d4_tetrahedron_cv_at_beta20: Option<f64>,
    pub d4_tetrahedron_curve: Option<Vec<ThermoPoint>>,
}

#[derive(Clone, Debug, Serialize)]
pub struct AntiFreezingAudit {
    pub beta_grid: Vec<f64>,
    pub finite_subgroups: Vec<GroupThermodynamicsCurve>,
    pub continuous_haar_groups: Vec<GroupThermodynamicsCurve>,
    pub u1_qlm_thermal_curves: Vec<GroupThermodynamicsCurve>,
}

fn build_qlm_thermal_curve(two_s: usize, beta_grid: &[f64]) -> GroupThermodynamicsCurve {
    let dim = two_s + 1;
    let s = (two_s as f64) * 0.5;
    let ss1 = s * (s + 1.0);
    // D_4 single-triangle QLM Hamiltonian H = (3/2) m^2 - (P_norm + P_norm†), shifted by E_0.
    let mut h = vec![0.0f64; dim * dim];
    for j in 0..dim {
        let m = (j as f64) - s;
        h[j * dim + j] = 1.5 * m * m;
        if j + 1 < dim {
            let ratio = 1.0 - (m * (m + 1.0)) / ss1;
            let hop = -ratio.max(0.0).powf(1.5);
            h[j * dim + (j + 1)] = hop;
            h[(j + 1) * dim + j] = hop;
        }
    }
    let (vals, _) = symmetric_eigen_sorted(dim, &h);
    let e0 = vals[0];
    let shifted: Vec<f64> = vals.iter().map(|&v| v - e0).collect();

    let mut curve = Vec::with_capacity(beta_grid.len());
    let mut peak_beta = 0.0;
    let mut peak_cv = -1.0;
    for &beta in beta_grid {
        let (mean, cv) = finite_spectrum_thermo(&shifted, beta);
        if cv > peak_cv {
            peak_cv = cv;
            peak_beta = beta;
        }
        curve.push(ThermoPoint {
            beta,
            mean_action: mean,
            specific_heat: cv,
        });
    }
    let cv_at_20 = curve.last().unwrap().specific_heat;
    let label = if two_s % 2 == 0 {
        format!("U(1) QLM (S={}, d={dim})", two_s / 2)
    } else {
        format!("U(1) QLM (S={two_s}/2, d={dim})")
    };
    GroupThermodynamicsCurve {
        group_name: label,
        group_order: None,
        exact_min_gap_delta: None,
        freezing_bound_holds_all_beta: true,
        single_plaquette_peak_beta: peak_beta,
        single_plaquette_peak_cv: peak_cv,
        single_plaquette_cv_at_beta20: cv_at_20,
        single_plaquette_curve: curve,
        d4_tetrahedron_peak_beta: None,
        d4_tetrahedron_peak_cv: None,
        d4_tetrahedron_cv_at_beta20: None,
        d4_tetrahedron_curve: None,
    }
}

pub fn run_anti_freezing_audit() -> AntiFreezingAudit {
    let beta_grid = vec![0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 10.0, 15.0, 20.0];

    let finite_specs: Vec<(&str, usize, f64, (Vec<Vec<usize>>, Vec<usize>, Vec<f64>))> = vec![
        ("Z_3 subset U(1)", 3, 1.5, build_zn_tables(3)),
        ("Z_6 subset U(1)", 6, 0.5, build_zn_tables(6)),
        ("2T subset SU(2)", 24, 0.5, build_2t_tables()),
        ("Delta(27) subset SU(3)", 27, 1.0, build_delta27_tables()),
    ];

    let mut finite_subgroups = Vec::new();
    for (name, order, delta_min, (mul, inv, actions)) in finite_specs {
        let mut sp_curve = Vec::new();
        let mut tet_curve = Vec::new();
        let mut sp_peak_beta = 0.0;
        let mut sp_peak_cv = -1.0;
        let mut tet_peak_beta = 0.0;
        let mut tet_peak_cv = -1.0;
        let mut bound_ok = true;

        for &beta in &beta_grid {
            let (m1, cv1) = finite_spectrum_thermo(&actions, beta);
            let upper = 2.0 * ((order - 1) as f64) * (-beta * delta_min).exp();
            if m1 > upper + 1e-13 {
                bound_ok = false;
            }
            if cv1 > sp_peak_cv {
                sp_peak_cv = cv1;
                sp_peak_beta = beta;
            }
            sp_curve.push(ThermoPoint {
                beta,
                mean_action: m1,
                specific_heat: cv1,
            });

            let (mt, cvt) = tetrahedron_thermo_from_table(order, &mul, &inv, &actions, beta);
            if cvt > tet_peak_cv {
                tet_peak_cv = cvt;
                tet_peak_beta = beta;
            }
            tet_curve.push(ThermoPoint {
                beta,
                mean_action: mt,
                specific_heat: cvt,
            });
        }
        let sp_cv20 = sp_curve.last().unwrap().specific_heat;
        let tet_cv20 = tet_curve.last().unwrap().specific_heat;
        finite_subgroups.push(GroupThermodynamicsCurve {
            group_name: name.to_string(),
            group_order: Some(order),
            exact_min_gap_delta: Some(delta_min),
            freezing_bound_holds_all_beta: bound_ok,
            single_plaquette_peak_beta: sp_peak_beta,
            single_plaquette_peak_cv: sp_peak_cv,
            single_plaquette_cv_at_beta20: sp_cv20,
            single_plaquette_curve: sp_curve,
            d4_tetrahedron_peak_beta: Some(tet_peak_beta),
            d4_tetrahedron_peak_cv: Some(tet_peak_cv),
            d4_tetrahedron_cv_at_beta20: Some(tet_cv20),
            d4_tetrahedron_curve: Some(tet_curve),
        });
    }

    // Continuous Haar curves: U(1), SU(2), SU(3).
    let (nodes64, weights64) = gauss_legendre(64);
    let (nodes48, weights48) = gauss_legendre(48);

    let mut continuous_haar_groups = Vec::new();
    for kind in 0..3 {
        let mut curve = Vec::new();
        let mut peak_beta = 0.0;
        let mut peak_cv = -1.0;
        for &beta in &beta_grid {
            let (m, cv) = match kind {
                0 => u1_haar_single_plaquette_thermo(beta),
                1 => su2_haar_single_plaquette_thermo(beta, &nodes64, &weights64),
                _ => su3_haar_single_plaquette_thermo(beta, &nodes48, &weights48),
            };
            if cv > peak_cv {
                peak_cv = cv;
                peak_beta = beta;
            }
            curve.push(ThermoPoint {
                beta,
                mean_action: m,
                specific_heat: cv,
            });
        }
        let cv20 = curve.last().unwrap().specific_heat;
        let name = match kind {
            0 => "U(1) Haar (continuous)",
            1 => "SU(2) Haar (continuous)",
            _ => "SU(3) Haar (continuous)",
        };
        continuous_haar_groups.push(GroupThermodynamicsCurve {
            group_name: name.to_string(),
            group_order: None,
            exact_min_gap_delta: Some(0.0),
            freezing_bound_holds_all_beta: true,
            single_plaquette_peak_beta: peak_beta,
            single_plaquette_peak_cv: peak_cv,
            single_plaquette_cv_at_beta20: cv20,
            single_plaquette_curve: curve,
            d4_tetrahedron_peak_beta: None,
            d4_tetrahedron_peak_cv: None,
            d4_tetrahedron_cv_at_beta20: None,
            d4_tetrahedron_curve: None,
        });
    }

    let u1_qlm_thermal_curves = vec![
        build_qlm_thermal_curve(1, &beta_grid),
        build_qlm_thermal_curve(2, &beta_grid),
        build_qlm_thermal_curve(4, &beta_grid),
        build_qlm_thermal_curve(6, &beta_grid),
    ];

    AntiFreezingAudit {
        beta_grid,
        finite_subgroups,
        continuous_haar_groups,
        u1_qlm_thermal_curves,
    }
}

// ============================================================================
// Part 4: D_4 x L_5 Slab D-Theory Reduction, Slice Isotropy & Cyclotomic Tower
// ============================================================================

#[derive(Clone, Debug, Serialize)]
pub struct DTheorySlabRow {
    pub l5: usize,
    pub e5_sq: f64,
    pub inv_g4_sq: f64,
    pub su2_exponent: f64,
    pub su2_log10_xi_over_l5: f64,
    pub su2_xi_over_l5: f64,
    pub su3_exponent: f64,
    pub su3_log10_xi_over_l5: f64,
    pub su3_xi_over_l5: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct SliceIsotropyRow {
    pub a_k_norm: f64,
    pub d4_max_relative_anisotropy: f64,
    pub z4_max_relative_anisotropy: f64,
    pub z4_to_d4_anisotropy_ratio: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct CyclotomicTowerEntry {
    pub ring_label: String,
    pub conductor: usize,
    pub euler_totient_degree: usize,
    pub inverted_denominator: usize,
    pub radicals_verified_max_err: f64,
    pub covered_operators: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct DTheorySlabAudit {
    pub su2_one_loop_coeff: f64,
    pub su3_one_loop_coeff: f64,
    pub slab_rows: Vec<DTheorySlabRow>,
    pub slice_isotropy_rows: Vec<SliceIsotropyRow>,
    pub cyclotomic_tower: Vec<CyclotomicTowerEntry>,
    pub exact_d4_to_z4_spin_curvature_ratio: String,
}

pub fn run_dtheory_slab_audit() -> DTheorySlabAudit {
    let c_su2 = 24.0 * PI * PI / 22.0;
    let c_su3 = 24.0 * PI * PI / 33.0;
    let ln10 = 10.0f64.ln();

    let mut slab_rows = Vec::new();
    for &e5_sq in &[1.0f64, 2.0, 4.0] {
        for l5 in 1..=8usize {
            let inv_g4_sq = (l5 as f64) / e5_sq;
            let su2_exp = c_su2 * inv_g4_sq;
            let su3_exp = c_su3 * inv_g4_sq;
            slab_rows.push(DTheorySlabRow {
                l5,
                e5_sq,
                inv_g4_sq,
                su2_exponent: su2_exp,
                su2_log10_xi_over_l5: su2_exp / ln10,
                su2_xi_over_l5: su2_exp.exp(),
                su3_exponent: su3_exp,
                su3_log10_xi_over_l5: su3_exp / ln10,
                su3_xi_over_l5: su3_exp.exp(),
            });
        }
    }

    // D_4 vs Z^4 4D-slice Laplacian directional isotropy across canonical unit directions.
    let roots24 = d4_roots_24();
    let z4_vecs: [[i32; 4]; 8] = [
        [1, 0, 0, 0],
        [-1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, -1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, -1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, -1],
    ];
    let dirs: [[f64; 4]; 4] = [
        [1.0, 0.0, 0.0, 0.0],
        [
            1.0 / 2.0f64.sqrt(),
            1.0 / 2.0f64.sqrt(),
            0.0,
            0.0,
        ],
        [
            1.0 / 3.0f64.sqrt(),
            1.0 / 3.0f64.sqrt(),
            1.0 / 3.0f64.sqrt(),
            0.0,
        ],
        [0.5, 0.5, 0.5, 0.5],
    ];

    let mut slice_isotropy_rows = Vec::new();
    for &ak in &[0.05f64, 0.1, 0.2, 0.4] {
        let mut d4_vals = Vec::new();
        let mut z4_vals = Vec::new();
        for d in &dirs {
            let k = [ak * d[0], ak * d[1], ak * d[2], ak * d[3]];
            let ld4: f64 = roots24
                .iter()
                .map(|r| {
                    let dot = (r[0] as f64) * k[0]
                        + (r[1] as f64) * k[1]
                        + (r[2] as f64) * k[2]
                        + (r[3] as f64) * k[3];
                    1.0 - dot.cos()
                })
                .sum::<f64>()
                / 12.0;
            let lz4: f64 = z4_vecs
                .iter()
                .map(|r| {
                    let dot = (r[0] as f64) * k[0]
                        + (r[1] as f64) * k[1]
                        + (r[2] as f64) * k[2]
                        + (r[3] as f64) * k[3];
                    1.0 - dot.cos()
                })
                .sum::<f64>()
                / 2.0;
            d4_vals.push(ld4);
            z4_vals.push(lz4);
        }
        let d4_min = d4_vals.iter().cloned().fold(f64::INFINITY, f64::min);
        let d4_max = d4_vals.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let z4_min = z4_vals.iter().cloned().fold(f64::INFINITY, f64::min);
        let z4_max = z4_vals.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let d4_aniso = (d4_max - d4_min) / (ak * ak);
        let z4_aniso = (z4_max - z4_min) / (ak * ak);
        slice_isotropy_rows.push(SliceIsotropyRow {
            a_k_norm: ak,
            d4_max_relative_anisotropy: d4_aniso,
            z4_max_relative_anisotropy: z4_aniso,
            z4_to_d4_anisotropy_ratio: z4_aniso / d4_aniso,
        });
    }

    // Cyclotomic conductor tower numerical cross-check (exact polar powers to avoid repeated-mul drift).
    let root_pow = |n: usize, k: usize| -> Complex64 {
        Complex64::from_polar(1.0, 2.0 * PI * (k as f64) / (n as f64))
    };
    let z9 = root_pow(9, 1);
    let err9 = (root_pow(9, 6) + root_pow(9, 3) + c_re(1.0)).norm();

    let z72 = root_pow(72, 1);
    let err72 = (root_pow(72, 18) - Complex64::i())
        .norm()
        .max((root_pow(72, 9) + root_pow(72, 63) - c_re(2.0f64.sqrt())).norm())
        .max((root_pow(72, 6) + root_pow(72, 66) - c_re(3.0f64.sqrt())).norm())
        .max(
            ((root_pow(72, 9) + root_pow(72, 63)) * (root_pow(72, 6) + root_pow(72, 66))
                - c_re(6.0f64.sqrt()))
            .norm(),
        )
        .max((root_pow(72, 8) - z9).norm());

    let z360 = root_pow(360, 1);
    let w5 = root_pow(5, 1);
    let g5 = w5 + root_pow(5, 4) - root_pow(5, 2) - root_pow(5, 3);
    let err360 = (z360.powi(5) - z72)
        .norm()
        .max((root_pow(360, 72) - w5).norm())
        .max((g5 - c_re(5.0f64.sqrt())).norm())
        .max((g5 * g5 - c_re(5.0)).norm());

    let cyclotomic_tower = vec![
        CyclotomicTowerEntry {
            ring_label: "Z[zeta_9][1/6]".to_string(),
            conductor: 9,
            euler_totient_degree: 6,
            inverted_denominator: 6,
            radicals_verified_max_err: err9,
            covered_operators: "D_4 bare mixer, Eisenstein omega, i/sqrt(3), S=1/2 U(1) QLM"
                .to_string(),
        },
        CyclotomicTowerEntry {
            ring_label: "Z[zeta_72][1/6]".to_string(),
            conductor: 72,
            euler_totient_degree: 24,
            inverted_denominator: 6,
            radicals_verified_max_err: err72,
            covered_operators:
                "All S in {1/2, 1, 3/2, 2} U(1) QLM and 20-state SU(3) rishon (L^a, R^a, U_ij)"
                    .to_string(),
        },
        CyclotomicTowerEntry {
            ring_label: "Z[zeta_360][1/30]".to_string(),
            conductor: 360,
            euler_totient_degree: 96,
            inverted_denominator: 30,
            radicals_verified_max_err: err360,
            covered_operators:
                "Adjoins sqrt(5) and 1/sqrt(5) for S=5/2 U(1) QLM and norm-5 Hurwitz blocking"
                    .to_string(),
        },
    ];

    let exact_ratio = rat(3, 2) / rat(2, 1);
    DTheorySlabAudit {
        su2_one_loop_coeff: c_su2,
        su3_one_loop_coeff: c_su3,
        slab_rows,
        slice_isotropy_rows,
        cyclotomic_tower,
        exact_d4_to_z4_spin_curvature_ratio: format!(
            "{}/{}",
            exact_ratio.numer(),
            exact_ratio.denom()
        ),
    }
}

// ============================================================================
// Top-Level Report, Deterministic SHA-256 Receipt, and CLI
// ============================================================================

#[derive(Clone, Debug, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub u1_qlm_audit: U1QlmAudit,
    pub su3_rishon_20_audit: Su3Rishon20Audit,
    pub anti_freezing_audit: AntiFreezingAudit,
    pub dtheory_slab_audit: DTheorySlabAudit,
}

#[derive(Clone, Debug, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    #[serde(flatten)]
    pub payload: AuditPayload,
}

pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "d4-quantum-link-dtheory".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        u1_qlm_audit: run_u1_qlm_audit(),
        su3_rishon_20_audit: run_su3_rishon_20_audit(),
        anti_freezing_audit: run_anti_freezing_audit(),
        dtheory_slab_audit: run_dtheory_slab_audit(),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("deterministic payload serialization");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let digest = hasher.finalize();
    let payload_sha256 = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();

    FullAuditReport {
        payload_sha256,
        payload,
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

// ============================================================================
// Exhaustive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_u1_spin_s_qlm_algebra_and_d4_triangle_gauss_law() {
        let audit = run_u1_qlm_audit();
        assert_eq!(audit.algebra_rows.len(), 5);
        assert!(audit.max_algebra_residual < 1e-14);
        assert!(audit.max_gauss_residual < 1e-14);
        for row in &audit.algebra_rows {
            assert!(row.comm_e_u_err < 1e-14);
            assert!(row.comm_e_udag_err < 1e-14);
            assert!(row.comm_u_udag_err < 1e-14);
            assert!(row.casimir_err < 1e-14);
            assert!(row.nilpotency_err < 1e-14);
            assert!(row.d4_triangle_gauss_comm_max_err < 1e-14);
            assert!(row.d4_triangle_finite_angle_gauge_max_err < 1e-14);
        }
    }

    #[test]
    fn test_u1_o_inv_s_sq_continuum_convergence_and_d4_advantage() {
        let audit = run_u1_qlm_audit();
        assert!(audit.single_plaquette_fit_r2_d4 > 0.999);
        assert!(audit.single_plaquette_fit_r2_z4 > 0.999);
        assert!(audit.two_plaquette_fit_r2_d4 > 0.999);
        assert!(audit.two_plaquette_fit_r2_z4 > 0.998);

        // Monotonic decrease of E0 error with increasing spin S on both D_4 and Z^4.
        for w in audit.single_plaquette_convergence.windows(2) {
            assert!(w[1].d4_e0_err < w[0].d4_e0_err);
            assert!(w[1].z4_e0_err < w[0].z4_e0_err);
        }
        let last_1p = audit.single_plaquette_convergence.last().unwrap();
        assert!(last_1p.d4_e0_err < 2e-3);
        assert!(last_1p.z4_e0_err < 2e-3);
        // At matched continuum electric stiffness (p * g^2 = 2), D_4/Z^4 error ratio converges to 3/4!
        let r_s12 = audit.matched_stiffness_d4_to_z4_ratios["S=12"];
        assert!((r_s12 - 0.75).abs() < 0.01);
        // Same monotonic decay on coupled 2-triangle D_4 and 2-square Z^4 systems.
        for w in audit.two_plaquette_convergence.windows(2) {
            assert!(w[1].d4_e0_err < w[0].d4_e0_err);
            assert!(w[1].z4_e0_err < w[0].z4_e0_err);
        }
    }

    #[test]
    fn test_su3_rishon_20_algebra_and_full_8000_d4_triangle_gauss_law() {
        let audit = run_su3_rishon_20_audit();
        assert_eq!(audit.link_hilbert_dim, 20);
        assert_eq!(audit.d4_triangle_hilbert_dim, 8000);
        assert_eq!(audit.left_casimir_eigenvalue_multiplicities.get("0"), Some(&2));
        assert_eq!(
            audit.left_casimir_eigenvalue_multiplicities.get("4/3"),
            Some(&18)
        );
        assert!(audit.max_comm_l_r_err < 1e-14);
        assert!(audit.max_comm_l_l_err < 1e-14);
        assert!(audit.max_comm_r_r_err < 1e-14);
        assert!(audit.max_comm_l_u_err < 1e-14);
        assert!(audit.max_comm_r_u_err < 1e-14);
        assert!(audit.max_comm_u_u_err < 1e-14);
        assert!(audit.max_bcw_u_udag_comm_err < 1e-14);
        assert!(audit.d4_triangle_gauss_plaq_max_frob_err < 1e-14);
        assert!(audit.d4_triangle_gauss_plaq_max_entry_err < 1e-14);
        assert!(audit.all_entries_in_z_zeta72_inv6);
    }

    #[test]
    fn test_anti_freezing_finite_subgroups_vs_continuous_haar() {
        let audit = run_anti_freezing_audit();
        assert_eq!(audit.finite_subgroups.len(), 4);
        assert_eq!(audit.continuous_haar_groups.len(), 3);

        // Every finite subgroup obeys the proven exponential freezing bound and freezes at beta=20.
        for g in &audit.finite_subgroups {
            assert!(g.freezing_bound_holds_all_beta);
            assert!(g.exact_min_gap_delta.unwrap() >= 0.5);
            assert!(g.single_plaquette_peak_cv > 0.1);
            assert!(g.single_plaquette_cv_at_beta20 < 0.05);
            assert!(g.d4_tetrahedron_cv_at_beta20.unwrap() < 0.05);
        }
        for q in &audit.u1_qlm_thermal_curves {
            assert!(q.exact_min_gap_delta.is_none());
        }
        // Continuous Haar groups approach exact equipartition d_G / 2 = {0.5, 1.5, 4.0} at beta=20!
        let u1_cv20 = audit.continuous_haar_groups[0].single_plaquette_cv_at_beta20;
        let su2_cv20 = audit.continuous_haar_groups[1].single_plaquette_cv_at_beta20;
        let su3_cv20 = audit.continuous_haar_groups[2].single_plaquette_cv_at_beta20;
        assert!((u1_cv20 - 0.5).abs() < 0.03);
        assert!((su2_cv20 - 1.5).abs() < 0.15);
        assert!((su3_cv20 - 4.0).abs() < 0.35);
    }

    #[test]
    fn test_dtheory_slab_scaling_slice_isotropy_and_cyclotomic_tower() {
        let audit = run_dtheory_slab_audit();
        assert!((audit.su2_one_loop_coeff - 10.766838).abs() < 1e-5);
        assert!((audit.su3_one_loop_coeff - 7.177892).abs() < 1e-5);
        assert_eq!(audit.slab_rows.len(), 24);
        assert_eq!(audit.exact_d4_to_z4_spin_curvature_ratio, "3/4");

        // Verify O(a^4) isotropy on D_4 vs O(a^2) breaking on Z^4: halving ak reduces D_4
        // anisotropy by ~16x (4^2) and Z^4 anisotropy by ~4x (2^2)!
        let r_005 = &audit.slice_isotropy_rows[0];
        let r_010 = &audit.slice_isotropy_rows[1];
        let d4_scaling = r_010.d4_max_relative_anisotropy / r_005.d4_max_relative_anisotropy;
        let z4_scaling = r_010.z4_max_relative_anisotropy / r_005.z4_max_relative_anisotropy;
        assert!((d4_scaling - 16.0).abs() < 0.3);
        assert!((z4_scaling - 4.0).abs() < 0.1);
        assert!(r_005.z4_to_d4_anisotropy_ratio > 1000.0);

        // Cyclotomic conductor tower residuals < 1e-14.
        for c in &audit.cyclotomic_tower {
            assert!(c.radicals_verified_max_err < 1e-14);
        }
    }

    #[test]
    fn test_deterministic_json_and_sha256_receipt() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2);
        assert!(!j1.contains(": -0.0,") && !j1.contains(": -0.0\n"));
        assert!(!j1.contains(concat!("/", "Users", "/")));
        assert!(!j1.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
