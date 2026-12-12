#![forbid(unsafe_code)]
#![deny(warnings)]

//! Curved-space 4D conformal `D_4` heat-kernel, overlap/Wilson-Dirac Lichnerowicz sign audit,
//! exact Sakharov-Kabat Standard Model spin-sum table, and local vs nonlocal 3-body
//! modular-Hamiltonian weight audit.

use base::cli::RunArgs;
use base::d4::d4_roots_24;
use base::json::to_pretty_json_deterministic;
use base::linalg::symmetric_eigen_sorted;
use clap::Parser;
use faer::{Mat, Side};
use nalgebra::DMatrix;
use num_complex::Complex64;
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;

type C64 = Complex64;
const C0: C64 = C64::new(0.0, 0.0);
const C1: C64 = C64::new(1.0, 0.0);
const CI: C64 = C64::new(0.0, 1.0);

/// Hermitian complex eigendecomposition `(eigenvalues_ascending, eigenvectors_row_major)`.
/// Column `k` of `vecs` (`vecs[r * n + k]`) is the normalized eigenvector for `vals[k]`.
fn hermitian_eigen_sorted(n: usize, row_major: &[C64]) -> (Vec<f64>, Vec<C64>) {
    assert_eq!(row_major.len(), n * n, "expected n*n row-major matrix");
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    let a = Mat::from_fn(n, n, |r, c| {
        let v = 0.5 * (row_major[r * n + c] + row_major[c * n + r].conj());
        faer::complex_native::c64::new(v.re, v.im)
    });
    let eig = a.selfadjoint_eigendecomposition(Side::Lower);
    let s = eig.s().column_vector();
    let u = eig.u();

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| s[i].re.total_cmp(&s[j].re));

    let mut vals = Vec::with_capacity(n);
    let mut vecs = vec![C0; n * n];
    for (col_out, &col_in) in order.iter().enumerate() {
        vals.push(s[col_in].re);
        for r in 0..n {
            let entry = u[(r, col_in)];
            vecs[r * n + col_out] = C64::new(entry.re, entry.im);
        }
    }
    (vals, vecs)
}

/// Exact Euclidean chiral-basis gamma matrices `{gamma_mu, gamma_nu} = 2 delta_{mu nu}`
/// and `gamma_5 = gamma_0 gamma_1 gamma_2 gamma_3 = diag(-1, -1, +1, +1)`.
fn euclidean_gammas() -> [[[C64; 4]; 4]; 5] {
    let mut g = [[[C0; 4]; 4]; 5];
    // gamma_0 = [[0, I], [I, 0]]
    g[0][0][2] = C1;
    g[0][1][3] = C1;
    g[0][2][0] = C1;
    g[0][3][1] = C1;

    // gamma_1 = [[0, -i sigma_1], [i sigma_1, 0]]
    g[1][0][3] = -CI;
    g[1][1][2] = -CI;
    g[1][2][1] = CI;
    g[1][3][0] = CI;

    // gamma_2 = [[0, -i sigma_2], [i sigma_2, 0]], sigma_2 = [[0, -i], [i, 0]]
    // -i sigma_2 = [[0, -1], [1, 0]], +i sigma_2 = [[0, 1], [-1, 0]]
    g[2][0][3] = -C1;
    g[2][1][2] = C1;
    g[2][2][1] = C1;
    g[2][3][0] = -C1;

    // gamma_3 = [[0, -i sigma_3], [i sigma_3, 0]]
    g[3][0][2] = -CI;
    g[3][1][3] = CI;
    g[3][2][0] = CI;
    g[3][3][1] = -CI;

    // gamma_5 = gamma_0 gamma_1 gamma_2 gamma_3 = diag(-1, -1, 1, 1)
    g[4][0][0] = -C1;
    g[4][1][1] = -C1;
    g[4][2][2] = C1;
    g[4][3][3] = C1;
    g
}

#[derive(Debug, Clone, Serialize)]
pub struct TransverseOrbit {
    pub n1: usize,
    pub n2: usize,
    pub n3: usize,
    pub weight: f64,
    pub cos_k: [f64; 3],
    pub sin_k: [f64; 3],
    pub a_intra: f64,
    pub b_inter: f64,
}

/// Symmetry-reduced transverse momentum orbits on the 3-torus of size `l_perp`
/// for the 4D `D_4` lattice (`N = l_0 * l_perp^3 / 2` sites).
/// Every `(n1, n2, n3) in {0..l_perp-1}^3` is grouped into `S_3 x Z_2^3` orbits and
/// weighted by `multiplicity / 2.0` (exact `D_4` half-Brillouin-zone quotient).
fn d4_transverse_orbits(l_perp: usize) -> Vec<TransverseOrbit> {
    assert!(l_perp >= 4 && l_perp % 2 == 0, "l_perp must be even and >= 4");
    let mut counts: BTreeMap<[usize; 3], usize> = BTreeMap::new();
    for n1 in 0..l_perp {
        let m1 = n1.min(l_perp - n1);
        for n2 in 0..l_perp {
            let m2 = n2.min(l_perp - n2);
            for n3 in 0..l_perp {
                let m3 = n3.min(l_perp - n3);
                let mut key = [m1, m2, m3];
                key.sort_unstable();
                *counts.entry(key).or_insert(0) += 1;
            }
        }
    }
    let two_pi_over_l = 2.0 * PI / (l_perp as f64);
    counts
        .into_iter()
        .map(|([m1, m2, m3], mult)| {
            let k1 = two_pi_over_l * (m1 as f64);
            let k2 = two_pi_over_l * (m2 as f64);
            let k3 = two_pi_over_l * (m3 as f64);
            let c1 = k1.cos();
            let c2 = k2.cos();
            let c3 = k3.cos();
            let s1 = k1.sin();
            let s2 = k2.sin();
            let s3 = k3.sin();
            let a_intra = 4.0 * (c1 * c2 + c1 * c3 + c2 * c3);
            let b_inter = 2.0 * (c1 + c2 + c3);
            TransverseOrbit {
                n1: m1,
                n2: m2,
                n3: m3,
                weight: 0.5 * (mult as f64),
                cos_k: [c1, c2, c3],
                sin_k: [s1, s2, s3],
                a_intra,
                b_inter,
            }
        })
        .collect()
}

/// Conformal metric factor `u(x_0) = c * (1 + eps * cos(2 pi x_0 / l_0))`
/// normalized so `(1 / l_0) * sum_{x_0} u(x_0)^4 = 1.0` (exact 4D volume preservation).
/// Returns `(u, r_discrete, integrated_r_per_transverse_site)`.
fn conformal_profile_1d(l_0: usize, eps: f64) -> (Vec<f64>, Vec<f64>, f64) {
    assert!(l_0 >= 4 && l_0 % 2 == 0);
    let raw: Vec<f64> = (0..l_0)
        .map(|x| 1.0 + eps * (2.0 * PI * (x as f64) / (l_0 as f64)).cos())
        .collect();
    let mean_u4 = raw.iter().map(|v| v.powi(4)).sum::<f64>() / (l_0 as f64);
    let scale = mean_u4.powf(-0.25);
    let u: Vec<f64> = raw.into_iter().map(|v| v * scale).collect();
    let mut r_disc = vec![0.0f64; l_0];
    let mut int_r = 0.0f64;
    for x in 0..l_0 {
        let xp = (x + 1) % l_0;
        let xm = (x + l_0 - 1) % l_0;
        let lap_u = 2.0 * u[x] - u[xp] - u[xm];
        r_disc[x] = 6.0 * lap_u / u[x].powi(3);
        int_r += u[x].powi(4) * r_disc[x];
    }
    (u, r_disc, int_r)
}

/// Builds the exact `l_0 x l_0` real symmetric scalar block `H_xi(k_perp)` on the curved
/// 4D `D_4` complex with conformal factor `u(x_0)` and nonminimal coupling `xi`:
/// `H_0 = U^{-1} Delta_{D4} U^{-1} - (1/6) diag(R_disc)` and `H_xi = H_0 + xi diag(R_disc)`.
fn build_curved_d4_scalar_block(
    l_0: usize,
    orbit: &TransverseOrbit,
    u: &[f64],
    r_disc: &[f64],
    xi: f64,
) -> Vec<f64> {
    let mut m = vec![0.0f64; l_0 * l_0];
    let diag_flat = (24.0 - orbit.a_intra) / 6.0;
    let off_flat = -orbit.b_inter / 6.0;
    let xi_shift = xi - (1.0 / 6.0);
    for x in 0..l_0 {
        let xp = (x + 1) % l_0;
        let xm = (x + l_0 - 1) % l_0;
        let inv_u_x = 1.0 / u[x];
        m[x * l_0 + x] = diag_flat * inv_u_x * inv_u_x + xi_shift * r_disc[x];
        m[x * l_0 + xp] += off_flat * inv_u_x / u[xp];
        m[x * l_0 + xm] += off_flat * inv_u_x / u[xm];
    }
    m
}

/// Exact discrete scalar heat trace `Tr(e^{-t H_xi})` on the 4D `D_4` conformal complex.
fn scalar_heat_trace_d4(
    l_0: usize,
    orbits: &[TransverseOrbit],
    u: &[f64],
    r_disc: &[f64],
    xi: f64,
    t_values: &[f64],
) -> Vec<f64> {
    let partials: Vec<Vec<f64>> = orbits
        .par_iter()
        .map(|orb| {
            let block = build_curved_d4_scalar_block(l_0, orb, u, r_disc, xi);
            let (eigs, _) = symmetric_eigen_sorted(l_0, &block);
            t_values
                .iter()
                .map(|&t| orb.weight * eigs.iter().map(|&lam| (-t * lam).exp()).sum::<f64>())
                .collect()
        })
        .collect();
    let mut totals = vec![0.0f64; t_values.len()];
    for p in partials {
        for (idx, val) in p.into_iter().enumerate() {
            totals[idx] += val;
        }
    }
    totals
}

/// Exact local-metric flat `D_4` heat trace `(1 / l_0) sum_{x_0} Tr(exp(-(t / u(x_0)^2) Delta_{D4}))`.
/// At `u = 1` (flat space) this equals `Tr(exp(-t Delta_{D4}))` identically; for smooth conformal
/// `u(x_0)`, subtracting it cancels all `R = 0` local lattice-dispersion `O(u^{2k} / t^k)` terms
/// without using `xi`, `1/6`, or `R_discrete`.
fn local_flat_scalar_heat_trace_d4(
    l_0: usize,
    orbits: &[TransverseOrbit],
    u: &[f64],
    t: f64,
) -> f64 {
    let u_flat = vec![1.0f64; l_0];
    let r_zero = vec![0.0f64; l_0];
    let inv_l0 = 1.0 / (l_0 as f64);
    orbits
        .par_iter()
        .map(|orb| {
            let block = build_curved_d4_scalar_block(l_0, orb, &u_flat, &r_zero, 0.0);
            let (eigs, _) = symmetric_eigen_sorted(l_0, &block);
            let mut sum = 0.0f64;
            for &ux in u {
                let t_loc = t / (ux * ux);
                let tr_loc: f64 = eigs.iter().map(|&lam| (-t_loc * lam).exp()).sum();
                sum += tr_loc;
            }
            orb.weight * inv_l0 * sum
        })
        .sum()
}

#[derive(Debug, Clone, Serialize)]
pub struct ScalarXiRow {
    pub xi: f64,
    pub exact_continuum_coeff: f64,
    pub raw_delta_heat_trace: f64,
    pub local_flat_subtracted_delta_trace: f64,
    pub extracted_a1_over_int_r: f64,
    pub sign_class: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ScalarProperTimeRow {
    pub l_0: usize,
    pub t: f64,
    pub t_omega_sq: f64,
    pub lattice_weyl_ratio: f64,
    pub a1_over_int_r_xi0: f64,
    pub a1_over_int_r_xi_conf: f64,
    pub a1_over_int_r_xi_half: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct S4SpectralCheckRow {
    pub xi: f64,
    pub exact_continuum_coeff: f64,
    pub s4_extracted_a1_over_r: f64,
    pub abs_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FlatQuotientShiftRow {
    pub epsilon_r: f64,
    pub constant_shift_parameter: f64,
    pub scalar_xi0_delta_trace: f64,
    pub scalar_xi_conf_delta_trace: f64,
    pub scalar_xi_half_delta_trace: f64,
    pub lichnerowicz_dirac_delta_trace: f64,
    pub fermionic_neff_sign: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ScalarCurvatureAudit {
    pub l_0: usize,
    pub l_perp: usize,
    pub total_d4_sites: usize,
    pub curvature_eps: f64,
    pub probe_proper_time_t: f64,
    pub probe_t_omega_sq: f64,
    pub probe_small_t: f64,
    pub probe_small_t_omega_sq: f64,
    pub integrated_scalar_curvature: f64,
    pub flat_control_max_abs_diff: f64,
    pub d4_conformal_xi_scan: Vec<ScalarXiRow>,
    pub d4_conformal_small_t_xi_scan: Vec<ScalarXiRow>,
    pub d4_proper_time_convergence: Vec<ScalarProperTimeRow>,
    pub s4_exact_spectral_check: Vec<S4SpectralCheckRow>,
    pub flat_quotient_49site_shift_check: Vec<FlatQuotientShiftRow>,
}

/// Exact `S^4` spectral cross-check: eigenvalues `lam_l = l(l + 3) / r^2` with
/// degeneracy `d_l = (2l + 3)(l + 2)(l + 1)/6`, zero `1/6` ever entered into `Delta_{S^4}`.
fn s4_spectral_check(xi_values: &[f64]) -> Vec<S4SpectralCheckRow> {
    let radius = 10.0f64;
    let r_scalar = 12.0 / (radius * radius);
    let vol_s4 = (8.0 / 3.0) * PI * PI * radius.powi(4);
    let t = 0.08f64; // tau = t / r^2 = 8e-4 << 1
    let weyl_prefactor = (4.0 * PI * t).powi(2) / vol_s4;
    let l_max = 360usize;

    xi_values
        .iter()
        .map(|&xi| {
            let mut tr = 0.0f64;
            for l in 0..=l_max {
                let lf = l as f64;
                let deg = (2.0 * lf + 3.0) * (lf + 2.0) * (lf + 1.0) / 6.0;
                let lam = lf * (lf + 3.0) / (radius * radius) + xi * r_scalar;
                let term = deg * (-t * lam).exp();
                tr += term;
            }
            let ratio = weyl_prefactor * tr;
            let a1_over_r = (ratio - 1.0) / (t * r_scalar);
            let exact = 1.0 / 6.0 - xi;
            S4SpectralCheckRow {
                xi,
                exact_continuum_coeff: exact,
                s4_extracted_a1_over_r: a1_over_r,
                abs_error: (a1_over_r - exact).abs(),
            }
        })
        .collect()
}

/// Flat-quotient constant-shift sanity check on the exact 49-site 24-regular quotient
/// `D_4 / M_{q_7} D_4` (with `q_7 = 1 + i + j + 2k`, norm `7`, `det(L_{q_7}) = 49`, preserving
/// `D_4` parity and keeping all 24 roots distinct).
///
/// NOTE: This routine is a flat-torus eigenvalue constant-shift sanity check (uniformly shifting
/// the flat quotient Laplacian eigenvalues by continuum Seeley-DeWitt constants `-(1/6) eps_r`,
/// `0`, `+(1/3) eps_r`, and `+(1/12) eps_r`); it is NOT a curved Regge deficit complex.
fn flat_quotient_49site_constant_shift_check() -> Vec<FlatQuotientShiftRow> {
    // Left multiplication matrix for q_7 = 1 + i + j + 2k on H = R^4:
    // q_7 * 1 = (1, 1, 1, 2)
    // q_7 * i = (-1, 1, 2, -1)
    // q_7 * j = (-1, -2, 1, 1)
    // q_7 * k = (-2, 1, -1, 1)
    // Since q_7 * q_7bar = 7, M^{-1} = (1/7) M^T.
    // Two D_4 vectors x, y are congruent mod M_{q_7} D_4 iff M^T (x - y) in 7 D_4.
    let m_t: [[i32; 4]; 4] = [
        [1, 1, 1, 2],
        [-1, 1, 2, -1],
        [-1, -2, 1, 1],
        [-2, 1, -1, 1],
    ];
    let project_mod7 = |v: [i32; 4]| -> [i32; 4] {
        let mut out = [0i32; 4];
        for r in 0..4 {
            let mut s = 0i32;
            for c in 0..4 {
                s += m_t[r][c] * v[c];
            }
            out[r] = s.rem_euclid(7);
        }
        out
    };

    // Enumerate the 49 distinct cosets of D_4 / M_{q_7} D_4.
    let mut coset_index: BTreeMap<[i32; 4], usize> = BTreeMap::new();
    let mut reps: Vec<[i32; 4]> = Vec::with_capacity(49);
    for a in -3i32..=3i32 {
        for b in -3i32..=3i32 {
            for c in -3i32..=3i32 {
                for d in -3i32..=3i32 {
                    if (a + b + c + d).rem_euclid(2) != 0 {
                        continue;
                    }
                    let v = [a, b, c, d];
                    let key = project_mod7(v);
                    if !coset_index.contains_key(&key) {
                        let id = reps.len();
                        coset_index.insert(key, id);
                        reps.push(v);
                    }
                }
            }
        }
    }
    assert_eq!(reps.len(), 49, "D_4 / M_(q_7) D_4 must have exactly 49 sites");

    let roots = d4_roots_24();
    let n = 49usize;
    let mut lap = vec![0.0f64; n * n];
    for i in 0..n {
        lap[i * n + i] = 24.0 / 6.0;
        let v = reps[i];
        let mut deg_check = 0usize;
        for r in &roots {
            let nb = [v[0] + r[0], v[1] + r[1], v[2] + r[2], v[3] + r[3]];
            let j = *coset_index
                .get(&project_mod7(nb))
                .expect("neighbor must lie in D_4 coset table");
            assert_ne!(i, j, "no self-loops on D_4 / M_(q_7) D_4");
            lap[i * n + j] -= 1.0 / 6.0;
            deg_check += 1;
        }
        assert_eq!(deg_check, 24);
    }

    let (lap_eigs, _) = symmetric_eigen_sorted(n, &lap);
    let t = 0.75f64;
    let base_tr: f64 = lap_eigs.iter().map(|&lam| (-t * lam).exp()).sum();

    let eps_list = [-0.10, -0.05, 0.0, 0.05, 0.10];
    eps_list
        .into_iter()
        .map(|eps_r| {
            // Uniform constant-shift sanity check on the flat 49-site quotient spectrum:
            // shift flat eigenvalues by continuum Seeley-DeWitt constants -(1/6) eps_r, 0,
            // +(1/3) eps_r for scalars and +(1/12) eps_r per spinor component for Dirac.
            let tr_xi0: f64 = lap_eigs
                .iter()
                .map(|&lam| (-t * (lam - (1.0 / 6.0) * eps_r)).exp())
                .sum();
            let tr_xiconf: f64 = lap_eigs.iter().map(|&lam| (-t * lam).exp()).sum();
            let tr_xihalf: f64 = lap_eigs
                .iter()
                .map(|&lam| (-t * (lam + (1.0 / 3.0) * eps_r)).exp())
                .sum();
            let tr_dirac: f64 = 4.0
                * lap_eigs
                    .iter()
                    .map(|&lam| (-t * (lam + (1.0 / 12.0) * eps_r)).exp())
                    .sum::<f64>();
            let base_dirac = 4.0 * base_tr;
            let delta_dirac = tr_dirac - base_dirac;
            // With Grassmann minus sign, attractive induced gravity has (-delta_dirac) * eps_r > 0.
            let fermionic_sign = if eps_r == 0.0 {
                "zero_flat_control"
            } else if (-delta_dirac) * eps_r > 0.0 {
                "attractive"
            } else {
                "repulsive"
            };
            FlatQuotientShiftRow {
                epsilon_r: eps_r,
                constant_shift_parameter: eps_r,
                scalar_xi0_delta_trace: tr_xi0 - base_tr,
                scalar_xi_conf_delta_trace: tr_xiconf - base_tr,
                scalar_xi_half_delta_trace: tr_xihalf - base_tr,
                lichnerowicz_dirac_delta_trace: delta_dirac,
                fermionic_neff_sign: fermionic_sign.to_string(),
            }
        })
        .collect()
}

fn run_scalar_curvature_audit(is_smoke: bool) -> ScalarCurvatureAudit {
    let (l_0, l_perp) = if is_smoke { (16, 16) } else { (20, 20) };
    let total_sites = l_0 * l_perp * l_perp * l_perp / 2;
    let orbits = d4_transverse_orbits(l_perp);
    let eps = 0.10;
    let omega = 2.0 * PI / (l_0 as f64);
    let omega_sq = omega * omega;
    let t_grid = [0.50f64, 0.75, 1.50, 3.50];
    let probe_small_t = 0.75;
    let probe_t = 3.50;
    let (u_flat, r_flat, _) = conformal_profile_1d(l_0, 0.0);
    let (u_curv, r_curv, int_r_per_perp) = conformal_profile_1d(l_0, eps);
    let total_perp_weight: f64 = orbits.iter().map(|o| o.weight).sum();
    // D_4 is an index-2 sublattice of Z^4, so each D_4 site carries Euclidean 4-volume 2.
    let integrated_r = 2.0 * int_r_per_perp * total_perp_weight;

    let flat_trs = scalar_heat_trace_d4(l_0, &orbits, &u_flat, &r_flat, 0.0, &t_grid);
    let flat_tr_conf =
        scalar_heat_trace_d4(l_0, &orbits, &u_flat, &r_flat, 1.0 / 6.0, &[probe_t])[0];
    let flat_control_max_abs_diff = (flat_trs[3] - flat_tr_conf).abs();
    let local_flat_trs: Vec<f64> = t_grid
        .iter()
        .map(|&t| local_flat_scalar_heat_trace_d4(l_0, &orbits, &u_curv, t))
        .collect();

    let xi_values = [0.0, 1.0 / 12.0, 1.0 / 6.0, 0.25, 1.0 / 3.0, 0.5];
    let curv_by_xi: Vec<Vec<f64>> = xi_values
        .iter()
        .map(|&xi| scalar_heat_trace_d4(l_0, &orbits, &u_curv, &r_curv, xi, &t_grid))
        .collect();

    let build_scan_at = |t_idx: usize| -> Vec<ScalarXiRow> {
        let t_val = t_grid[t_idx];
        let weyl_norm = (4.0 * PI * t_val).powi(2);
        xi_values
            .iter()
            .enumerate()
            .map(|(xi_idx, &xi)| {
                let curv_tr = curv_by_xi[xi_idx][t_idx];
                let raw_delta = curv_tr - flat_trs[t_idx];
                let sub_delta = curv_tr - local_flat_trs[t_idx];
                let extracted = weyl_norm * sub_delta / (t_val * integrated_r);
                let exact = 1.0 / 6.0 - xi;
                let sign_class = if (xi - 1.0 / 6.0).abs() < 1e-12 {
                    "conformal_zero_crossing"
                } else if extracted > 0.0 {
                    "attractive"
                } else {
                    "repulsive"
                };
                ScalarXiRow {
                    xi,
                    exact_continuum_coeff: exact,
                    raw_delta_heat_trace: raw_delta,
                    local_flat_subtracted_delta_trace: sub_delta,
                    extracted_a1_over_int_r: extracted,
                    sign_class: sign_class.to_string(),
                }
            })
            .collect()
    };

    let d4_conformal_small_t_xi_scan = build_scan_at(1); // t = 0.75
    let d4_conformal_xi_scan = build_scan_at(3); // t = 3.50

    let mut d4_proper_time_convergence: Vec<ScalarProperTimeRow> = t_grid
        .iter()
        .enumerate()
        .map(|(t_idx, &t_val)| {
            let weyl_norm = (4.0 * PI * t_val).powi(2);
            let lattice_weyl_ratio = weyl_norm * flat_trs[t_idx] / (2.0 * (total_sites as f64));
            let extract = |xi_idx: usize| -> f64 {
                weyl_norm * (curv_by_xi[xi_idx][t_idx] - local_flat_trs[t_idx])
                    / (t_val * integrated_r)
            };
            ScalarProperTimeRow {
                l_0,
                t: t_val,
                t_omega_sq: t_val * omega_sq,
                lattice_weyl_ratio,
                a1_over_int_r_xi0: extract(0),
                a1_over_int_r_xi_conf: extract(2),
                a1_over_int_r_xi_half: extract(5),
            }
        })
        .collect();

    // Extended longitudinal scale L_0 = 32 (omega = pi/16, 1/omega^2 = 25.94) to open the
    // two-sided asymptotic window a^2 << t << 1/omega^2 cleanly.
    {
        let l0_ext = 32usize;
        let total_ext = l0_ext * l_perp * l_perp * l_perp / 2;
        let omega_ext = 2.0 * PI / (l0_ext as f64);
        let omega_ext_sq = omega_ext * omega_ext;
        let t_ext_grid = [4.0f64, 6.0];
        let (u_flat_e, r_flat_e, _) = conformal_profile_1d(l0_ext, 0.0);
        let (u_curv_e, r_curv_e, int_r_e_perp) = conformal_profile_1d(l0_ext, eps);
        let int_r_ext = 2.0 * int_r_e_perp * total_perp_weight;
        let flat_ext = scalar_heat_trace_d4(l0_ext, &orbits, &u_flat_e, &r_flat_e, 0.0, &t_ext_grid);
        let loc_ext: Vec<f64> = t_ext_grid
            .iter()
            .map(|&t| local_flat_scalar_heat_trace_d4(l0_ext, &orbits, &u_curv_e, t))
            .collect();
        let c_xi0 = scalar_heat_trace_d4(l0_ext, &orbits, &u_curv_e, &r_curv_e, 0.0, &t_ext_grid);
        let c_xiconf =
            scalar_heat_trace_d4(l0_ext, &orbits, &u_curv_e, &r_curv_e, 1.0 / 6.0, &t_ext_grid);
        let c_xihalf =
            scalar_heat_trace_d4(l0_ext, &orbits, &u_curv_e, &r_curv_e, 0.5, &t_ext_grid);
        for (ti, &t_val) in t_ext_grid.iter().enumerate() {
            let weyl_norm = (4.0 * PI * t_val).powi(2);
            let lattice_weyl_ratio = weyl_norm * flat_ext[ti] / (2.0 * (total_ext as f64));
            d4_proper_time_convergence.push(ScalarProperTimeRow {
                l_0: l0_ext,
                t: t_val,
                t_omega_sq: t_val * omega_ext_sq,
                lattice_weyl_ratio,
                a1_over_int_r_xi0: weyl_norm * (c_xi0[ti] - loc_ext[ti]) / (t_val * int_r_ext),
                a1_over_int_r_xi_conf: weyl_norm * (c_xiconf[ti] - loc_ext[ti])
                    / (t_val * int_r_ext),
                a1_over_int_r_xi_half: weyl_norm * (c_xihalf[ti] - loc_ext[ti])
                    / (t_val * int_r_ext),
            });
        }
    }

    let s4_exact_spectral_check = s4_spectral_check(&xi_values);
    let flat_quotient_49site_shift_check = flat_quotient_49site_constant_shift_check();

    ScalarCurvatureAudit {
        l_0,
        l_perp,
        total_d4_sites: total_sites,
        curvature_eps: eps,
        probe_proper_time_t: probe_t,
        probe_t_omega_sq: probe_t * omega_sq,
        probe_small_t,
        probe_small_t_omega_sq: probe_small_t * omega_sq,
        integrated_scalar_curvature: integrated_r,
        flat_control_max_abs_diff,
        d4_conformal_xi_scan,
        d4_conformal_small_t_xi_scan,
        d4_proper_time_convergence,
        s4_exact_spectral_check,
        flat_quotient_49site_shift_check,
    }
}

/// Builds the exact `4*l_0 x 4*l_0` Hermitian Wilson-Dirac block `H_W(k_perp) = gamma_5 D_W(k_perp)`
/// on the curved 4D `D_4` complex with conformal factor `u(x_0)`, discrete scalar curvature `r_disc(x_0)`,
/// Wilson mass `m0`, and curvature coupling `alpha_r`.
fn build_curved_d4_hw_block(
    l_0: usize,
    orbit: &TransverseOrbit,
    u: &[f64],
    r_disc: &[f64],
    m0: f64,
    alpha_r: f64,
    gammas: &[[[C64; 4]; 4]; 5],
) -> Vec<C64> {
    let dim = 4 * l_0;
    let mut hw = vec![C0; dim * dim];

    let c = orbit.cos_k;
    let s = orbit.sin_k;
    // Intra-slice naive Dirac 4x4 matrix:
    // D_intra = (i / 3) [ g1 s1 (c2+c3) + g2 s2 (c1+c3) + g3 s3 (c1+c2) ]
    let mut d_intra = [[C0; 4]; 4];
    let coef1 = CI * (s[0] * (c[1] + c[2]) / 3.0);
    let coef2 = CI * (s[1] * (c[0] + c[2]) / 3.0);
    let coef3 = CI * (s[2] * (c[0] + c[1]) / 3.0);
    for r in 0..4 {
        for col in 0..4 {
            d_intra[r][col] =
                coef1 * gammas[1][r][col] + coef2 * gammas[2][r][col] + coef3 * gammas[3][r][col];
        }
    }

    // Inter-slice (+1) naive Dirac 4x4 matrix:
    // D_+1 = (1/12) [ B g0 + 2i (g1 s1 + g2 s2 + g3 s3) ]
    let mut d_plus = [[C0; 4]; 4];
    let mut d_minus = [[C0; 4]; 4];
    let b12 = orbit.b_inter / 12.0;
    for r in 0..4 {
        for col in 0..4 {
            let perp = CI
                * ((2.0 / 12.0)
                    * (s[0] * gammas[1][r][col]
                        + s[1] * gammas[2][r][col]
                        + s[2] * gammas[3][r][col]));
            d_plus[r][col] = C64::new(b12, 0.0) * gammas[0][r][col] + perp;
            d_minus[r][col] = C64::new(-b12, 0.0) * gammas[0][r][col] + perp;
        }
    }

    let w_diag_flat = 0.5 * (24.0 - orbit.a_intra) / 6.0;
    let w_off_flat = -0.5 * orbit.b_inter / 6.0;

    // Multiply on the left by gamma_5 = diag(-1, -1, +1, +1) to obtain Hermitian H_W = gamma_5 D_W.
    let g5_diag = [-1.0f64, -1.0f64, 1.0f64, 1.0f64];

    for x in 0..l_0 {
        let xp = (x + 1) % l_0;
        let xm = (x + l_0 - 1) % l_0;
        let inv_u_x = 1.0 / u[x];
        let inv_sqrt_u_x = inv_u_x.sqrt();
        let inv_sqrt_u_xp = (1.0 / u[xp]).sqrt();
        let inv_sqrt_u_xm = (1.0 / u[xm]).sqrt();

        // Diagonal block (x, x):
        // U^{-1/2} D_intra U^{-1/2} + (w_diag_flat * u_x^{-2} - m0 + alpha_r * R_x) I_4
        let scalar_diag = w_diag_flat * inv_u_x * inv_u_x - m0 + alpha_r * r_disc[x];
        for r in 0..4 {
            let g5 = g5_diag[r];
            for col in 0..4 {
                let mut val = d_intra[r][col] * inv_u_x;
                if r == col {
                    val += C64::new(scalar_diag, 0.0);
                }
                hw[(4 * x + r) * dim + (4 * x + col)] += val * g5;
            }
        }

        // Off-diagonal block (x, x+1):
        let dirac_scale_p = inv_sqrt_u_x * inv_sqrt_u_xp;
        let wilson_scale_p = w_off_flat * inv_u_x / u[xp];
        for r in 0..4 {
            let g5 = g5_diag[r];
            for col in 0..4 {
                let mut val = d_plus[r][col] * dirac_scale_p;
                if r == col {
                    val += C64::new(wilson_scale_p, 0.0);
                }
                hw[(4 * x + r) * dim + (4 * xp + col)] += val * g5;
            }
        }

        // Off-diagonal block (x, x-1):
        let dirac_scale_m = inv_sqrt_u_x * inv_sqrt_u_xm;
        let wilson_scale_m = w_off_flat * inv_u_x / u[xm];
        for r in 0..4 {
            let g5 = g5_diag[r];
            for col in 0..4 {
                let mut val = d_minus[r][col] * dirac_scale_m;
                if r == col {
                    val += C64::new(wilson_scale_m, 0.0);
                }
                hw[(4 * x + r) * dim + (4 * xm + col)] += val * g5;
            }
        }
    }

    hw
}

/// Evaluates the exact Hermitian `H_W^2` and Neuberger overlap `K_ov = m_0^2 * D_ov^dag D_ov`
/// heat traces across multiple proper times `t_ov_values` in a single eigendecomposition pass
/// on the curved 4D `D_4` complex, plus Ginsparg-Wilson / Hermiticity error diagnostics.
fn overlap_and_hw_heat_traces_multi_t(
    l_0: usize,
    orbits: &[TransverseOrbit],
    u: &[f64],
    r_disc: &[f64],
    m0: f64,
    alpha_r: f64,
    t_ov_values: &[f64],
    t_hw: f64,
) -> (Vec<f64>, f64, f64, f64) {
    let gammas = euclidean_gammas();
    let g5_diag = [-1.0f64, -1.0f64, 1.0f64, 1.0f64];
    let dim = 4 * l_0;

    let block_stats: Vec<(Vec<f64>, f64, f64, f64)> = orbits
        .par_iter()
        .map(|orb| {
            let hw = build_curved_d4_hw_block(l_0, orb, u, r_disc, m0, alpha_r, &gammas);
            // Measure exact Hermiticity residual before diagonalizing.
            let mut herm_err = 0.0f64;
            for r in 0..dim {
                for c in (r + 1)..dim {
                    let diff = (hw[r * dim + c] - hw[c * dim + r].conj()).norm();
                    if diff > herm_err {
                        herm_err = diff;
                    }
                }
            }

            let (eigs_hw, vecs_hw) = hermitian_eigen_sorted(dim, &hw);
            let tr_hw2: f64 = eigs_hw
                .iter()
                .map(|&lam| (-t_hw * lam * lam).exp())
                .sum::<f64>();

            // Build exact sgn(H_W) = V diag(sgn(lambda)) V^dag.
            let mut sgn_hw = vec![C0; dim * dim];
            for r in 0..dim {
                for c in 0..dim {
                    let mut acc = C0;
                    for k in 0..dim {
                        let s = if eigs_hw[k] >= 0.0 { 1.0 } else { -1.0 };
                        acc += vecs_hw[r * dim + k] * vecs_hw[c * dim + k].conj() * s;
                    }
                    sgn_hw[r * dim + c] = acc;
                }
            }

            // Build K_ov_raw = D_ov^dag D_ov = 2 I + gamma_5 sgn(H_W) + sgn(H_W) gamma_5.
            // Notice: (gamma_5 S + S gamma_5)_{r, c} = (g5_r + g5_c) S_{r, c}.
            let mut k_ov_raw = vec![C0; dim * dim];
            for r in 0..dim {
                let g5_r = g5_diag[r % 4];
                for c in 0..dim {
                    let g5_c = g5_diag[c % 4];
                    let mut val = sgn_hw[r * dim + c] * (g5_r + g5_c);
                    if r == c {
                        val += C64::new(2.0, 0.0);
                    }
                    k_ov_raw[r * dim + c] = val;
                }
            }

            // Eigenvalues of K_ov_raw lie in [0, 4]; physical continuum scaling is m_0^2 * K_ov_raw.
            let (eigs_ov, _) = hermitian_eigen_sorted(dim, &k_ov_raw);
            let min_ov = eigs_ov.first().copied().unwrap_or(0.0);
            let max_ov = eigs_ov.last().copied().unwrap_or(0.0);
            let gw_bound_violation = (-min_ov).max(max_ov - 4.0).max(0.0);

            let m0_sq = m0 * m0;
            let tr_ov_vec: Vec<f64> = t_ov_values
                .iter()
                .map(|&t_ov| {
                    orb.weight
                        * eigs_ov
                            .iter()
                            .map(|&lam| (-t_ov * m0_sq * lam).exp())
                            .sum::<f64>()
                })
                .collect();

            (tr_ov_vec, orb.weight * tr_hw2, herm_err, gw_bound_violation)
        })
        .collect();

    let mut total_ov = vec![0.0; t_ov_values.len()];
    let mut total_hw2 = 0.0;
    let mut max_herm_err = 0.0f64;
    let mut max_gw_viol = 0.0f64;
    for (ov_vec, hw2, herr, gwv) in block_stats {
        for (i, val) in ov_vec.into_iter().enumerate() {
            total_ov[i] += val;
        }
        total_hw2 += hw2;
        max_herm_err = max_herm_err.max(herr);
        max_gw_viol = max_gw_viol.max(gwv);
    }
    (total_ov, total_hw2, max_herm_err, max_gw_viol)
}

/// Evaluates the exact Hermitian `H_W^2` and Neuberger overlap `K_ov = m_0^2 * D_ov^dag D_ov`
/// heat traces on the curved 4D `D_4` complex, plus Ginsparg-Wilson / Hermiticity error diagnostics.
fn overlap_and_hw_heat_traces(
    l_0: usize,
    orbits: &[TransverseOrbit],
    u: &[f64],
    r_disc: &[f64],
    m0: f64,
    alpha_r: f64,
    t_ov: f64,
    t_hw: f64,
) -> (f64, f64, f64, f64) {
    let (ov_vec, hw2, herr, gwv) = overlap_and_hw_heat_traces_multi_t(
        l_0,
        orbits,
        u,
        r_disc,
        m0,
        alpha_r,
        &[t_ov],
        t_hw,
    );
    (ov_vec[0], hw2, herr, gwv)
}

/// Exact local-metric flat-torus overlap and `H_W^2` heat trace:
/// `K_loc(t) = (1 / l_0) sum_{x_0} Tr(exp(-t K_ov^{flat}(u(x_0))))`.
/// At each constant conformal scale `u_0 = u(x_0)` with `R_disc = 0`, `H_W^{flat}(u_0)`
/// is translation-invariant in all 4 directions, so each momentum mode `(k_0, k_perp)`
/// decouples into a 4x4 block `D_W = i gamma . v + w I_4` with exact 4-fold degenerate
/// `H_W^2` eigenvalue `v^2 + w^2` and `K_ov_raw` eigenvalue `2(1 + w / sqrt(v^2 + w^2))`.
fn local_flat_overlap_and_hw_heat_traces_multi_t(
    l_0: usize,
    orbits: &[TransverseOrbit],
    u: &[f64],
    m0: f64,
    t_ov_values: &[f64],
    t_hw: f64,
) -> (Vec<f64>, f64) {
    let m0_sq = m0 * m0;
    let inv_l0 = 1.0 / (l_0 as f64);
    let k0_trig: Vec<(f64, f64)> = (0..l_0)
        .map(|n0| {
            let k0 = 2.0 * PI * (n0 as f64) / (l_0 as f64);
            (k0.cos(), k0.sin())
        })
        .collect();

    let partials: Vec<(Vec<f64>, f64)> = orbits
        .par_iter()
        .map(|orb| {
            let [c1, c2, c3] = orb.cos_k;
            let [s1, s2, s3] = orb.sin_k;
            let mut ov_acc = vec![0.0f64; t_ov_values.len()];
            let mut hw2_acc = 0.0f64;
            for &(c0, s0) in &k0_trig {
                let p0 = s0 * (c1 + c2 + c3) / 3.0;
                let p1 = s1 * (c0 + c2 + c3) / 3.0;
                let p2 = s2 * (c0 + c1 + c3) / 3.0;
                let p3 = s3 * (c0 + c1 + c2) / 3.0;
                let p_sq = p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3;
                let w_flat = (24.0 - orb.a_intra - 2.0 * orb.b_inter * c0) / 12.0;

                for &u0 in u {
                    let inv_u2 = 1.0 / (u0 * u0);
                    let v_sq = p_sq * inv_u2;
                    let w = w_flat * inv_u2 - m0;
                    let hw2_eig = v_sq + w * w;
                    hw2_acc += 4.0 * (-t_hw * hw2_eig).exp();
                    let r = hw2_eig.sqrt();
                    if r > 1e-15 {
                        let ov_raw = 2.0 * (1.0 + w / r);
                        for (ti, &t_ov) in t_ov_values.iter().enumerate() {
                            ov_acc[ti] += 4.0 * (-t_ov * m0_sq * ov_raw).exp();
                        }
                    } else {
                        for (ti, &t_ov) in t_ov_values.iter().enumerate() {
                            ov_acc[ti] += 2.0 + 2.0 * (-t_ov * m0_sq * 4.0).exp();
                        }
                    }
                }
            }
            let scale = orb.weight * inv_l0;
            for v in &mut ov_acc {
                *v *= scale;
            }
            (ov_acc, hw2_acc * scale)
        })
        .collect();

    let mut total_ov = vec![0.0f64; t_ov_values.len()];
    let mut total_hw2 = 0.0f64;
    for (ov_vec, hw2) in partials {
        for (i, val) in ov_vec.into_iter().enumerate() {
            total_ov[i] += val;
        }
        total_hw2 += hw2;
    }
    (total_ov, total_hw2)
}

#[derive(Debug, Clone, Serialize)]
pub struct OverlapKernelScanRow {
    pub m0: f64,
    pub alpha_r: f64,
    pub raw_overlap_delta_trace: f64,
    pub local_subtracted_overlap_delta_trace: f64,
    pub raw_hw2_delta_trace: f64,
    pub local_subtracted_hw2_delta_trace: f64,
    pub raw_overlap_neff_fermionic: f64,
    pub local_subtracted_overlap_neff_fermionic: f64,
    pub raw_hw2_neff_fermionic: f64,
    pub local_subtracted_hw2_neff_fermionic: f64,
    pub raw_overlap_sign: String,
    pub local_subtracted_overlap_sign: String,
    pub minimal_scalars_needed_local_subtracted: usize,
    pub with_sm_4_minimal_scalars_neff_local_subtracted: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct OverlapLichnerowiczAudit {
    pub l_0: usize,
    pub l_perp: usize,
    pub total_d4_sites: usize,
    pub curvature_eps: f64,
    pub integrated_scalar_curvature: f64,
    pub probe_proper_time_overlap: f64,
    pub probe_t_ov_omega_sq: f64,
    pub probe_proper_time_hw2: f64,
    pub max_hw_hermiticity_error: f64,
    pub max_gw_spectrum_bound_violation: f64,
    pub local_flat_identity_max_abs_diff: f64,
    pub raw_repulsive_point_count: usize,
    pub raw_attractive_point_count: usize,
    pub local_subtracted_repulsive_point_count: usize,
    pub local_subtracted_attractive_point_count: usize,
    pub canonical_m0_1_alpha0_raw_neff: f64,
    pub canonical_m0_1_alpha0_local_subtracted_neff: f64,
    pub scan_rows: Vec<OverlapKernelScanRow>,
}

fn run_overlap_lichnerowicz_audit(is_smoke: bool) -> OverlapLichnerowiczAudit {
    let (l_0, l_perp) = if is_smoke { (8, 8) } else { (10, 10) };
    let total_sites = l_0 * l_perp * l_perp * l_perp / 2;
    let orbits = d4_transverse_orbits(l_perp);
    let eps = 0.10;
    let omega = 2.0 * PI / (l_0 as f64);
    let t_ov = 1.25;
    let t_hw = 0.85;

    let (u_flat, r_flat, _) = conformal_profile_1d(l_0, 0.0);
    let (u_curv, r_curv, int_r_per_perp) = conformal_profile_1d(l_0, eps);
    let total_perp_weight: f64 = orbits.iter().map(|o| o.weight).sum();
    // D_4 is an index-2 sublattice of Z^4, so each D_4 site carries Euclidean 4-volume 2.
    let integrated_r = 2.0 * int_r_per_perp * total_perp_weight;

    let m0_grid: Vec<f64> = if is_smoke {
        vec![0.4, 0.7, 1.0, 1.4, 1.8]
    } else {
        vec![0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.6, 1.8]
    };
    let alpha_grid: Vec<f64> = if is_smoke {
        vec![-0.25, 0.0, 0.15, 0.35]
    } else {
        vec![-0.30, -0.15, 0.0, 0.10, 0.20, 0.35, 0.50]
    };

    let weyl_ov = (4.0 * PI * t_ov).powi(2);
    let weyl_hw = (4.0 * PI * t_hw).powi(2);

    let mut max_herm_err = 0.0f64;
    let mut max_gw_viol = 0.0f64;
    let mut local_flat_identity_max_abs_diff = 0.0f64;
    let mut scan_rows = Vec::with_capacity(m0_grid.len() * alpha_grid.len());
    let mut raw_repulsive_count = 0usize;
    let mut raw_attractive_count = 0usize;
    let mut loc_repulsive_count = 0usize;
    let mut loc_attractive_count = 0usize;
    let mut canonical_raw_neff = 0.0f64;
    let mut canonical_loc_neff = 0.0f64;

    for &m0 in &m0_grid {
        let (flat_ov, flat_hw2, herr_f, gwv_f) =
            overlap_and_hw_heat_traces(l_0, &orbits, &u_flat, &r_flat, m0, 0.0, t_ov, t_hw);
        let (flat_loc_check_vec, _) =
            local_flat_overlap_and_hw_heat_traces_multi_t(l_0, &orbits, &u_flat, m0, &[t_ov], t_hw);
        local_flat_identity_max_abs_diff =
            local_flat_identity_max_abs_diff.max((flat_ov - flat_loc_check_vec[0]).abs());
        let (loc_ov_vec, loc_hw2) =
            local_flat_overlap_and_hw_heat_traces_multi_t(l_0, &orbits, &u_curv, m0, &[t_ov], t_hw);
        let loc_ov = loc_ov_vec[0];
        max_herm_err = max_herm_err.max(herr_f);
        max_gw_viol = max_gw_viol.max(gwv_f);

        for &alpha_r in &alpha_grid {
            let (curv_ov, curv_hw2, herr_c, gwv_c) = overlap_and_hw_heat_traces(
                l_0, &orbits, &u_curv, &r_curv, m0, alpha_r, t_ov, t_hw,
            );
            max_herm_err = max_herm_err.max(herr_c);
            max_gw_viol = max_gw_viol.max(gwv_c);

            let raw_delta_ov = curv_ov - flat_ov;
            let loc_delta_ov = curv_ov - loc_ov;
            let raw_delta_hw2 = curv_hw2 - flat_hw2;
            let loc_delta_hw2 = curv_hw2 - loc_hw2;

            // Grassmann fermionic loop sign: N_eff = -6 * (4 pi t)^2 * DeltaTr / (t * int R).
            // Continuum Dirac A_1 = -(1/3) int R yields N_eff = +2.0 (attractive).
            let raw_neff_ov = -6.0 * weyl_ov * raw_delta_ov / (t_ov * integrated_r);
            let loc_neff_ov = -6.0 * weyl_ov * loc_delta_ov / (t_ov * integrated_r);
            let raw_neff_hw2 = -6.0 * weyl_hw * raw_delta_hw2 / (t_hw * integrated_r);
            let loc_neff_hw2 = -6.0 * weyl_hw * loc_delta_hw2 / (t_hw * integrated_r);

            let raw_sign = if raw_neff_ov > 0.0 {
                raw_attractive_count += 1;
                "attractive"
            } else {
                raw_repulsive_count += 1;
                "repulsive"
            };
            let loc_sign = if loc_neff_ov > 0.0 {
                loc_attractive_count += 1;
                "attractive"
            } else {
                loc_repulsive_count += 1;
                "repulsive"
            };
            if (m0 - 1.0).abs() < 1e-12 && alpha_r.abs() < 1e-12 {
                canonical_raw_neff = raw_neff_ov;
                canonical_loc_neff = loc_neff_ov;
            }

            let scalars_needed = if loc_neff_ov > 0.0 {
                0
            } else {
                (-loc_neff_ov).floor() as usize + 1
            };

            scan_rows.push(OverlapKernelScanRow {
                m0,
                alpha_r,
                raw_overlap_delta_trace: raw_delta_ov,
                local_subtracted_overlap_delta_trace: loc_delta_ov,
                raw_hw2_delta_trace: raw_delta_hw2,
                local_subtracted_hw2_delta_trace: loc_delta_hw2,
                raw_overlap_neff_fermionic: raw_neff_ov,
                local_subtracted_overlap_neff_fermionic: loc_neff_ov,
                raw_hw2_neff_fermionic: raw_neff_hw2,
                local_subtracted_hw2_neff_fermionic: loc_neff_hw2,
                raw_overlap_sign: raw_sign.to_string(),
                local_subtracted_overlap_sign: loc_sign.to_string(),
                minimal_scalars_needed_local_subtracted: scalars_needed,
                with_sm_4_minimal_scalars_neff_local_subtracted: loc_neff_ov + 4.0,
            });
        }
    }

    OverlapLichnerowiczAudit {
        l_0,
        l_perp,
        total_d4_sites: total_sites,
        curvature_eps: eps,
        integrated_scalar_curvature: integrated_r,
        probe_proper_time_overlap: t_ov,
        probe_t_ov_omega_sq: t_ov * omega * omega,
        probe_proper_time_hw2: t_hw,
        max_hw_hermiticity_error: max_herm_err,
        max_gw_spectrum_bound_violation: max_gw_viol,
        local_flat_identity_max_abs_diff,
        raw_repulsive_point_count: raw_repulsive_count,
        raw_attractive_point_count: raw_attractive_count,
        local_subtracted_repulsive_point_count: loc_repulsive_count,
        local_subtracted_attractive_point_count: loc_attractive_count,
        canonical_m0_1_alpha0_raw_neff: canonical_raw_neff,
        canonical_m0_1_alpha0_local_subtracted_neff: canonical_loc_neff,
        scan_rows,
    }
}

/// Unified effective induced-gravity coefficient combining `n_s` real scalars of nonminimal
/// coupling `xi_h`, `n_f` Dirac-equivalent fermions each carrying curved-overlap coefficient
/// `n_ov`, and `n_g` gauge vectors (`-4 n_g` with Kabat contact, `+2 n_g` bulk-only).
pub fn unified_neff_total(
    n_f: f64,
    n_g: f64,
    n_s: f64,
    xi_h: f64,
    n_ov: f64,
    include_kabat_contact: bool,
) -> f64 {
    let c_g = if include_kabat_contact { -4.0 } else { 2.0 };
    n_s * (1.0 - 6.0 * xi_h) + n_f * n_ov + c_g * n_g
}

/// Exact critical Higgs nonminimal coupling `xi_H^{crit}` solving `N_eff^{total} = 0` for `n_s > 0`.
pub fn unified_xi_h_crit(
    n_f: f64,
    n_g: f64,
    n_s: f64,
    n_ov: f64,
    include_kabat_contact: bool,
) -> f64 {
    assert!(n_s > 0.0, "n_s must be strictly positive for xi_H^crit");
    let c_g = if include_kabat_contact { -4.0 } else { 2.0 };
    (1.0 / 6.0) + (n_f * n_ov + c_g * n_g) / (6.0 * n_s)
}

#[derive(Debug, Clone, Serialize)]
pub struct ProperTimeStabilityRow {
    pub m0: f64,
    pub alpha_r: f64,
    pub neff_raw_t_0_50: f64,
    pub neff_raw_t_0_85: f64,
    pub neff_raw_t_1_25: f64,
    pub neff_raw_t_1_80: f64,
    pub neff_loc_t_0_50: f64,
    pub neff_loc_t_0_85: f64,
    pub neff_loc_t_1_25: f64,
    pub neff_loc_t_1_80: f64,
    pub sign_raw_t_0_50: String,
    pub sign_raw_t_0_85: String,
    pub sign_raw_t_1_25: String,
    pub sign_raw_t_1_80: String,
    pub sign_loc_t_0_50: String,
    pub sign_loc_t_0_85: String,
    pub sign_loc_t_1_25: String,
    pub sign_loc_t_1_80: String,
    pub sign_invariant_raw_across_t_ov: bool,
    pub sign_invariant_loc_across_t_ov: bool,
    pub max_abs_spread_raw_across_t_ov: f64,
    pub max_abs_spread_loc_across_t_ov: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ZeroCrossingRow {
    pub alpha_r: f64,
    pub m0_zero_raw_t_0_50: Option<f64>,
    pub m0_zero_raw_t_0_85: Option<f64>,
    pub m0_zero_raw_t_1_25: Option<f64>,
    pub m0_zero_raw_t_1_80: Option<f64>,
    pub m0_zero_loc_t_0_50: Option<f64>,
    pub m0_zero_loc_t_0_85: Option<f64>,
    pub m0_zero_loc_t_1_25: Option<f64>,
    pub m0_zero_loc_t_1_80: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HybridProperTimeSpectrumRow {
    pub spectrum_label: String,
    pub m0: f64,
    pub alpha_r: f64,
    pub t_ov: f64,
    pub t_ov_omega_sq: f64,
    pub n_ov_raw: f64,
    pub n_ov_loc: f64,
    pub xi_h_crit_loc_with_kabat: f64,
    pub neff_total_loc_xi0_with_kabat: f64,
    pub sign_loc_xi0_with_kabat: String,
    pub xi_h_crit_raw_with_kabat: f64,
    pub neff_total_raw_xi0_with_kabat: f64,
    pub sign_raw_xi0_with_kabat: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct PhaseBoundaryPoint {
    pub m0: f64,
    pub alpha_r: f64,
    pub n_ov_single_dirac_loc: f64,
    pub n_ov_single_dirac_raw: f64,
    pub xi_h_crit_with_kabat: f64,
    pub xi_h_crit_no_kabat: f64,
    pub neff_total_xi0_with_kabat: f64,
    pub neff_total_xiconf_with_kabat: f64,
    pub neff_total_xi0_no_kabat: f64,
    pub sign_xi0_with_kabat: String,
    pub sign_xiconf_with_kabat: String,
    pub min_scalars_at_xi0_with_kabat: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct MatterSpectrumBenchmark {
    pub label: String,
    pub description: String,
    pub n_s: f64,
    pub n_f_dirac_equiv: f64,
    pub n_g: f64,
    pub continuum_xi_h_crit_with_kabat: f64,
    pub continuum_xi_h_crit_no_kabat: f64,
    pub continuum_w_spin_xi0_with_kabat: f64,
    pub continuum_w_spin_xiconf_with_kabat: f64,
    pub required_n_ov_for_attractive_xi0_with_kabat: f64,
    pub required_n_ov_for_attractive_xiconf_with_kabat: f64,
    pub phase_boundary_curve: Vec<PhaseBoundaryPoint>,
}

#[derive(Debug, Clone, Serialize)]
pub struct XiHSweepRow {
    pub spectrum_label: String,
    pub kernel_label: String,
    pub m0: f64,
    pub alpha_r: f64,
    pub n_ov_single_dirac: f64,
    pub xi_h: f64,
    pub neff_total_with_kabat: f64,
    pub neff_total_no_kabat: f64,
    pub sign_with_kabat: String,
    pub sign_no_kabat: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct UnifiedPhaseDiagramAudit {
    pub l_0: usize,
    pub l_perp: usize,
    pub total_d4_sites: usize,
    pub curvature_eps: f64,
    pub probe_t_ov_values: Vec<f64>,
    pub probe_t_ov_omega_sq_values: Vec<f64>,
    pub canonical_t_ov: f64,
    pub m0_grid: Vec<f64>,
    pub alpha_r_grid: Vec<f64>,
    pub sign_invariant_raw_point_count: usize,
    pub sign_invariant_loc_point_count: usize,
    pub total_grid_points: usize,
    pub t_ov_stability_rows: Vec<ProperTimeStabilityRow>,
    pub zero_crossing_m0_by_alpha_r: Vec<ZeroCrossingRow>,
    pub hybrid_proper_time_spectrum_rows: Vec<HybridProperTimeSpectrumRow>,
    pub benchmark_spectra: Vec<MatterSpectrumBenchmark>,
    pub xi_h_sweep_rows: Vec<XiHSweepRow>,
}

fn sign_label(val: f64) -> String {
    if val > 1e-12 {
        "attractive".to_string()
    } else if val < -1e-12 {
        "repulsive".to_string()
    } else {
        "zero_boundary".to_string()
    }
}

fn find_linear_zero_crossing(pairs: &[(f64, f64)]) -> Option<f64> {
    for w in pairs.windows(2) {
        let (x0, y0) = w[0];
        let (x1, y1) = w[1];
        if (y0 > 0.0 && y1 <= 0.0) || (y0 < 0.0 && y1 >= 0.0) {
            let denom = y1 - y0;
            if denom.abs() > 1e-15 {
                let frac = -y0 / denom;
                return Some(x0 + frac * (x1 - x0));
            }
        }
    }
    None
}

fn run_unified_phase_diagram_audit(is_smoke: bool) -> UnifiedPhaseDiagramAudit {
    let (l_0, l_perp) = if is_smoke { (8, 8) } else { (10, 10) };
    let total_sites = l_0 * l_perp * l_perp * l_perp / 2;
    let orbits = d4_transverse_orbits(l_perp);
    let eps = 0.10;
    let omega = 2.0 * PI / (l_0 as f64);
    let omega_sq = omega * omega;
    let t_ov_values = vec![0.50, 0.85, 1.25, 1.80];
    let probe_t_ov_omega_sq_values: Vec<f64> = t_ov_values.iter().map(|&t| t * omega_sq).collect();
    let canonical_t_ov = 1.25;
    let canonical_t_idx = 2usize;
    let t_hw = 0.85;

    let (u_flat, r_flat, _) = conformal_profile_1d(l_0, 0.0);
    let (u_curv, r_curv, int_r_per_perp) = conformal_profile_1d(l_0, eps);
    let total_perp_weight: f64 = orbits.iter().map(|o| o.weight).sum();
    let integrated_r = 2.0 * int_r_per_perp * total_perp_weight;

    let m0_grid: Vec<f64> = vec![0.4, 0.55, 0.7, 0.85, 1.0, 1.2, 1.4, 1.6, 1.8];
    let alpha_r_grid: Vec<f64> = vec![-0.25, 0.0, 0.15, 0.35];

    let weyl_factors: Vec<f64> = t_ov_values
        .iter()
        .map(|&t| (4.0 * PI * t).powi(2))
        .collect();

    let mut t_ov_stability_rows = Vec::with_capacity(m0_grid.len() * alpha_r_grid.len());
    // Store (m0, alpha_r, neff_loc_at_canonical, neff_raw_at_canonical, neffs_loc, neffs_raw)
    let mut full_grid: Vec<(f64, f64, [f64; 4], [f64; 4])> =
        Vec::with_capacity(m0_grid.len() * alpha_r_grid.len());
    let mut sign_invariant_raw_count = 0usize;
    let mut sign_invariant_loc_count = 0usize;

    // Store (m0, neff) per alpha_r and per t_ov index for root interpolation.
    let mut by_alpha_raw_t: Vec<[Vec<(f64, f64)>; 4]> =
        vec![[Vec::new(), Vec::new(), Vec::new(), Vec::new()]; alpha_r_grid.len()];
    let mut by_alpha_loc_t: Vec<[Vec<(f64, f64)>; 4]> =
        vec![[Vec::new(), Vec::new(), Vec::new(), Vec::new()]; alpha_r_grid.len()];

    for &m0 in &m0_grid {
        let (flat_ov_vec, _, _, _) = overlap_and_hw_heat_traces_multi_t(
            l_0,
            &orbits,
            &u_flat,
            &r_flat,
            m0,
            0.0,
            &t_ov_values,
            t_hw,
        );
        let (loc_ov_vec, _) = local_flat_overlap_and_hw_heat_traces_multi_t(
            l_0,
            &orbits,
            &u_curv,
            m0,
            &t_ov_values,
            t_hw,
        );
        for (a_idx, &alpha_r) in alpha_r_grid.iter().enumerate() {
            let (curv_ov_vec, _, _, _) = overlap_and_hw_heat_traces_multi_t(
                l_0,
                &orbits,
                &u_curv,
                &r_curv,
                m0,
                alpha_r,
                &t_ov_values,
                t_hw,
            );
            let mut neffs_raw = [0.0f64; 4];
            let mut neffs_loc = [0.0f64; 4];
            for ti in 0..4 {
                let delta_raw = curv_ov_vec[ti] - flat_ov_vec[ti];
                let delta_loc = curv_ov_vec[ti] - loc_ov_vec[ti];
                neffs_raw[ti] = -6.0 * weyl_factors[ti] * delta_raw / (t_ov_values[ti] * integrated_r);
                neffs_loc[ti] = -6.0 * weyl_factors[ti] * delta_loc / (t_ov_values[ti] * integrated_r);
                by_alpha_raw_t[a_idx][ti].push((m0, neffs_raw[ti]));
                by_alpha_loc_t[a_idx][ti].push((m0, neffs_loc[ti]));
            }
            let sr: [String; 4] = [
                sign_label(neffs_raw[0]),
                sign_label(neffs_raw[1]),
                sign_label(neffs_raw[2]),
                sign_label(neffs_raw[3]),
            ];
            let sl: [String; 4] = [
                sign_label(neffs_loc[0]),
                sign_label(neffs_loc[1]),
                sign_label(neffs_loc[2]),
                sign_label(neffs_loc[3]),
            ];
            let inv_raw = sr[0] == sr[1] && sr[1] == sr[2] && sr[2] == sr[3];
            let inv_loc = sl[0] == sl[1] && sl[1] == sl[2] && sl[2] == sl[3];
            if inv_raw {
                sign_invariant_raw_count += 1;
            }
            if inv_loc {
                sign_invariant_loc_count += 1;
            }
            let min_r = neffs_raw.iter().copied().fold(f64::INFINITY, f64::min);
            let max_r = neffs_raw.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let min_l = neffs_loc.iter().copied().fold(f64::INFINITY, f64::min);
            let max_l = neffs_loc.iter().copied().fold(f64::NEG_INFINITY, f64::max);

            full_grid.push((m0, alpha_r, neffs_loc, neffs_raw));
            t_ov_stability_rows.push(ProperTimeStabilityRow {
                m0,
                alpha_r,
                neff_raw_t_0_50: neffs_raw[0],
                neff_raw_t_0_85: neffs_raw[1],
                neff_raw_t_1_25: neffs_raw[2],
                neff_raw_t_1_80: neffs_raw[3],
                neff_loc_t_0_50: neffs_loc[0],
                neff_loc_t_0_85: neffs_loc[1],
                neff_loc_t_1_25: neffs_loc[2],
                neff_loc_t_1_80: neffs_loc[3],
                sign_raw_t_0_50: sr[0].clone(),
                sign_raw_t_0_85: sr[1].clone(),
                sign_raw_t_1_25: sr[2].clone(),
                sign_raw_t_1_80: sr[3].clone(),
                sign_loc_t_0_50: sl[0].clone(),
                sign_loc_t_0_85: sl[1].clone(),
                sign_loc_t_1_25: sl[2].clone(),
                sign_loc_t_1_80: sl[3].clone(),
                sign_invariant_raw_across_t_ov: inv_raw,
                sign_invariant_loc_across_t_ov: inv_loc,
                max_abs_spread_raw_across_t_ov: max_r - min_r,
                max_abs_spread_loc_across_t_ov: max_l - min_l,
            });
        }
    }

    let zero_crossing_m0_by_alpha_r: Vec<ZeroCrossingRow> = alpha_r_grid
        .iter()
        .enumerate()
        .map(|(a_idx, &alpha_r)| ZeroCrossingRow {
            alpha_r,
            m0_zero_raw_t_0_50: find_linear_zero_crossing(&by_alpha_raw_t[a_idx][0]),
            m0_zero_raw_t_0_85: find_linear_zero_crossing(&by_alpha_raw_t[a_idx][1]),
            m0_zero_raw_t_1_25: find_linear_zero_crossing(&by_alpha_raw_t[a_idx][2]),
            m0_zero_raw_t_1_80: find_linear_zero_crossing(&by_alpha_raw_t[a_idx][3]),
            m0_zero_loc_t_0_50: find_linear_zero_crossing(&by_alpha_loc_t[a_idx][0]),
            m0_zero_loc_t_0_85: find_linear_zero_crossing(&by_alpha_loc_t[a_idx][1]),
            m0_zero_loc_t_1_25: find_linear_zero_crossing(&by_alpha_loc_t[a_idx][2]),
            m0_zero_loc_t_1_80: find_linear_zero_crossing(&by_alpha_loc_t[a_idx][3]),
        })
        .collect();

    let spectra_specs: [(&str, &str, f64, f64, f64); 5] = [
        (
            "sm_minimal",
            "Minimal Standard Model (1 Higgs doublet, 45 Weyl fermions, 12 gauge vectors)",
            4.0,
            22.5,
            12.0,
        ),
        (
            "sm_3nuR",
            "Standard Model + 3 right-handed neutrinos (4 real scalars, 48 Weyl fermions, 12 gauge vectors)",
            4.0,
            24.0,
            12.0,
        ),
        (
            "su5_minimal",
            "Minimal Georgi-Glashow SU(5) (24_R + 5_C = 34 real scalars, 45 Weyl fermions, 24 gauge vectors)",
            34.0,
            22.5,
            24.0,
        ),
        (
            "so10_minimal",
            "Minimal non-SUSY SO(10) (10_R + 45_R + 16_C = 87 real scalars, 48 Weyl fermions, 45 gauge vectors)",
            87.0,
            24.0,
            45.0,
        ),
        (
            "sm_scalar_augmented",
            "Scalar-augmented SM (16 real scalars, 45 Weyl fermions, 12 gauge vectors)",
            16.0,
            22.5,
            12.0,
        ),
    ];

    let benchmark_spectra: Vec<MatterSpectrumBenchmark> = spectra_specs
        .iter()
        .map(|&(label, desc, n_s, n_f, n_g)| {
            let cont_xi_k = unified_xi_h_crit(n_f, n_g, n_s, 2.0, true);
            let cont_xi_nk = unified_xi_h_crit(n_f, n_g, n_s, 2.0, false);
            let cont_w_xi0 = unified_neff_total(n_f, n_g, n_s, 0.0, 2.0, true);
            let cont_w_xiconf = unified_neff_total(n_f, n_g, n_s, 1.0 / 6.0, 2.0, true);
            let req_nov_xi0 = (4.0 * n_g - n_s) / n_f;
            let req_nov_xiconf = (4.0 * n_g) / n_f;

            let phase_boundary_curve: Vec<PhaseBoundaryPoint> = full_grid
                .iter()
                .map(|&(m0, alpha_r, neffs_loc, neffs_raw)| {
                    let n_ov_loc = neffs_loc[canonical_t_idx];
                    let n_ov_raw = neffs_raw[canonical_t_idx];
                    let xi_k = unified_xi_h_crit(n_f, n_g, n_s, n_ov_loc, true);
                    let xi_nk = unified_xi_h_crit(n_f, n_g, n_s, n_ov_loc, false);
                    let neff_xi0_k = unified_neff_total(n_f, n_g, n_s, 0.0, n_ov_loc, true);
                    let neff_xiconf_k =
                        unified_neff_total(n_f, n_g, n_s, 1.0 / 6.0, n_ov_loc, true);
                    let neff_xi0_nk = unified_neff_total(n_f, n_g, n_s, 0.0, n_ov_loc, false);
                    let non_scalar = n_f * n_ov_loc - 4.0 * n_g;
                    let min_s = if non_scalar > 0.0 {
                        0
                    } else {
                        (-non_scalar).floor() as usize + 1
                    };
                    PhaseBoundaryPoint {
                        m0,
                        alpha_r,
                        n_ov_single_dirac_loc: n_ov_loc,
                        n_ov_single_dirac_raw: n_ov_raw,
                        xi_h_crit_with_kabat: xi_k,
                        xi_h_crit_no_kabat: xi_nk,
                        neff_total_xi0_with_kabat: neff_xi0_k,
                        neff_total_xiconf_with_kabat: neff_xiconf_k,
                        neff_total_xi0_no_kabat: neff_xi0_nk,
                        sign_xi0_with_kabat: sign_label(neff_xi0_k),
                        sign_xiconf_with_kabat: sign_label(neff_xiconf_k),
                        min_scalars_at_xi0_with_kabat: min_s,
                    }
                })
                .collect();

            MatterSpectrumBenchmark {
                label: label.to_string(),
                description: desc.to_string(),
                n_s,
                n_f_dirac_equiv: n_f,
                n_g,
                continuum_xi_h_crit_with_kabat: cont_xi_k,
                continuum_xi_h_crit_no_kabat: cont_xi_nk,
                continuum_w_spin_xi0_with_kabat: cont_w_xi0,
                continuum_w_spin_xiconf_with_kabat: cont_w_xiconf,
                required_n_ov_for_attractive_xi0_with_kabat: req_nov_xi0,
                required_n_ov_for_attractive_xiconf_with_kabat: req_nov_xiconf,
                phase_boundary_curve,
            }
        })
        .collect();

    let lookup_nov_all_t = |m0_target: f64, alpha_target: f64| -> ([f64; 4], [f64; 4]) {
        full_grid
            .iter()
            .find(|&&(m0, a, _, _)| {
                (m0 - m0_target).abs() < 1e-12 && (a - alpha_target).abs() < 1e-12
            })
            .map(|&(_, _, loc, raw)| (loc, raw))
            .expect("grid point present")
    };

    // Full proper-time transparency across all 4 t_ov values for all 5 spectra at representative points.
    let rep_points = [(0.7, 0.0), (1.0, 0.0), (1.0, 0.15), (1.0, 0.35)];
    let mut hybrid_proper_time_spectrum_rows = Vec::new();
    for &(spec_label, _, n_s, n_f, n_g) in &spectra_specs {
        for &(m0, alpha_r) in &rep_points {
            let (loc_arr, raw_arr) = lookup_nov_all_t(m0, alpha_r);
            for ti in 0..4 {
                let n_loc = loc_arr[ti];
                let n_raw = raw_arr[ti];
                let xi_loc = unified_xi_h_crit(n_f, n_g, n_s, n_loc, true);
                let neff_loc = unified_neff_total(n_f, n_g, n_s, 0.0, n_loc, true);
                let xi_raw = unified_xi_h_crit(n_f, n_g, n_s, n_raw, true);
                let neff_raw = unified_neff_total(n_f, n_g, n_s, 0.0, n_raw, true);
                hybrid_proper_time_spectrum_rows.push(HybridProperTimeSpectrumRow {
                    spectrum_label: spec_label.to_string(),
                    m0,
                    alpha_r,
                    t_ov: t_ov_values[ti],
                    t_ov_omega_sq: probe_t_ov_omega_sq_values[ti],
                    n_ov_raw: n_raw,
                    n_ov_loc: n_loc,
                    xi_h_crit_loc_with_kabat: xi_loc,
                    neff_total_loc_xi0_with_kabat: neff_loc,
                    sign_loc_xi0_with_kabat: sign_label(neff_loc),
                    xi_h_crit_raw_with_kabat: xi_raw,
                    neff_total_raw_xi0_with_kabat: neff_raw,
                    sign_raw_xi0_with_kabat: sign_label(neff_raw),
                });
            }
        }
    }

    let representative_kernels = [
        ("continuum_lichnerowicz", 0.0, 0.0, 2.0),
        (
            "d4_overlap_loc_m0_0.7_a0",
            0.7,
            0.0,
            lookup_nov_all_t(0.7, 0.0).0[canonical_t_idx],
        ),
        (
            "d4_overlap_loc_m0_1.0_a0",
            1.0,
            0.0,
            lookup_nov_all_t(1.0, 0.0).0[canonical_t_idx],
        ),
        (
            "d4_overlap_loc_m0_1.0_a0.15",
            1.0,
            0.15,
            lookup_nov_all_t(1.0, 0.15).0[canonical_t_idx],
        ),
    ];
    let xi_sweep = [-0.25, 0.0, 1.0 / 24.0, 1.0 / 12.0, 1.0 / 6.0, 0.25, 0.5];
    let mut xi_h_sweep_rows = Vec::new();
    for &(spec_label, _, n_s, n_f, n_g) in &spectra_specs[0..2] {
        for &(kern_label, m0, alpha_r, n_ov) in &representative_kernels {
            for &xi_h in &xi_sweep {
                let with_k = unified_neff_total(n_f, n_g, n_s, xi_h, n_ov, true);
                let no_k = unified_neff_total(n_f, n_g, n_s, xi_h, n_ov, false);
                xi_h_sweep_rows.push(XiHSweepRow {
                    spectrum_label: spec_label.to_string(),
                    kernel_label: kern_label.to_string(),
                    m0,
                    alpha_r,
                    n_ov_single_dirac: n_ov,
                    xi_h,
                    neff_total_with_kabat: with_k,
                    neff_total_no_kabat: no_k,
                    sign_with_kabat: sign_label(with_k),
                    sign_no_kabat: sign_label(no_k),
                });
            }
        }
    }

    let total_grid_points = t_ov_stability_rows.len();
    UnifiedPhaseDiagramAudit {
        l_0,
        l_perp,
        total_d4_sites: total_sites,
        curvature_eps: eps,
        probe_t_ov_values: t_ov_values,
        probe_t_ov_omega_sq_values,
        canonical_t_ov,
        m0_grid,
        alpha_r_grid,
        sign_invariant_raw_point_count: sign_invariant_raw_count,
        sign_invariant_loc_point_count: sign_invariant_loc_count,
        total_grid_points,
        t_ov_stability_rows,
        zero_crossing_m0_by_alpha_r,
        hybrid_proper_time_spectrum_rows,
        benchmark_spectra,
        xi_h_sweep_rows,
    }
}

/// Exact reduced rational `(num, den)` with `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ExactRat {
    pub num: i64,
    pub den: i64,
}

impl ExactRat {
    pub fn new(num: i64, den: i64) -> Self {
        assert!(den != 0, "denominator cannot be zero");
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i64(n.abs(), d);
        Self {
            num: n / g,
            den: d / g,
        }
    }

    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    pub fn add(self, o: Self) -> Self {
        Self::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }

    pub fn sub(self, o: Self) -> Self {
        Self::new(self.num * o.den - o.num * self.den, self.den * o.den)
    }

    pub fn mul(self, o: Self) -> Self {
        Self::new(self.num * o.num, self.den * o.den)
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

/// Exact Sakharov-Kabat spin-sum `W_spin = N_s (1 - 6 xi) + 2 N_f - 4 N_v` (with Kabat contact)
/// or bulk-only `W_spin^{no_kabat} = N_s (1 - 6 xi) + 2 N_f + 2 N_v` (dropping `-6 N_v`).
pub fn sakharov_kabat_w_spin(
    n_s: ExactRat,
    n_f: ExactRat,
    n_v: ExactRat,
    xi: ExactRat,
    include_kabat_contact: bool,
) -> ExactRat {
    let one = ExactRat::new(1, 1);
    let six = ExactRat::new(6, 1);
    let two = ExactRat::new(2, 1);
    let vec_coeff = if include_kabat_contact {
        ExactRat::new(-4, 1)
    } else {
        ExactRat::new(2, 1)
    };
    let scalar_term = n_s.mul(one.sub(six.mul(xi)));
    let fermion_term = two.mul(n_f);
    let vector_term = vec_coeff.mul(n_v);
    scalar_term.add(fermion_term).add(vector_term)
}

#[derive(Debug, Clone, Serialize)]
pub struct SpinSumCaseRow {
    pub label: String,
    pub n_s: ExactRat,
    pub n_f_dirac_equiv: ExactRat,
    pub n_v: ExactRat,
    pub xi: ExactRat,
    pub include_kabat_contact: bool,
    pub w_spin_exact: ExactRat,
    pub w_spin_float: f64,
    pub sign_class: String,
    pub chamseddine_connes_fermionic_2nd: ExactRat,
}

#[derive(Debug, Clone, Serialize)]
pub struct SakharovKabatAudit {
    pub formula_with_kabat: String,
    pub formula_without_kabat: String,
    pub sm_45_weyl_xi_crit_exact: ExactRat,
    pub sm_48_weyl_xi_crit_exact: ExactRat,
    pub cases: Vec<SpinSumCaseRow>,
}

fn run_sakharov_kabat_audit() -> SakharovKabatAudit {
    let n_s = ExactRat::new(4, 1);
    let n_v = ExactRat::new(12, 1);
    let nf_45 = ExactRat::new(45, 2);
    let nf_48 = ExactRat::new(24, 1);
    let xi_min = ExactRat::new(0, 1);
    let xi_conf = ExactRat::new(1, 6);

    let configs = [
        ("sm_45_weyl_minimal_with_kabat", nf_45, xi_min, true),
        ("sm_45_weyl_conformal_with_kabat", nf_45, xi_conf, true),
        ("sm_45_weyl_minimal_no_kabat_bulk_only", nf_45, xi_min, false),
        ("sm_45_weyl_conformal_no_kabat_bulk_only", nf_45, xi_conf, false),
        ("sm_48_weyl_3nuR_minimal_with_kabat", nf_48, xi_min, true),
        ("sm_48_weyl_3nuR_conformal_with_kabat", nf_48, xi_conf, true),
        ("sm_48_weyl_3nuR_minimal_no_kabat_bulk_only", nf_48, xi_min, false),
        ("sm_48_weyl_3nuR_conformal_no_kabat_bulk_only", nf_48, xi_conf, false),
    ];

    let cases: Vec<SpinSumCaseRow> = configs
        .into_iter()
        .map(|(label, n_f, xi, kabat)| {
            let w = sakharov_kabat_w_spin(n_s, n_f, n_v, xi, kabat);
            let sign_class = if w.num > 0 {
                "attractive"
            } else if w.num == 0 {
                "zero_boundary"
            } else {
                "repulsive"
            };
            let cc = ExactRat::new(2, 1).mul(n_f);
            SpinSumCaseRow {
                label: label.to_string(),
                n_s,
                n_f_dirac_equiv: n_f,
                n_v,
                xi,
                include_kabat_contact: kabat,
                w_spin_exact: w,
                w_spin_float: w.to_f64(),
                sign_class: sign_class.to_string(),
                chamseddine_connes_fermionic_2nd: cc,
            }
        })
        .collect();

    SakharovKabatAudit {
        formula_with_kabat: "W_spin = N_s * (1 - 6 * xi) + 2 * N_f - 4 * N_v".to_string(),
        formula_without_kabat: "W_spin_bulk = N_s * (1 - 6 * xi) + 2 * N_f + 2 * N_v".to_string(),
        sm_45_weyl_xi_crit_exact: ExactRat::new(1, 24),
        sm_48_weyl_xi_crit_exact: ExactRat::new(1, 6),
        cases,
    }
}

/// Builds a 2-local non-integrable tilted Heisenberg Hamiltonian on `n_qubits` qubits
/// for an arbitrary undirected interaction graph `edges`:
/// `H = sum_{(i,j) in edges} (Jx X_i X_j + Jy Y_i Y_j + Jz Z_i Z_j) + sum_i (hz Z_i + hx X_i)`.
/// Stored as a real symmetric `2^n x 2^n` matrix (`Y_i Y_j` is purely real).
fn build_qubit_graph_hamiltonian(n_qubits: usize, edges: &[(usize, usize)]) -> Vec<f64> {
    let dim = 1usize << n_qubits;
    let mut h = vec![0.0f64; dim * dim];
    let jx = 1.0f64;
    let jy = 0.85f64;
    let jz = 0.70f64;
    let hz = 0.60f64;
    let hx = 0.35f64;

    for basis in 0..dim {
        // 1-body Z and X fields
        let mut diag = 0.0f64;
        for q in 0..n_qubits {
            let bit = (basis >> q) & 1;
            let z_val = if bit == 0 { 1.0 } else { -1.0 };
            diag += hz * z_val;
            let flipped = basis ^ (1usize << q);
            h[basis * dim + flipped] += hx;
        }
        // 2-body graph edges
        for &(i, j) in edges {
            assert!(i < n_qubits && j < n_qubits && i != j);
            let bi = (basis >> i) & 1;
            let bj = (basis >> j) & 1;
            let zi = if bi == 0 { 1.0 } else { -1.0 };
            let zj = if bj == 0 { 1.0 } else { -1.0 };
            diag += jz * zi * zj;
            let flipped = basis ^ (1usize << i) ^ (1usize << j);
            // X_i X_j gives +1; Y_i Y_j gives (-1 if bi == bj else +1)
            let yy_sign = if bi == bj { -1.0 } else { 1.0 };
            h[basis * dim + flipped] += jx + jy * yy_sign;
        }
        h[basis * dim + basis] += diag;
    }
    h
}

fn ring_edges(n_qubits: usize) -> Vec<(usize, usize)> {
    let n_edges = if n_qubits <= 2 { n_qubits - 1 } else { n_qubits };
    (0..n_edges).map(|e| (e, (e + 1) % n_qubits)).collect()
}

/// Extracts all exact `D_4` nearest-neighbor edges (`|v_i - v_j|^2 = 2`) among a set of
/// 4D `D_4` lattice vertices (verifying every vertex has even coordinate sum).
fn d4_nearest_neighbor_edges(vertices: &[[i32; 4]]) -> Vec<(usize, usize)> {
    for v in vertices {
        assert_eq!(
            (v[0] + v[1] + v[2] + v[3]).rem_euclid(2),
            0,
            "vertex {:?} must lie in D_4",
            v
        );
    }
    let mut edges = Vec::new();
    for i in 0..vertices.len() {
        for j in (i + 1)..vertices.len() {
            let sq_dist: i32 = (0..4)
                .map(|c| {
                    let d = vertices[i][c] - vertices[j][c];
                    d * d
                })
                .sum();
            if sq_dist == 2 {
                edges.push((i, j));
            }
        }
    }
    edges
}

/// Exact 4-site `D_4` regular tetrahedral simplex `K_4` (6 nearest-neighbor `D_4` edges).
fn d4_k4_tetrahedron_edges() -> Vec<(usize, usize)> {
    let verts = [
        [0, 0, 0, 0],
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [1, 0, 0, 1],
    ];
    let edges = d4_nearest_neighbor_edges(&verts);
    assert_eq!(edges.len(), 6, "D_4 K_4 tetrahedron must have 6 edges");
    edges
}

/// Exact 6-site `D_4` 24-cell octahedral facet `O_6 = K_{2,2,2}` (12 nearest-neighbor `D_4` edges).
/// Vertices `{0,1,2}` form a triangular ridge `K_3`, and `{0,1,2,3}` form a 4-vertex double-triangle cap.
fn d4_octahedron_facet_edges() -> Vec<(usize, usize)> {
    let verts = [
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [1, 0, 0, 1],
        [1, -1, 0, 0],
        [1, 0, -1, 0],
        [1, 0, 0, -1],
    ];
    let edges = d4_nearest_neighbor_edges(&verts);
    assert_eq!(edges.len(), 12, "D_4 octahedral facet must have 12 edges");
    edges
}

/// Exact 8-site `D_4` octahedral bipyramid (6 octahedral facet sites plus origin and `(2,0,0,0)`
/// apices, 24 exact nearest-neighbor `D_4` edges).
fn d4_octahedral_bipyramid_edges() -> Vec<(usize, usize)> {
    let verts = [
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [1, 0, 0, 1],
        [1, -1, 0, 0],
        [1, 0, -1, 0],
        [1, 0, 0, -1],
        [0, 0, 0, 0],
        [2, 0, 0, 0],
    ];
    let edges = d4_nearest_neighbor_edges(&verts);
    assert_eq!(
        edges.len(),
        24,
        "D_4 octahedral bipyramid must have 24 nearest-neighbor edges"
    );
    edges
}

fn induced_subsystem_edges(edges: &[(usize, usize)], n_a: usize) -> Vec<(usize, usize)> {
    edges
        .iter()
        .copied()
        .filter(|&(i, j)| i < n_a && j < n_a)
        .collect()
}

/// Partial trace `rho_A = Tr_B(rho)` where `A` is the low `n_a` qubits (`d_a = 2^{n_a}`)
/// and `B` is the high `n_b = n_tot - n_a` qubits (`d_b = 2^{n_b}`).
fn partial_trace_b_complex(d_a: usize, d_b: usize, rho: &[C64]) -> Vec<C64> {
    let dim = d_a * d_b;
    let mut rho_a = vec![C0; d_a * d_a];
    for a1 in 0..d_a {
        for a2 in 0..d_a {
            let mut acc = C0;
            for b in 0..d_b {
                let row = (b * d_a) + a1;
                let col = (b * d_a) + a2;
                acc += rho[row * dim + col];
            }
            rho_a[a1 * d_a + a2] = acc;
        }
    }
    rho_a
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularWeightBreakdown {
    pub w_0_identity: f64,
    pub w_1_body: f64,
    pub w_2_body: f64,
    pub w_3_body: f64,
    pub w_ge4_body: f64,
    pub w_ge3_nonlocal: f64,
    pub w_total_traceless: f64,
    pub w_3_fraction: f64,
    pub w_ge4_fraction: f64,
    pub nonlocal_fraction: f64,
    pub parseval_residual: f64,
    pub reconstruction_error_exp_neg_k: f64,
    pub min_rho_a_eigenvalue: f64,
}

/// Decomposes Hermitian `K = -log(rho_A)` on `n_a` qubits into exact orthogonal Pauli weights
/// `w_0`, `w_1`, `w_2`, `w_3`, `w_{>=4}` and checks `||exp(-K) - rho_A||_F` and Parseval's identity.
fn analyze_qubit_modular_hamiltonian(n_a: usize, rho_a: &[C64]) -> ModularWeightBreakdown {
    let d_a = 1usize << n_a;
    let (eigs, vecs) = hermitian_eigen_sorted(d_a, rho_a);
    let min_eig = eigs.first().copied().unwrap_or(0.0);
    assert!(
        min_eig > 1e-14,
        "rho_A must be strictly positive definite for exact K = -log(rho_A); got {}",
        min_eig
    );

    // K = V diag(-ln lam) V^dag and reconstruction exp(-K) = V diag(exp(-(-ln lam))) V^dag.
    let mut k_mat = vec![C0; d_a * d_a];
    let mut recon = vec![C0; d_a * d_a];
    let k_eigs: Vec<f64> = eigs.iter().map(|&lam| -lam.ln()).collect();
    for r in 0..d_a {
        for c in 0..d_a {
            let mut k_acc = C0;
            let mut r_acc = C0;
            for m in 0..d_a {
                let prod = vecs[r * d_a + m] * vecs[c * d_a + m].conj();
                k_acc += prod * k_eigs[m];
                r_acc += prod * (-k_eigs[m]).exp();
            }
            k_mat[r * d_a + c] = k_acc;
            recon[r * d_a + c] = r_acc;
        }
    }

    // Verify ||exp(-K) - rho_A||_F using nalgebra DMatrix norm.
    let diff_mat = DMatrix::from_fn(d_a, d_a, |r, c| recon[r * d_a + c] - rho_a[r * d_a + c]);
    let recon_err = diff_mat.norm();

    let k_frob_sq: f64 = k_mat.iter().map(|z| z.norm_sqr()).sum();

    // Exact orthogonal Pauli string decomposition: Tr(K P_alpha) / d_a.
    // Enumerate all 4^{n_a} Pauli strings via base-4 index.
    let n_strings = 1usize << (2 * n_a);
    let mut w_0 = 0.0f64;
    let mut w_1 = 0.0f64;
    let mut w_2 = 0.0f64;
    let mut w_3 = 0.0f64;
    let mut w_ge4 = 0.0f64;
    let d_a_f = d_a as f64;

    for code in 0..n_strings {
        let mut x_mask = 0usize;
        let mut z_mask = 0usize;
        let mut y_count = 0usize;
        let mut body_weight = 0usize;
        for q in 0..n_a {
            let p = (code >> (2 * q)) & 3;
            match p {
                0 => {}
                1 => {
                    x_mask |= 1usize << q;
                    body_weight += 1;
                }
                2 => {
                    x_mask |= 1usize << q;
                    z_mask |= 1usize << q;
                    y_count += 1;
                    body_weight += 1;
                }
                3 => {
                    z_mask |= 1usize << q;
                    body_weight += 1;
                }
                _ => unreachable!(),
            }
        }
        // P_alpha |ket> = i^{y_count} (-1)^{popcount(z_mask & ket)} |ket ^ x_mask>.
        let phase = match y_count % 4 {
            0 => C1,
            1 => CI,
            2 => -C1,
            3 => -CI,
            _ => unreachable!(),
        };
        let mut tr_kp = C0;
        for ket in 0..d_a {
            let bra = ket ^ x_mask;
            let sign = if (z_mask & ket).count_ones() % 2 == 0 {
                1.0
            } else {
                -1.0
            };
            // Tr(K P) = sum_ket <ket| K P |ket> = sum_ket <ket| K |bra> * phase * sign
            tr_kp += k_mat[ket * d_a + bra] * phase * sign;
        }
        let c_alpha = tr_kp.re / d_a_f;
        let weight_sq = d_a_f * c_alpha * c_alpha;
        match body_weight {
            0 => w_0 += weight_sq,
            1 => w_1 += weight_sq,
            2 => w_2 += weight_sq,
            3 => w_3 += weight_sq,
            _ => w_ge4 += weight_sq,
        }
    }

    let w_ge3 = w_3 + w_ge4;
    let w_traceless = w_1 + w_2 + w_ge3;
    let w_3_frac = if w_traceless > 0.0 {
        w_3 / w_traceless
    } else {
        0.0
    };
    let w_ge4_frac = if w_traceless > 0.0 {
        w_ge4 / w_traceless
    } else {
        0.0
    };
    let nonlocal_frac = if w_traceless > 0.0 {
        w_ge3 / w_traceless
    } else {
        0.0
    };
    let parseval_residual = (w_0 + w_traceless - k_frob_sq).abs();

    ModularWeightBreakdown {
        w_0_identity: w_0,
        w_1_body: w_1,
        w_2_body: w_2,
        w_3_body: w_3,
        w_ge4_body: w_ge4,
        w_ge3_nonlocal: w_ge3,
        w_total_traceless: w_traceless,
        w_3_fraction: w_3_frac,
        w_ge4_fraction: w_ge4_frac,
        nonlocal_fraction: nonlocal_frac,
        parseval_residual,
        reconstruction_error_exp_neg_k: recon_err,
        min_rho_a_eigenvalue: min_eig,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularClusterRow {
    pub topology: String,
    pub cluster_label: String,
    pub total_qubits: usize,
    pub subsystem_a_qubits: usize,
    pub edge_count: usize,
    pub subsystem_a_edge_count: usize,
    pub regime: String,
    pub parameter_label: String,
    pub breakdown: ModularWeightBreakdown,
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularWeightAudit {
    pub max_reconstruction_error: f64,
    pub max_parseval_residual: f64,
    pub local_gibbs_max_nonlocal_fraction: f64,
    pub global_gibbs_max_nonlocal_fraction: f64,
    pub dynamic_quench_max_nonlocal_fraction: f64,
    pub ring_1d_max_w3_fraction: f64,
    pub ring_1d_max_w4_fraction: f64,
    pub d4_cluster_max_w3_fraction: f64,
    pub d4_cluster_max_w4_fraction: f64,
    pub d4_cluster_local_gibbs_max_nonlocal_fraction: f64,
    pub d4_cluster_global_gibbs_max_nonlocal_fraction: f64,
    pub d4_cluster_dynamic_quench_max_nonlocal_fraction: f64,
    pub rows: Vec<ModularClusterRow>,
}

struct ClusterSpec {
    topology: &'static str,
    label: String,
    n_tot: usize,
    n_a: usize,
    edges: Vec<(usize, usize)>,
}

fn run_modular_weight_audit(is_smoke: bool) -> ModularWeightAudit {
    let mut specs: Vec<ClusterSpec> = Vec::new();
    let ring_clusters: Vec<(usize, usize)> = if is_smoke {
        vec![(4, 3), (6, 3), (6, 4), (8, 4)]
    } else {
        vec![(4, 3), (6, 3), (6, 4), (8, 3), (8, 4)]
    };
    for (n_tot, n_a) in ring_clusters {
        specs.push(ClusterSpec {
            topology: "ring_1d",
            label: format!("ring_N{}_nA{}", n_tot, n_a),
            n_tot,
            n_a,
            edges: ring_edges(n_tot),
        });
    }
    specs.push(ClusterSpec {
        topology: "d4_k4_tetrahedron",
        label: "d4_K4_N4_nA3".to_string(),
        n_tot: 4,
        n_a: 3,
        edges: d4_k4_tetrahedron_edges(),
    });
    specs.push(ClusterSpec {
        topology: "d4_octahedron_facet",
        label: "d4_O6_N6_nA3".to_string(),
        n_tot: 6,
        n_a: 3,
        edges: d4_octahedron_facet_edges(),
    });
    specs.push(ClusterSpec {
        topology: "d4_octahedron_facet",
        label: "d4_O6_N6_nA4".to_string(),
        n_tot: 6,
        n_a: 4,
        edges: d4_octahedron_facet_edges(),
    });
    specs.push(ClusterSpec {
        topology: "d4_octahedral_bipyramid",
        label: "d4_O8_N8_nA4".to_string(),
        n_tot: 8,
        n_a: 4,
        edges: d4_octahedral_bipyramid_edges(),
    });

    let betas: Vec<f64> = if is_smoke {
        vec![0.5, 1.5]
    } else {
        vec![0.5, 1.5, 3.0]
    };
    let quench_times: Vec<f64> = if is_smoke {
        vec![0.0, 1.0, 2.0]
    } else {
        vec![0.0, 0.5, 1.0, 2.0, 3.5]
    };

    let mut rows = Vec::new();
    let mut max_recon_err = 0.0f64;
    let mut max_parseval = 0.0f64;
    let mut local_gibbs_max_nl = 0.0f64;
    let mut global_gibbs_max_nl = 0.0f64;
    let mut dynamic_max_nl = 0.0f64;
    let mut ring_max_w3 = 0.0f64;
    let mut ring_max_w4 = 0.0f64;
    let mut d4_max_w3 = 0.0f64;
    let mut d4_max_w4 = 0.0f64;
    let mut d4_local_max_nl = 0.0f64;
    let mut d4_global_max_nl = 0.0f64;
    let mut d4_dynamic_max_nl = 0.0f64;

    for spec in &specs {
        let n_tot = spec.n_tot;
        let n_a = spec.n_a;
        let d_tot = 1usize << n_tot;
        let d_a = 1usize << n_a;
        let d_b = 1usize << (n_tot - n_a);
        let is_d4 = spec.topology != "ring_1d";
        let sub_edges = induced_subsystem_edges(&spec.edges, n_a);
        let edge_count = spec.edges.len();
        let sub_edge_count = sub_edges.len();

        // 1. Control: strictly local 2-body Gibbs state directly on A using induced subgraph G[A]
        // (exact w_3 = w_4 = 0).
        let h_a = build_qubit_graph_hamiltonian(n_a, &sub_edges);
        let (eigs_a, vecs_a) = symmetric_eigen_sorted(d_a, &h_a);
        let beta_ctrl = 1.2f64;
        let e0_a = eigs_a[0];
        let boltz_a: Vec<f64> = eigs_a.iter().map(|&e| (-beta_ctrl * (e - e0_a)).exp()).collect();
        let z_a: f64 = boltz_a.iter().sum();
        let mut rho_local = vec![C0; d_a * d_a];
        for r in 0..d_a {
            for c in 0..d_a {
                let mut acc = 0.0f64;
                for m in 0..d_a {
                    acc += vecs_a[r * d_a + m] * vecs_a[c * d_a + m] * (boltz_a[m] / z_a);
                }
                rho_local[r * d_a + c] = C64::new(acc, 0.0);
            }
        }
        let bd_local = analyze_qubit_modular_hamiltonian(n_a, &rho_local);
        max_recon_err = max_recon_err.max(bd_local.reconstruction_error_exp_neg_k);
        max_parseval = max_parseval.max(bd_local.parseval_residual);
        local_gibbs_max_nl = local_gibbs_max_nl.max(bd_local.nonlocal_fraction);
        if is_d4 {
            d4_local_max_nl = d4_local_max_nl.max(bd_local.nonlocal_fraction);
        }
        rows.push(ModularClusterRow {
            topology: spec.topology.to_string(),
            cluster_label: spec.label.clone(),
            total_qubits: n_tot,
            subsystem_a_qubits: n_a,
            edge_count,
            subsystem_a_edge_count: sub_edge_count,
            regime: "local_gibbs_control".to_string(),
            parameter_label: format!("beta={:.2}", beta_ctrl),
            breakdown: bd_local,
        });

        // Diagonalize global Hamiltonian H_{AB}.
        let h_ab = build_qubit_graph_hamiltonian(n_tot, &spec.edges);
        let (eigs_ab, vecs_ab) = symmetric_eigen_sorted(d_tot, &h_ab);
        let e0_ab = eigs_ab[0];

        // 2. Global thermal Gibbs reduced states rho_A = Tr_B(e^{-beta H_{AB}} / Z).
        for &beta in &betas {
            let boltz: Vec<f64> = eigs_ab.iter().map(|&e| (-beta * (e - e0_ab)).exp()).collect();
            let z: f64 = boltz.iter().sum();
            let mut rho_a = vec![C0; d_a * d_a];
            for a1 in 0..d_a {
                for a2 in a1..d_a {
                    let mut acc = 0.0f64;
                    for b in 0..d_b {
                        let r = b * d_a + a1;
                        let c = b * d_a + a2;
                        for m in 0..d_tot {
                            acc += vecs_ab[r * d_tot + m] * vecs_ab[c * d_tot + m] * (boltz[m] / z);
                        }
                    }
                    rho_a[a1 * d_a + a2] = C64::new(acc, 0.0);
                    rho_a[a2 * d_a + a1] = C64::new(acc, 0.0);
                }
            }
            let bd = analyze_qubit_modular_hamiltonian(n_a, &rho_a);
            max_recon_err = max_recon_err.max(bd.reconstruction_error_exp_neg_k);
            max_parseval = max_parseval.max(bd.parseval_residual);
            global_gibbs_max_nl = global_gibbs_max_nl.max(bd.nonlocal_fraction);
            if is_d4 {
                d4_global_max_nl = d4_global_max_nl.max(bd.nonlocal_fraction);
                d4_max_w3 = d4_max_w3.max(bd.w_3_fraction);
                d4_max_w4 = d4_max_w4.max(bd.w_ge4_fraction);
            } else {
                ring_max_w3 = ring_max_w3.max(bd.w_3_fraction);
                ring_max_w4 = ring_max_w4.max(bd.w_ge4_fraction);
            }
            rows.push(ModularClusterRow {
                topology: spec.topology.to_string(),
                cluster_label: spec.label.clone(),
                total_qubits: n_tot,
                subsystem_a_qubits: n_a,
                edge_count,
                subsystem_a_edge_count: sub_edge_count,
                regime: "global_gibbs_reduced".to_string(),
                parameter_label: format!("beta={:.2}", beta),
                breakdown: bd,
            });
        }

        // 3. Dynamical unitary quench from strictly 1-local product thermal state
        // rho_0 = bigotimes_q (exp(-beta_0 * s_q * Z_q) / Z_q) with alternating bias s_q.
        let beta_0 = 0.8f64;
        let mut diag_rho0 = vec![0.0f64; d_tot];
        let mut z0_sum = 0.0f64;
        for basis in 0..d_tot {
            let mut e_init = 0.0f64;
            for q in 0..n_tot {
                let z_q = if ((basis >> q) & 1) == 0 { 1.0 } else { -1.0 };
                let bias = if q % 2 == 0 { 1.0 } else { -0.7 };
                e_init += bias * z_q;
            }
            let p = (-beta_0 * e_init).exp();
            diag_rho0[basis] = p;
            z0_sum += p;
        }
        for p in &mut diag_rho0 {
            *p /= z0_sum;
        }

        let mut rho0_eig = vec![0.0f64; d_tot * d_tot];
        for m in 0..d_tot {
            for n in m..d_tot {
                let mut acc = 0.0f64;
                for x in 0..d_tot {
                    acc += vecs_ab[x * d_tot + m] * diag_rho0[x] * vecs_ab[x * d_tot + n];
                }
                rho0_eig[m * d_tot + n] = acc;
                rho0_eig[n * d_tot + m] = acc;
            }
        }

        for &t in &quench_times {
            let phases: Vec<C64> = eigs_ab
                .iter()
                .map(|&e| C64::new((-e * t).cos(), (-e * t).sin()))
                .collect();
            let mut a_mat = vec![C0; d_tot * d_tot];
            for x in 0..d_tot {
                for n in 0..d_tot {
                    let mut acc = C0;
                    for m in 0..d_tot {
                        acc += C64::new(vecs_ab[x * d_tot + m] * rho0_eig[m * d_tot + n], 0.0)
                            * phases[m];
                    }
                    a_mat[x * d_tot + n] = acc * phases[n].conj();
                }
            }

            let rho_a = if d_tot <= 64 {
                let mut rho_t = vec![C0; d_tot * d_tot];
                for x in 0..d_tot {
                    for y in 0..d_tot {
                        let mut acc = C0;
                        for n in 0..d_tot {
                            acc += a_mat[x * d_tot + n] * vecs_ab[y * d_tot + n];
                        }
                        rho_t[x * d_tot + y] = acc;
                    }
                }
                partial_trace_b_complex(d_a, d_b, &rho_t)
            } else {
                let mut ra = vec![C0; d_a * d_a];
                for a1 in 0..d_a {
                    for a2 in 0..d_a {
                        let mut acc = C0;
                        for b in 0..d_b {
                            let x = b * d_a + a1;
                            let y = b * d_a + a2;
                            for n in 0..d_tot {
                                acc += a_mat[x * d_tot + n] * vecs_ab[y * d_tot + n];
                            }
                        }
                        ra[a1 * d_a + a2] = acc;
                    }
                }
                ra
            };

            let bd = analyze_qubit_modular_hamiltonian(n_a, &rho_a);
            max_recon_err = max_recon_err.max(bd.reconstruction_error_exp_neg_k);
            max_parseval = max_parseval.max(bd.parseval_residual);
            if t > 0.0 {
                dynamic_max_nl = dynamic_max_nl.max(bd.nonlocal_fraction);
                if is_d4 {
                    d4_dynamic_max_nl = d4_dynamic_max_nl.max(bd.nonlocal_fraction);
                    d4_max_w3 = d4_max_w3.max(bd.w_3_fraction);
                    d4_max_w4 = d4_max_w4.max(bd.w_ge4_fraction);
                } else {
                    ring_max_w3 = ring_max_w3.max(bd.w_3_fraction);
                    ring_max_w4 = ring_max_w4.max(bd.w_ge4_fraction);
                }
            }
            rows.push(ModularClusterRow {
                topology: spec.topology.to_string(),
                cluster_label: spec.label.clone(),
                total_qubits: n_tot,
                subsystem_a_qubits: n_a,
                edge_count,
                subsystem_a_edge_count: sub_edge_count,
                regime: "dynamic_unitary_quench".to_string(),
                parameter_label: format!("t={:.2}", t),
                breakdown: bd,
            });
        }
    }

    ModularWeightAudit {
        max_reconstruction_error: max_recon_err,
        max_parseval_residual: max_parseval,
        local_gibbs_max_nonlocal_fraction: local_gibbs_max_nl,
        global_gibbs_max_nonlocal_fraction: global_gibbs_max_nl,
        dynamic_quench_max_nonlocal_fraction: dynamic_max_nl,
        ring_1d_max_w3_fraction: ring_max_w3,
        ring_1d_max_w4_fraction: ring_max_w4,
        d4_cluster_max_w3_fraction: d4_max_w3,
        d4_cluster_max_w4_fraction: d4_max_w4,
        d4_cluster_local_gibbs_max_nonlocal_fraction: d4_local_max_nl,
        d4_cluster_global_gibbs_max_nonlocal_fraction: d4_global_max_nl,
        d4_cluster_dynamic_quench_max_nonlocal_fraction: d4_dynamic_max_nl,
        rows,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct TierCHonesty {
    pub nonlinear_4d_einstein_gravity_from_lattice_proved: bool,
    pub discrete_diffeomorphism_invariance_proved: bool,
    pub continuum_unquenched_induced_gravity_limit_proved: bool,
    pub local_modular_hamiltonian_in_interacting_dynamics_proved: bool,
    pub scope_summary: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditReport {
    pub package: String,
    pub mode: String,
    pub scalar_curvature_audit: ScalarCurvatureAudit,
    pub overlap_lichnerowicz_audit: OverlapLichnerowiczAudit,
    pub unified_phase_diagram_audit: UnifiedPhaseDiagramAudit,
    pub sakharov_kabat_audit: SakharovKabatAudit,
    pub modular_weight_audit: ModularWeightAudit,
    pub tier_c_honesty: TierCHonesty,
    pub deterministic_sha256: String,
}

pub fn run_audit(is_smoke: bool) -> AuditReport {
    let scalar_curvature_audit = run_scalar_curvature_audit(is_smoke);
    let overlap_lichnerowicz_audit = run_overlap_lichnerowicz_audit(is_smoke);
    let unified_phase_diagram_audit = run_unified_phase_diagram_audit(is_smoke);
    let sakharov_kabat_audit = run_sakharov_kabat_audit();
    let modular_weight_audit = run_modular_weight_audit(is_smoke);

    let tier_c_honesty = TierCHonesty {
        nonlinear_4d_einstein_gravity_from_lattice_proved: false,
        discrete_diffeomorphism_invariance_proved: false,
        continuum_unquenched_induced_gravity_limit_proved: false,
        local_modular_hamiltonian_in_interacting_dynamics_proved: false,
        scope_summary: "Establishes finite-complex curved D4 scalar heat-kernel convergence with local-metric flat subtraction K_loc(t), exact geometric S4 spherical-harmonic verification, curved-D4 overlap heat traces comparing raw versus K_loc-subtracted n_ov across (m0, alpha_R) and proper times t_ov in {0.50, 0.85, 1.25, 1.80}, exact rational Sakharov-Kabat spin sums and hybrid spectrum diagnostics, and explicit w_0/w_1/w_2/w_3/w_4 modular-weight decomposition on 1D rings and D4 clusters. Does NOT prove nonlinear 4D Einstein dynamics from a lattice, discrete diffeomorphism invariance, or discrete curved-D4 gauge vector heat kernels.".to_string(),
    };

    let mut report = AuditReport {
        package: "d4-curved-overlap-gravity".to_string(),
        mode: if is_smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        scalar_curvature_audit,
        overlap_lichnerowicz_audit,
        unified_phase_diagram_audit,
        sakharov_kabat_audit,
        modular_weight_audit,
        tier_c_honesty,
        deterministic_sha256: String::new(),
    };

    let payload = to_pretty_json_deterministic(&report).expect("serialize audit payload");
    let digest = Sha256::digest(payload.as_bytes());
    report.deterministic_sha256 = digest.iter().map(|b| format!("{:02x}", b)).collect();
    report
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(true);
    let report = run_audit(is_smoke);
    let json = to_pretty_json_deterministic(&report).expect("serialize deterministic JSON");

    if let Some(out_path) = args.out {
        let p = PathBuf::from(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output parent directory");
            }
        }
        fs::write(&p, &json).expect("write output JSON");
        eprintln!(
            "d4-curved-overlap-gravity ({}) wrote {} (sha256={})",
            report.mode, out_path, report.deterministic_sha256
        );
    } else {
        print!("{}", json);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_scalar_conformal_sign_flip_on_d4_and_s4() {
        let audit = run_scalar_curvature_audit(true);
        let row_xi0 = audit
            .d4_conformal_xi_scan
            .iter()
            .find(|r| r.xi.abs() < 1e-12)
            .unwrap();
        let row_conf = audit
            .d4_conformal_xi_scan
            .iter()
            .find(|r| (r.xi - 1.0 / 6.0).abs() < 1e-12)
            .unwrap();
        let row_half = audit
            .d4_conformal_xi_scan
            .iter()
            .find(|r| (r.xi - 0.5).abs() < 1e-12)
            .unwrap();

        assert!(
            row_xi0.extracted_a1_over_int_r > 0.10,
            "minimal scalar must be attractive: {}",
            row_xi0.extracted_a1_over_int_r
        );
        assert!(
            row_conf.extracted_a1_over_int_r.abs() < 0.03,
            "conformal scalar must cross zero near xi=1/6: {}",
            row_conf.extracted_a1_over_int_r
        );
        assert!(
            row_half.extracted_a1_over_int_r < -0.20,
            "xi=1/2 scalar must be repulsive: {}",
            row_half.extracted_a1_over_int_r
        );

        // Exact S^4 spectral verification: a_1 / R = 1/6 - xi to < 2e-3 without entering 1/6.
        for row in &audit.s4_exact_spectral_check {
            assert!(
                row.abs_error < 2e-3,
                "S^4 a_1/R error too large at xi={}: got {} vs {} (err={})",
                row.xi,
                row.s4_extracted_a1_over_r,
                row.exact_continuum_coeff,
                row.abs_error
            );
        }
    }

    #[test]
    fn test_flat_r0_zero_shift_control() {
        let audit = run_scalar_curvature_audit(true);
        assert!(
            audit.flat_control_max_abs_diff < 1e-12,
            "flat R=0 control must have zero shift across xi: {}",
            audit.flat_control_max_abs_diff
        );
        let flat_quot = audit
            .flat_quotient_49site_shift_check
            .iter()
            .find(|r| r.epsilon_r.abs() < 1e-12)
            .unwrap();
        assert!(flat_quot.scalar_xi0_delta_trace.abs() < 1e-12);
        assert!(flat_quot.scalar_xi_conf_delta_trace.abs() < 1e-12);
        assert!(flat_quot.scalar_xi_half_delta_trace.abs() < 1e-12);
        assert!(flat_quot.lichnerowicz_dirac_delta_trace.abs() < 1e-12);
    }

    #[test]
    fn test_local_flat_overlap_matches_full_matrix_diagonalization() {
        let l_0 = 8usize;
        let orbits = d4_transverse_orbits(8);
        let r_zero = vec![0.0f64; l_0];
        let t_ov_values = [0.50, 0.85, 1.25, 1.80];
        let t_hw = 0.85;
        for &u_const in &[1.0f64, 1.07] {
            let u_vec = vec![u_const; l_0];
            for &m0 in &[0.7f64, 1.0, 1.4] {
                let (mat_ov, mat_hw2, herr, gwv) = overlap_and_hw_heat_traces_multi_t(
                    l_0,
                    &orbits,
                    &u_vec,
                    &r_zero,
                    m0,
                    0.0,
                    &t_ov_values,
                    t_hw,
                );
                let (loc_ov, loc_hw2) = local_flat_overlap_and_hw_heat_traces_multi_t(
                    l_0,
                    &orbits,
                    &u_vec,
                    m0,
                    &t_ov_values,
                    t_hw,
                );
                assert!(herr < 1e-13);
                assert!(gwv < 1e-12);
                assert!(
                    (mat_hw2 - loc_hw2).abs() < 1e-10,
                    "H_W^2 local-flat mismatch at u={}, m0={}: {} vs {}",
                    u_const,
                    m0,
                    mat_hw2,
                    loc_hw2
                );
                for ti in 0..t_ov_values.len() {
                    assert!(
                        (mat_ov[ti] - loc_ov[ti]).abs() < 1e-10,
                        "K_ov local-flat mismatch at u={}, m0={}, t={}: {} vs {}",
                        u_const,
                        m0,
                        t_ov_values[ti],
                        mat_ov[ti],
                        loc_ov[ti]
                    );
                }
            }
        }
    }

    #[test]
    fn test_hermitian_heat_trace_positivity_and_gw_bounds() {
        let ov = run_overlap_lichnerowicz_audit(true);
        assert!(
            ov.max_hw_hermiticity_error < 1e-13,
            "H_W must be exactly Hermitian: {}",
            ov.max_hw_hermiticity_error
        );
        assert!(
            ov.max_gw_spectrum_bound_violation < 1e-12,
            "D_ov^dag D_ov spectrum must lie in [0, 4]: {}",
            ov.max_gw_spectrum_bound_violation
        );

        // Direct heat-trace positivity on curved D_4 scalar and Dirac kernels.
        let orbits = d4_transverse_orbits(8);
        let (u, r_disc, _) = conformal_profile_1d(8, 0.10);
        let tr_scalar = scalar_heat_trace_d4(8, &orbits, &u, &r_disc, 0.0, &[1.0])[0];
        let (tr_ov, tr_hw2, _, _) =
            overlap_and_hw_heat_traces(8, &orbits, &u, &r_disc, 1.0, 0.0, 1.25, 0.85);
        assert!(tr_scalar > 0.0);
        assert!(tr_ov > 0.0);
        assert!(tr_hw2 > 0.0);
    }

    #[test]
    fn test_sakharov_kabat_sm_exact_rational_identities() {
        let audit = run_sakharov_kabat_audit();
        let find = |label: &str| {
            audit
                .cases
                .iter()
                .find(|c| c.label == label)
                .expect(label)
                .w_spin_exact
        };

        // SM without 3 nu_R (N_s=4, N_f=45/2, N_v=12):
        assert_eq!(find("sm_45_weyl_minimal_with_kabat"), ExactRat::new(1, 1));
        assert_eq!(find("sm_45_weyl_conformal_with_kabat"), ExactRat::new(-3, 1));
        assert_eq!(
            find("sm_45_weyl_minimal_no_kabat_bulk_only"),
            ExactRat::new(73, 1)
        );
        assert_eq!(
            find("sm_45_weyl_conformal_no_kabat_bulk_only"),
            ExactRat::new(69, 1)
        );

        // SM with 3 nu_R (N_s=4, N_f=24, N_v=12):
        assert_eq!(
            find("sm_48_weyl_3nuR_minimal_with_kabat"),
            ExactRat::new(4, 1)
        );
        assert_eq!(
            find("sm_48_weyl_3nuR_conformal_with_kabat"),
            ExactRat::new(0, 1)
        );
        assert_eq!(
            find("sm_48_weyl_3nuR_minimal_no_kabat_bulk_only"),
            ExactRat::new(76, 1)
        );
        assert_eq!(
            find("sm_48_weyl_3nuR_conformal_no_kabat_bulk_only"),
            ExactRat::new(72, 1)
        );
    }

    #[test]
    fn test_modular_hamiltonian_exact_reconstruction_and_nonlocal_weight() {
        let mod_audit = run_modular_weight_audit(true);
        assert!(
            mod_audit.max_reconstruction_error < 1e-11,
            "exp(-K) must reconstruct rho_A to < 1e-11: {}",
            mod_audit.max_reconstruction_error
        );
        assert!(
            mod_audit.max_parseval_residual < 1e-11,
            "Pauli Parseval identity residual must be < 1e-11: {}",
            mod_audit.max_parseval_residual
        );
        assert!(
            mod_audit.local_gibbs_max_nonlocal_fraction < 1e-20,
            "Local 2-body Gibbs control must have zero >=3-body weight: {}",
            mod_audit.local_gibbs_max_nonlocal_fraction
        );
        // Dynamical quench must genuinely generate nonzero >=3-body modular weight!
        assert!(
            mod_audit.dynamic_quench_max_nonlocal_fraction > 1e-3,
            "Interacting quench must produce nonzero >=3-body modular weight: {}",
            mod_audit.dynamic_quench_max_nonlocal_fraction
        );
        // At t = 0, product thermal state must have zero 2-body and >=3-body weight.
        for row in &mod_audit.rows {
            if row.regime == "dynamic_unitary_quench" && row.parameter_label == "t=0.00" {
                assert!(row.breakdown.w_2_body < 1e-20);
                assert!(row.breakdown.w_ge3_nonlocal < 1e-20);
            }
        }
    }

    #[test]
    fn test_overlap_repulsive_bare_vs_attractive_regulated_map() {
        let ov = run_overlap_lichnerowicz_audit(true);
        assert!(
            ov.local_flat_identity_max_abs_diff < 1e-10,
            "flat K_loc must match flat overlap trace identically: {}",
            ov.local_flat_identity_max_abs_diff
        );
        // Raw (unsubtracted) bare m0=1.0, alpha_R=0 appears spuriously repulsive due to R=0 bias,
        // whereas genuine local-metric subtraction K_loc(t) restores the attractive bare sign.
        assert!(
            ov.canonical_m0_1_alpha0_raw_neff < 0.0,
            "raw canonical bare m0=1.0, alpha_R=0 overlap kernel must show R=0 bias sign flip: {}",
            ov.canonical_m0_1_alpha0_raw_neff
        );
        assert!(
            ov.canonical_m0_1_alpha0_local_subtracted_neff > 0.0,
            "locally-subtracted bare m0=1.0, alpha_R=0 overlap kernel must be attractive: {}",
            ov.canonical_m0_1_alpha0_local_subtracted_neff
        );
        assert!(ov.raw_repulsive_point_count > 0);
        assert!(ov.raw_attractive_point_count > 0);
        assert!(ov.local_subtracted_repulsive_point_count > 0);
        assert!(ov.local_subtracted_attractive_point_count > 0);
        let row_neg = ov
            .scan_rows
            .iter()
            .find(|r| (r.m0 - 1.0).abs() < 1e-12 && (r.alpha_r + 0.25).abs() < 1e-12)
            .unwrap();
        assert!(
            row_neg.local_subtracted_overlap_neff_fermionic < 0.0,
            "negative curvature coupling m0=1.0, alpha_R=-0.25 must flip locally-subtracted n_ov repulsive: {}",
            row_neg.local_subtracted_overlap_neff_fermionic
        );
    }

    #[test]
    fn test_unified_phase_diagram_and_proper_time_stability() {
        let pd = run_unified_phase_diagram_audit(true);
        assert_eq!(pd.probe_t_ov_values, vec![0.50, 0.85, 1.25, 1.80]);
        assert_eq!(pd.benchmark_spectra.len(), 5);
        assert_eq!(pd.total_grid_points, pd.m0_grid.len() * pd.alpha_r_grid.len());
        assert!(!pd.hybrid_proper_time_spectrum_rows.is_empty());

        // Exact continuum critical thresholds for all 5 benchmark matter spectra:
        let find_spec = |label: &str| {
            pd.benchmark_spectra
                .iter()
                .find(|s| s.label == label)
                .expect(label)
        };
        assert!((find_spec("sm_minimal").continuum_xi_h_crit_with_kabat - (1.0 / 24.0)).abs() < 1e-12);
        assert!((find_spec("sm_3nuR").continuum_xi_h_crit_with_kabat - (1.0 / 6.0)).abs() < 1e-12);
        assert!((find_spec("su5_minimal").continuum_xi_h_crit_with_kabat - (-1.0 / 12.0)).abs() < 1e-12);
        assert!((find_spec("so10_minimal").continuum_xi_h_crit_with_kabat - (-5.0 / 58.0)).abs() < 1e-12);
        assert!(
            (find_spec("sm_scalar_augmented").continuum_xi_h_crit_with_kabat - (13.0 / 96.0)).abs()
                < 1e-12
        );

        // Exact zero crossing of N_eff^{total} at xi_H = xi_H^{crit} across every point and spectrum.
        for spec in &pd.benchmark_spectra {
            for pt in &spec.phase_boundary_curve {
                let at_crit_k = unified_neff_total(
                    spec.n_f_dirac_equiv,
                    spec.n_g,
                    spec.n_s,
                    pt.xi_h_crit_with_kabat,
                    pt.n_ov_single_dirac_loc,
                    true,
                );
                let at_crit_nk = unified_neff_total(
                    spec.n_f_dirac_equiv,
                    spec.n_g,
                    spec.n_s,
                    pt.xi_h_crit_no_kabat,
                    pt.n_ov_single_dirac_loc,
                    false,
                );
                assert!(at_crit_k.abs() < 1e-10, "zero crossing mismatch (Kabat): {}", at_crit_k);
                assert!(at_crit_nk.abs() < 1e-10, "zero crossing mismatch (bulk): {}", at_crit_nk);
                // Kabat contact shifts xi_H^{crit} downward by exactly N_g / N_s.
                let expected_shift = spec.n_g / spec.n_s;
                assert!(
                    ((pt.xi_h_crit_no_kabat - pt.xi_h_crit_with_kabat) - expected_shift).abs()
                        < 1e-12
                );
            }
        }
    }

    #[test]
    fn test_modular_explicit_w3_w4_and_d4_cluster_comparison() {
        let mod_audit = run_modular_weight_audit(true);
        assert!(mod_audit.d4_cluster_local_gibbs_max_nonlocal_fraction < 1e-20);
        assert!(
            mod_audit.ring_1d_max_w3_fraction > 1e-2,
            "1D ring quench must generate explicit 3-body weight: {}",
            mod_audit.ring_1d_max_w3_fraction
        );
        assert!(
            mod_audit.ring_1d_max_w4_fraction > 1e-2,
            "1D ring n_A=4 quench must generate explicit 4-body weight: {}",
            mod_audit.ring_1d_max_w4_fraction
        );
        assert!(
            mod_audit.d4_cluster_max_w3_fraction > 1e-2,
            "D_4 cluster quench must generate explicit 3-body weight: {}",
            mod_audit.d4_cluster_max_w3_fraction
        );
        assert!(
            mod_audit.d4_cluster_max_w4_fraction > 1e-2,
            "D_4 n_A=4 octahedral cluster quench must generate explicit 4-body weight: {}",
            mod_audit.d4_cluster_max_w4_fraction
        );
        assert!(
            mod_audit.d4_cluster_global_gibbs_max_nonlocal_fraction > 1e-3,
            "D_4 global Gibbs reduced state must generate nonzero >=3-body weight: {}",
            mod_audit.d4_cluster_global_gibbs_max_nonlocal_fraction
        );

        // Verify exact partition w_3 + w_ge4 = w_ge3_nonlocal and w_1 + w_2 + w_3 + w_ge4 = w_total_traceless.
        for row in &mod_audit.rows {
            let b = &row.breakdown;
            assert!((b.w_3_body + b.w_ge4_body - b.w_ge3_nonlocal).abs() < 1e-11);
            assert!(
                (b.w_1_body + b.w_2_body + b.w_3_body + b.w_ge4_body - b.w_total_traceless).abs()
                    < 1e-11
            );
            if row.subsystem_a_qubits == 3 {
                assert!(
                    b.w_ge4_body.abs() < 1e-15,
                    "n_A=3 cannot have >=4-body weight: {}",
                    b.w_ge4_body
                );
            }
            if row.regime == "local_gibbs_control" {
                assert!(b.w_3_body < 1e-18);
                assert!(b.w_ge4_body < 1e-18);
            }
        }
    }

    #[test]
    fn test_bit_deterministic_smoke_and_honesty_flags() {
        let r1 = run_audit(true);
        let r2 = run_audit(true);
        assert_eq!(r1.deterministic_sha256, r2.deterministic_sha256);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2);
        assert!(!r1.tier_c_honesty.nonlinear_4d_einstein_gravity_from_lattice_proved);
        assert!(!r1.tier_c_honesty.discrete_diffeomorphism_invariance_proved);
    }
}
