//! Exact nonlinear Gauss-Codazzi curvature and CMC Jacobi stability benchmarks on 3D `D_3` / FCC
//! (horosphere slice of `D_4`) vs simple-cubic `ℤ^3` normal graphs over `ℍ^4`.

use std::f64::consts::PI;

use base::linalg::symmetric_eigen_sorted;
use nalgebra::Matrix3;
use serde::Serialize;

/// Exact nonlinear Gauss-Codazzi scalar curvature `R^{(3)} = -6/L^2 + H^2 - |K|^2` at a point `x`
/// for a normal graph `s'(x) = u(x)` in `ℍ^4` (`ds^2 = (ds')^2 + e^{2 s' / L} |dx|^2`), given
/// `(u, grad u, Hess u)`.
pub fn exact_nonlinear_gauss_codazzi_scalar(
    l_hyp: f64,
    u: f64,
    grad: [f64; 3],
    hess: [[f64; 3]; 3],
) -> (f64, f64, f64, [[f64; 3]; 3]) {
    let e2 = (2.0 * u / l_hyp).exp();
    let e_neg2 = (-2.0 * u / l_hyp).exp();
    let grad_sq = grad[0] * grad[0] + grad[1] * grad[1] + grad[2] * grad[2];
    let w = (1.0 + e_neg2 * grad_sq).sqrt();

    let mut h_mat = Matrix3::<f64>::zeros();
    let mut k_mat = Matrix3::<f64>::zeros();
    for i in 0..3 {
        for j in 0..3 {
            let delta = if i == j { 1.0 } else { 0.0 };
            h_mat[(i, j)] = e2 * delta + grad[i] * grad[j];
            k_mat[(i, j)] =
                ((1.0 / l_hyp) * e2 * delta + (2.0 / l_hyp) * grad[i] * grad[j] - hess[i][j]) / w;
        }
    }
    let h_inv = h_mat.try_inverse().expect("induced metric h is SPD");
    let shape = h_inv * k_mat;
    let mean_h = shape.trace();
    let k_sq = (&shape * &shape).trace();
    let r_scalar = -6.0 / (l_hyp * l_hyp) + mean_h * mean_h - k_sq;
    let mut k_arr = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            k_arr[i][j] = k_mat[(i, j)];
        }
    }
    (r_scalar, mean_h, k_sq, k_arr)
}

/// Exact totally geodesic `ℍ^3` hemisphere check (`e^{-2u/L} = (R_0^2 - |x|^2)/L^2`):
/// verifies `K_{ij} = 0` and `R^{(3)} = -6 / L^2` identically.
#[derive(Debug, Clone, Serialize)]
pub struct TotallyGeodesicCheckReport {
    pub l_hyp: f64,
    pub hemisphere_radius: f64,
    pub test_point: [f64; 3],
    pub max_abs_k_entry: f64,
    pub scalar_curvature: f64,
    pub expected_scalar_curvature: f64,
    pub scalar_curvature_error: f64,
}

fn run_totally_geodesic_check() -> TotallyGeodesicCheckReport {
    let l_hyp: f64 = 1.5;
    let r0: f64 = 3.0;
    let x: [f64; 3] = [0.4, -0.7, 0.5];
    let r_sq = x[0] * x[0] + x[1] * x[1] + x[2] * x[2];
    let e_neg2 = (r0 * r0 - r_sq) / (l_hyp * l_hyp);
    let e2 = 1.0 / e_neg2;
    let u = -0.5 * l_hyp * e_neg2.ln();
    let grad = [x[0] * e2 / l_hyp, x[1] * e2 / l_hyp, x[2] * e2 / l_hyp];
    let mut hess = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let delta = if i == j { 1.0 } else { 0.0 };
            hess[i][j] = (e2 / l_hyp) * delta + (2.0 / l_hyp) * grad[i] * grad[j];
        }
    }
    let (r_s, _, _, k_arr) = exact_nonlinear_gauss_codazzi_scalar(l_hyp, u, grad, hess);
    let mut max_k = 0.0_f64;
    for row in &k_arr {
        for &v in row {
            max_k = max_k.max(v.abs());
        }
    }
    let expected = -6.0 / (l_hyp * l_hyp);
    TotallyGeodesicCheckReport {
        l_hyp,
        hemisphere_radius: r0,
        test_point: x,
        max_abs_k_entry: max_k,
        scalar_curvature: r_s,
        expected_scalar_curvature: expected,
        scalar_curvature_error: (r_s - expected).abs(),
    }
}

/// Evaluates `u(x) = amp * cos(k · x)` and its exact gradient and Hessian.
fn wave_eval(amp: f64, k: [f64; 3], x: [f64; 3]) -> (f64, [f64; 3], [[f64; 3]; 3]) {
    let phase = k[0] * x[0] + k[1] * x[1] + k[2] * x[2];
    let c = phase.cos();
    let s = phase.sin();
    let u = amp * c;
    let grad = [-amp * s * k[0], -amp * s * k[1], -amp * s * k[2]];
    let mut hess = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            hess[i][j] = -amp * c * k[i] * k[j];
        }
    }
    (u, grad, hess)
}

/// Discrete 3D stencils normalized to identical nearest-neighbor spacing `a = 1.0`:
/// - `z3`: 6 nearest neighbors `±e_i` (spacing `1.0`)
/// - `d3_nn`: 12 nearest neighbors `(1/√2)(±e_i ± e_j)` (spacing `1.0`)
/// - `d3_iso18`: 12 NN with weight `8` + 6 NNN `(1/√2)(±2 e_i)` with weight `1` (exact rank-4 O(3) isotropic!)
fn d3_nn_vectors() -> Vec<[f64; 3]> {
    let s = std::f64::consts::FRAC_1_SQRT_2;
    let mut v = Vec::with_capacity(12);
    for a in 0..3 {
        for b in (a + 1)..3 {
            for &sa in &[1.0, -1.0] {
                for &sb in &[1.0, -1.0] {
                    let mut p = [0.0; 3];
                    p[a] = sa * s;
                    p[b] = sb * s;
                    v.push(p);
                }
            }
        }
    }
    v
}

fn d3_nnn_vectors() -> Vec<[f64; 3]> {
    let s = std::f64::consts::SQRT_2; // 2 / sqrt(2)
    vec![
        [s, 0.0, 0.0],
        [-s, 0.0, 0.0],
        [0.0, s, 0.0],
        [0.0, -s, 0.0],
        [0.0, 0.0, s],
        [0.0, 0.0, -s],
    ]
}

fn z3_nn_vectors() -> Vec<[f64; 3]> {
    vec![
        [1.0, 0.0, 0.0],
        [-1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
        [0.0, -1.0, 0.0],
        [0.0, 0.0, 1.0],
        [0.0, 0.0, -1.0],
    ]
}

/// Computes the discrete Laplacian `(Δ_h u)(0)` for `u(x) = amp * cos(k · x)` using the exact
/// cancellation-free identity `cos(k · v) - 1 = -2 sin^2((k · v) / 2)`.
fn discrete_laplacian_cos_at_origin(
    amp: f64,
    k: [f64; 3],
    vecs_and_weights: &[([f64; 3], f64)],
) -> f64 {
    let mut norm_xx = 0.0;
    let mut sum = 0.0;
    for &(v, w) in vecs_and_weights {
        norm_xx += w * v[0] * v[0];
        let half_kv = 0.5 * (k[0] * v[0] + k[1] * v[1] + k[2] * v[2]);
        let s = half_kv.sin();
        sum += w * (-2.0 * amp * s * s);
    }
    (2.0 / norm_xx) * sum
}

/// Computes discrete gradient and Hessian of `f` on `ℤ^3` (central 2nd-order finite differences with spacing `h = 1.0`)
/// and on `D_3` / FCC (exact least-squares / symmetric stencil on the 12 NN vectors of length `1.0`).
fn discrete_grad_hess_z3<F: Fn([f64; 3]) -> f64>(f: &F, x: [f64; 3]) -> ([f64; 3], [[f64; 3]; 3]) {
    let u0 = f(x);
    let mut grad = [0.0; 3];
    let mut hess = [[0.0; 3]; 3];
    for i in 0..3 {
        let mut xp = x;
        let mut xm = x;
        xp[i] += 1.0;
        xm[i] -= 1.0;
        grad[i] = 0.5 * (f(xp) - f(xm));
        hess[i][i] = f(xp) - 2.0 * u0 + f(xm);
    }
    for i in 0..3 {
        for j in (i + 1)..3 {
            let mut xpp = x;
            let mut xpm = x;
            let mut xmp = x;
            let mut xmm = x;
            xpp[i] += 1.0;
            xpp[j] += 1.0;
            xpm[i] += 1.0;
            xpm[j] -= 1.0;
            xmp[i] -= 1.0;
            xmp[j] += 1.0;
            xmm[i] -= 1.0;
            xmm[j] -= 1.0;
            let hij = 0.25 * (f(xpp) - f(xpm) - f(xmp) + f(xmm));
            hess[i][j] = hij;
            hess[j][i] = hij;
        }
    }
    (grad, hess)
}

/// Discrete gradient and Hessian on the 3D `D_3` / FCC lattice (`12` NN of length `a = 1`, i.e. `s = 1/√2`):
/// - Gradient: `g_i = (1 / 4) ∑_{v ∈ NN} v_i u(x + v)` (exact since `∑ v_i v_j = 4 δ_{ij}`).
/// - Off-diagonal Hessian `H_{ij}` (`i ≠ j`): uses the 4 NN in the `(i, j)` plane `±s e_i ± s e_j`:
///   `H_{ij} = (u(++ ) - u(+-) - u(-+) + u(--)) / (4 s^2) = (1/2) (u(++) - u(+-) - u(-+) + u(--))`.
/// - Diagonal Hessian `H_{ii}`: from the three planar sums
///   `S_{ab} = ∑_{±,±} (u(x ± s e_a ± s e_b) - u(x)) = 4 s^2 (1/2) (H_{aa} + H_{bb}) + O(a^2) = H_{aa} + H_{bb} + O(a^2)`
///   (since `s^2 = 1/2`), giving `H_{00} = (S_{01} + S_{02} - S_{12}) / 2`, etc., with exact trace
///   `H_{00} + H_{11} + H_{22} = (S_{01} + S_{02} + S_{12}) / 2 = (1/2) ∑_{v ∈ NN} (u(x + v) - u(x)) = Δ_{D3}^{12} u`.
fn discrete_grad_hess_d3<F: Fn([f64; 3]) -> f64>(f: &F, x: [f64; 3]) -> ([f64; 3], [[f64; 3]; 3]) {
    let s = std::f64::consts::FRAC_1_SQRT_2;
    let u0 = f(x);
    let nn = d3_nn_vectors();
    let mut grad = [0.0; 3];
    for &v in &nn {
        let val = f([x[0] + v[0], x[1] + v[1], x[2] + v[2]]);
        for i in 0..3 {
            grad[i] += 0.25 * v[i] * val;
        }
    }
    let plane_sum = |a: usize, b: usize| -> (f64, f64) {
        let mut pp = x;
        let mut pm = x;
        let mut mp = x;
        let mut mm = x;
        pp[a] += s;
        pp[b] += s;
        pm[a] += s;
        pm[b] -= s;
        mp[a] -= s;
        mp[b] += s;
        mm[a] -= s;
        mm[b] -= s;
        let fpp = f(pp);
        let fpm = f(pm);
        let fmp = f(mp);
        let fmm = f(mm);
        let s_ab = (fpp - u0) + (fpm - u0) + (fmp - u0) + (fmm - u0);
        let h_ab = 0.5 * (fpp - fpm - fmp + fmm);
        (s_ab, h_ab)
    };
    let (s01, h01) = plane_sum(0, 1);
    let (s02, h02) = plane_sum(0, 2);
    let (s12, h12) = plane_sum(1, 2);
    let mut hess = [[0.0; 3]; 3];
    hess[0][0] = 0.5 * (s01 + s02 - s12);
    hess[1][1] = 0.5 * (s01 + s12 - s02);
    hess[2][2] = 0.5 * (s02 + s12 - s01);
    hess[0][1] = h01;
    hess[1][0] = h01;
    hess[0][2] = h02;
    hess[2][0] = h02;
    hess[1][2] = h12;
    hess[2][1] = h12;
    (grad, hess)
}

#[derive(Debug, Clone, Serialize)]
pub struct GaussCodazziScalingRow {
    pub r_curv_over_a: f64,
    pub exact_nonlinear_r_axial: f64,
    pub exact_nonlinear_r_body_diag: f64,
    pub z3_nonlinear_gc_rel_err_axial: f64,
    pub d3_nn_nonlinear_gc_rel_err_axial: f64,
    pub z3_linearized_iso_anisotropy: f64,
    pub d3_nn_linearized_iso_anisotropy: f64,
    pub d3_iso18_linearized_iso_anisotropy: f64,
    pub ratio_d3_nn_over_z3_anisotropy: f64,
    pub ratio_d3_iso18_over_z3_anisotropy: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct JacobiStabilityRow {
    pub r_curv_over_a: usize,
    /// Matched physical IR wavelength `P = 2 R_curv` (with nearest-neighbor spacing `a = 1`),
    /// giving `k_min = (2π / P, 0, 0)`. This is exact on a periodic `Z^3` torus of side `P`
    /// and matches the same physical IR wavelength on the infinite `D_3` / FCC lattice
    /// (whose commensurate periodic cubic tori at `a = 1` have physical side `N * sqrt(2)`).
    pub matched_ir_wavelength_p: usize,
    pub z3_horosphere_lambda0: f64,
    pub z3_horosphere_lambda1: f64,
    pub d3_horosphere_lambda0: f64,
    pub d3_horosphere_lambda1: f64,
    pub d3_iso18_horosphere_lambda0: f64,
    pub d3_iso18_horosphere_lambda1: f64,
    pub equidistant_kappa: f64,
    pub equidistant_mass_gap: f64,
    pub d3_equidistant_lambda0: f64,
    pub zero_tachyonic_modes_horosphere: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectMatrixJacobiCheck {
    pub grid_n: usize,
    pub z3_physical_side_length: f64,
    pub d3_physical_side_length: f64,
    pub d3_site_count: usize,
    pub z3_site_count: usize,
    pub d3_lowest_eigs: Vec<f64>,
    pub z3_lowest_eigs: Vec<f64>,
    pub d3_matches_bloch_max_err: f64,
    pub z3_matches_bloch_max_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HorosphereAuditReport {
    pub totally_geodesic_check: TotallyGeodesicCheckReport,
    pub gauss_codazzi_scaling: Vec<GaussCodazziScalingRow>,
    pub slope_z3_nonlinear_gc: f64,
    pub slope_d3_nn_nonlinear_gc: f64,
    pub slope_z3_anisotropy: f64,
    pub slope_d3_nn_anisotropy: f64,
    pub slope_d3_iso18_anisotropy: f64,
    pub jacobi_stability_scaling: Vec<JacobiStabilityRow>,
    pub direct_matrix_jacobi_check: DirectMatrixJacobiCheck,
}

fn log_log_slope(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {
    (y2.ln() - y1.ln()) / (x2.ln() - x1.ln())
}

/// Builds the exact dense graph Laplacian on a periodic 3D `D_3` / FCC lattice (`4 * n^3 / 2`?
/// Specifically all integer `(x, y, z) ∈ {0..2n-1}^3` with `x + y + z` even, scaled by `1/√2`
/// so nearest-neighbor distance is `a = 1.0` -> `4 n^3` sites for `2n` cube, or `n^3/2` for even `n`!).
fn run_direct_matrix_jacobi_check() -> DirectMatrixJacobiCheck {
    let n = 4_usize; // periodic cube {0..3}^3: Z^3 has 64 sites, D_3 (even parity) has 32 sites
    let mut z3_mat = vec![0.0_f64; 64 * 64];
    let z3_idx = |x: usize, y: usize, z: usize| (x * n + y) * n + z;
    for x in 0..n {
        for y in 0..n {
            for z in 0..n {
                let i = z3_idx(x, y, z);
                let nbrs = [
                    ((x + 1) % n, y, z),
                    ((x + n - 1) % n, y, z),
                    (x, (y + 1) % n, z),
                    (x, (y + n - 1) % n, z),
                    (x, y, (z + 1) % n),
                    (x, y, (z + n - 1) % n),
                ];
                z3_mat[i * 64 + i] = 6.0;
                for (nx, ny, nz) in nbrs {
                    let j = z3_idx(nx, ny, nz);
                    z3_mat[i * 64 + j] -= 1.0;
                }
            }
        }
    }
    let (z3_eigs, _) = symmetric_eigen_sorted(64, &z3_mat);

    // D_3 sites: (x, y, z) in {0..3}^3 with (x + y + z) % 2 == 0 -> 32 sites; NN distance = sqrt(2) in integer coords,
    // scaled by 1/sqrt(2) -> physical spacing a = 1.0, so Laplacian normalization is (2 / 4) = 0.5 per NN step.
    let mut d3_sites = Vec::with_capacity(32);
    let mut d3_map = vec![usize::MAX; 64];
    for x in 0..n {
        for y in 0..n {
            for z in 0..n {
                if (x + y + z) % 2 == 0 {
                    let idx = d3_sites.len();
                    d3_sites.push((x, y, z));
                    d3_map[z3_idx(x, y, z)] = idx;
                }
            }
        }
    }
    assert_eq!(d3_sites.len(), 32);
    let nn_offsets: [(isize, isize, isize); 12] = [
        (1, 1, 0),
        (1, -1, 0),
        (-1, 1, 0),
        (-1, -1, 0),
        (1, 0, 1),
        (1, 0, -1),
        (-1, 0, 1),
        (-1, 0, -1),
        (0, 1, 1),
        (0, 1, -1),
        (0, -1, 1),
        (0, -1, -1),
    ];
    let mut d3_mat = vec![0.0_f64; 32 * 32];
    for (i, &(x, y, z)) in d3_sites.iter().enumerate() {
        d3_mat[i * 32 + i] += 0.5 * 12.0;
        for &(dx, dy, dz) in &nn_offsets {
            let nx = (x as isize + dx).rem_euclid(n as isize) as usize;
            let ny = (y as isize + dy).rem_euclid(n as isize) as usize;
            let nz = (z as isize + dz).rem_euclid(n as isize) as usize;
            let j = d3_map[z3_idx(nx, ny, nz)];
            d3_mat[i * 32 + j] -= 0.5;
        }
    }
    let (d3_eigs, _) = symmetric_eigen_sorted(32, &d3_mat);

    // Cross-check against exact Bloch formula:
    // Z^3: λ(k) = ∑_{i=0}^2 4 sin^2(k_i / 2) for k_i = 2π m_i / n
    // D_3: λ(k) = 0.5 * ∑_{v ∈ NN} (1 - cos(k · v)) with k_i = 2π m_i / (n / √2), v = (1/√2)(±1,±1,0)
    //      equivalently in integer coordinates k_int = 2π m / n (modulo (π, π, π) BZ quotient -> 32 modes):
    let mut z3_bloch = Vec::with_capacity(64);
    for mx in 0..n {
        for my in 0..n {
            for mz in 0..n {
                let kx = 2.0 * PI * mx as f64 / n as f64;
                let ky = 2.0 * PI * my as f64 / n as f64;
                let kz = 2.0 * PI * mz as f64 / n as f64;
                let lam = 2.0 * (3.0 - kx.cos() - ky.cos() - kz.cos());
                z3_bloch.push(lam);
            }
        }
    }
    z3_bloch.sort_by(f64::total_cmp);
    let z3_err = z3_eigs
        .iter()
        .zip(z3_bloch.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max);

    // D_3 reciprocal lattice is BCC; quotient of {0..3}^3 by shift (2, 2, 2) gives 32 distinct modes:
    let mut d3_bloch = Vec::with_capacity(32);
    for mx in 0..n {
        for my in 0..n {
            for mz in 0..n {
                // Canonical representative between (mx, my, mz) and (mx+2, my+2, mz+2) mod 4
                let shifted = ((mx + 2) % n, (my + 2) % n, (mz + 2) % n);
                if (mx, my, mz) < shifted {
                    let kx = 2.0 * PI * mx as f64 / n as f64;
                    let ky = 2.0 * PI * my as f64 / n as f64;
                    let kz = 2.0 * PI * mz as f64 / n as f64;
                    let lam = 2.0
                        * (3.0
                            - kx.cos() * ky.cos()
                            - kx.cos() * kz.cos()
                            - ky.cos() * kz.cos());
                    d3_bloch.push(lam);
                }
            }
        }
    }
    assert_eq!(d3_bloch.len(), 32);
    d3_bloch.sort_by(f64::total_cmp);
    let d3_err = d3_eigs
        .iter()
        .zip(d3_bloch.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max);

    DirectMatrixJacobiCheck {
        grid_n: n,
        z3_physical_side_length: n as f64,
        d3_physical_side_length: (n as f64) * std::f64::consts::FRAC_1_SQRT_2,
        d3_site_count: 32,
        z3_site_count: 64,
        d3_lowest_eigs: d3_eigs[..6].to_vec(),
        z3_lowest_eigs: z3_eigs[..6].to_vec(),
        d3_matches_bloch_max_err: d3_err,
        z3_matches_bloch_max_err: z3_err,
    }
}

/// Runs the complete Pillar 3 audit: exact nonlinear Gauss-Codazzi truncation scaling,
/// `O((a/R)^2)` vs `O((a/R)^4)` directional isotropy comparison, and CMC Jacobi stability.
pub fn run_horosphere_audit() -> HorosphereAuditReport {
    let totally_geodesic_check = run_totally_geodesic_check();
    let l_hyp = 1.0_f64;

    let z3_stencil: Vec<([f64; 3], f64)> = z3_nn_vectors().into_iter().map(|v| (v, 1.0)).collect();
    let d3_nn_stencil: Vec<([f64; 3], f64)> =
        d3_nn_vectors().into_iter().map(|v| (v, 1.0)).collect();
    let mut d3_iso18_stencil: Vec<([f64; 3], f64)> =
        d3_nn_vectors().into_iter().map(|v| (v, 8.0)).collect();
    d3_iso18_stencil.extend(d3_nnn_vectors().into_iter().map(|v| (v, 1.0)));

    // Non-symmetric generic point x_0 so both grad u and Hess u are strictly nonzero
    let x0 = [0.37, -0.53, 0.29];
    let r_grid = [4.0_f64, 8.0, 16.0, 32.0, 64.0];
    let mut scaling_rows = Vec::with_capacity(r_grid.len());

    let inv_sqrt3 = (1.0_f64 / 3.0).sqrt();

    for &r_curv in &r_grid {
        let k_mag = 1.0 / r_curv;
        // Fix small slope amp * k_mag = 0.05 so nonlinear and linear terms are both well-conditioned
        let amp = 0.05 * r_curv;

        let k_ax = [k_mag, 0.0, 0.0];
        let k_bd = [k_mag * inv_sqrt3, k_mag * inv_sqrt3, k_mag * inv_sqrt3];

        let f_ax = |p: [f64; 3]| amp * (k_ax[0] * p[0] + k_ax[1] * p[1] + k_ax[2] * p[2]).cos();

        let (u_ax, g_ax, h_ax) = wave_eval(amp, k_ax, x0);
        let (u_bd, g_bd, h_bd) = wave_eval(amp, k_bd, x0);

        let (r_exact_ax, _, _, _) = exact_nonlinear_gauss_codazzi_scalar(l_hyp, u_ax, g_ax, h_ax);
        let (r_exact_bd, _, _, _) = exact_nonlinear_gauss_codazzi_scalar(l_hyp, u_bd, g_bd, h_bd);

        let (gz_ax, hz_ax) = discrete_grad_hess_z3(&f_ax, x0);
        let (rz_ax, _, _, _) = exact_nonlinear_gauss_codazzi_scalar(l_hyp, u_ax, gz_ax, hz_ax);

        let (gd_ax, hd_ax) = discrete_grad_hess_d3(&f_ax, x0);
        let (rd_ax, _, _, _) = exact_nonlinear_gauss_codazzi_scalar(l_hyp, u_ax, gd_ax, hd_ax);

        let z3_rel_err = (rz_ax - r_exact_ax).abs() / r_exact_ax.abs();
        let d3_rel_err = (rd_ax - r_exact_ax).abs() / r_exact_ax.abs();

        // Linearized Gauss-Codazzi δR = -(4 / L) Δ u evaluated at origin x = 0 (where cos(k·0) = 1
        // so both k_ax and k_bd have IDENTICAL exact δR = +(4 / L) amp * k_mag^2!):
        let delta_r_exact = (4.0 / l_hyp) * amp * k_mag * k_mag;

        let dr_z3_ax = -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_ax, &z3_stencil);
        let dr_z3_bd = -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_bd, &z3_stencil);
        let iso_z3 = (dr_z3_ax - dr_z3_bd).abs() / delta_r_exact;

        let dr_d3_ax = -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_ax, &d3_nn_stencil);
        let dr_d3_bd = -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_bd, &d3_nn_stencil);
        let iso_d3 = (dr_d3_ax - dr_d3_bd).abs() / delta_r_exact;

        let dr_18_ax =
            -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_ax, &d3_iso18_stencil);
        let dr_18_bd =
            -(4.0 / l_hyp) * discrete_laplacian_cos_at_origin(amp, k_bd, &d3_iso18_stencil);
        let iso_18 = (dr_18_ax - dr_18_bd).abs() / delta_r_exact;

        scaling_rows.push(GaussCodazziScalingRow {
            r_curv_over_a: r_curv,
            exact_nonlinear_r_axial: r_exact_ax,
            exact_nonlinear_r_body_diag: r_exact_bd,
            z3_nonlinear_gc_rel_err_axial: z3_rel_err,
            d3_nn_nonlinear_gc_rel_err_axial: d3_rel_err,
            z3_linearized_iso_anisotropy: iso_z3,
            d3_nn_linearized_iso_anisotropy: iso_d3,
            d3_iso18_linearized_iso_anisotropy: iso_18,
            ratio_d3_nn_over_z3_anisotropy: iso_d3 / iso_z3,
            ratio_d3_iso18_over_z3_anisotropy: iso_18 / iso_z3,
        });
    }

    // Asymptotic log-log convergence slopes between R = 32 and R = 64 (h = 1/R -> 1/64 vs 1/32)
    let r_a = &scaling_rows[3]; // R = 32
    let r_b = &scaling_rows[4]; // R = 64
    let h_a = 1.0 / r_a.r_curv_over_a;
    let h_b = 1.0 / r_b.r_curv_over_a;

    let slope_z3_gc = log_log_slope(
        h_a,
        r_a.z3_nonlinear_gc_rel_err_axial,
        h_b,
        r_b.z3_nonlinear_gc_rel_err_axial,
    );
    let slope_d3_gc = log_log_slope(
        h_a,
        r_a.d3_nn_nonlinear_gc_rel_err_axial,
        h_b,
        r_b.d3_nn_nonlinear_gc_rel_err_axial,
    );
    let slope_z3_iso = log_log_slope(
        h_a,
        r_a.z3_linearized_iso_anisotropy,
        h_b,
        r_b.z3_linearized_iso_anisotropy,
    );
    let slope_d3_iso = log_log_slope(
        h_a,
        r_a.d3_nn_linearized_iso_anisotropy,
        h_b,
        r_b.d3_nn_linearized_iso_anisotropy,
    );
    let slope_18_iso = log_log_slope(
        h_a,
        r_a.d3_iso18_linearized_iso_anisotropy,
        h_b,
        r_b.d3_iso18_linearized_iso_anisotropy,
    );

    // Infinite-lattice Bloch dispersion of the discrete CMC Jacobi operator J_h = L_h - q_J(κ) I
    // evaluated at matched physical IR wavevector k_min = (2π / P, 0, 0) with wavelength P = 2 R_curv
    // (exact on periodic Z^3 tori of side P, and matching the same IR wavelength P on D_3 / FCC,
    // whose commensurate periodic cubic tori at nearest-neighbor spacing a = 1 have side N * sqrt(2)).
    let mut jacobi_rows = Vec::with_capacity(5);
    for &r_int in &[4_usize, 8, 16, 32, 64] {
        let m = 2 * r_int; // matched physical IR wavelength P = m * a (a = 1)
        let k_min = 2.0 * PI / (m as f64);
        // Lowest nonzero mode k = (k_min, 0, 0) on Z^3, D_3 (12-NN), and D_3 (18-pt isotropic)
        let lam1_z3 = 4.0 * (0.5 * k_min).sin().powi(2);
        // For D_3 12-NN with physical spacing a = 1 (s = 1/sqrt(2)):
        // λ(k) = (2 / 4) * ∑_{v ∈ NN} (1 - cos(k · v)). For k = (k_min, 0, 0), 8 vectors have |k·v| = k_min / √2:
        let lam1_d3 = 4.0 * (1.0 - (k_min * std::f64::consts::FRAC_1_SQRT_2).cos());
        // For D_3 18-pt (8 NN + 1 NNN): norm_xx = 8 * 4 + 1 * 4 = 36 -> 2 / 36 = 1/18:
        // At k = (k_min, 0, 0): 8 NN have |k·v| = k_min/√2 (weight 8), 2 NNN have |k·w| = √2 k_min (weight 1):
        let lam1_18 = (1.0 / 18.0)
            * (8.0 * 8.0 * (1.0 - (k_min * std::f64::consts::FRAC_1_SQRT_2).cos())
                + 2.0 * (1.0 - (k_min * std::f64::consts::SQRT_2).cos()));

        // Equidistant slice κ = -1 / (2 R_curv) ∈ (-2/L, 0): q_J = 3(κ^2 + 2κ/L) < 0 -> mass gap = -q_J > 0
        let kappa_eq = -1.0 / (2.0 * r_int as f64);
        let q_j_eq = 3.0 * (kappa_eq * kappa_eq + 2.0 * kappa_eq / l_hyp);
        let mass_gap = -q_j_eq;

        jacobi_rows.push(JacobiStabilityRow {
            r_curv_over_a: r_int,
            matched_ir_wavelength_p: m,
            z3_horosphere_lambda0: 0.0,
            z3_horosphere_lambda1: lam1_z3,
            d3_horosphere_lambda0: 0.0,
            d3_horosphere_lambda1: lam1_d3,
            d3_iso18_horosphere_lambda0: 0.0,
            d3_iso18_horosphere_lambda1: lam1_18,
            equidistant_kappa: kappa_eq,
            equidistant_mass_gap: mass_gap,
            d3_equidistant_lambda0: mass_gap,
            zero_tachyonic_modes_horosphere: lam1_z3 > 0.0 && lam1_d3 > 0.0 && lam1_18 > 0.0,
        });
    }

    let direct_matrix_jacobi_check = run_direct_matrix_jacobi_check();

    HorosphereAuditReport {
        totally_geodesic_check,
        gauss_codazzi_scaling: scaling_rows,
        slope_z3_nonlinear_gc: slope_z3_gc,
        slope_d3_nn_nonlinear_gc: slope_d3_gc,
        slope_z3_anisotropy: slope_z3_iso,
        slope_d3_nn_anisotropy: slope_d3_iso,
        slope_d3_iso18_anisotropy: slope_18_iso,
        jacobi_stability_scaling: jacobi_rows,
        direct_matrix_jacobi_check,
    }
}
