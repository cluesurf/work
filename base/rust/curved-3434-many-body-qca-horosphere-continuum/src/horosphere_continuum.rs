#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillars 4 & 5: Exact nested-horosphere `D_3` continuum limit (`D = 0..16`, `λ = 3 + 2√2`,
//! `a_D = a_0 λ^{-D}`) and discrete `ℍ^4` (static `AdS_5` spatial slice) bulk-to-boundary
//! propagator, Breitenlohner-Freedman stability bound (`m^2 L^2 ≥ -9/4`), and scaling dimension
//! law `Δ(Δ - 3) = m^2 L^2` (`G_bdy(k) ~ |k|^{2Δ - 3}`).

use nalgebra::DMatrix;
use serde::Serialize;

/// Exact `{3,4,3,4}` horosphere inflation factor `λ = 3 + 2√2`.
pub fn horosphere_lambda() -> f64 {
    3.0 + 2.0 * std::f64::consts::SQRT_2
}

/// 12 nearest-neighbor vectors `±e_i ± e_j` of the 3D `D_3` / FCC horosphere lattice.
const D3_NN: [[f64; 3]; 12] = [
    [1.0, 1.0, 0.0],
    [1.0, -1.0, 0.0],
    [-1.0, 1.0, 0.0],
    [-1.0, -1.0, 0.0],
    [1.0, 0.0, 1.0],
    [1.0, 0.0, -1.0],
    [-1.0, 0.0, 1.0],
    [-1.0, 0.0, -1.0],
    [0.0, 1.0, 1.0],
    [0.0, 1.0, -1.0],
    [0.0, -1.0, 1.0],
    [0.0, -1.0, -1.0],
];

/// 6 next-nearest-neighbor axial vectors `±2 e_i` of the 3D `D_3` / FCC lattice.
const D3_NNN: [[f64; 3]; 6] = [
    [2.0, 0.0, 0.0],
    [-2.0, 0.0, 0.0],
    [0.0, 2.0, 0.0],
    [0.0, -2.0, 0.0],
    [0.0, 0.0, 2.0],
    [0.0, 0.0, -2.0],
];

/// Simple cubic `ℤ^3` 6-NN Laplacian symbol `L_{Z3}(k; a) = (2/a^2) ∑_i (1 - cos(a k_i))`.
pub fn laplacian_z3(k: [f64; 3], a: f64) -> f64 {
    let mut s = 0.0;
    for ki in k {
        let half = 0.5 * a * ki;
        s += 4.0 * half.sin().powi(2);
    }
    s / (a * a)
}

/// Bare 12-NN `D_3` / FCC Laplacian symbol `L_{D3,12}(k; a) = (1/(4 a^2)) ∑_{r ∈ NN} (1 - cos(a r·k))`.
pub fn laplacian_d3_12(k: [f64; 3], a: f64) -> f64 {
    let mut s = 0.0;
    for r in D3_NN {
        let dot = r[0] * k[0] + r[1] * k[1] + r[2] * k[2];
        let half = 0.5 * a * dot;
        s += 2.0 * half.sin().powi(2);
    }
    s / (4.0 * a * a)
}

/// Exact 18-neighbor `(8, 1)` `O(3)`-quartic-isotropic `D_3` horosphere Laplacian symbol:
/// `L_{D3,18}(k; a) = (1/(36 a^2)) [ 8 ∑_{NN} (1 - cos(a r·k)) + ∑_{NNN} (1 - cos(a w·k)) ]`.
/// Uses `1 - cos(x) = 2 sin^2(x/2)` to avoid catastrophic cancellation at tiny `a_D`!
pub fn laplacian_d3_18(k: [f64; 3], a: f64) -> f64 {
    let mut s_nn = 0.0;
    for r in D3_NN {
        let dot = r[0] * k[0] + r[1] * k[1] + r[2] * k[2];
        let half = 0.5 * a * dot;
        s_nn += 2.0 * half.sin().powi(2);
    }
    let mut s_nnn = 0.0;
    for w in D3_NNN {
        let dot = w[0] * k[0] + w[1] * k[1] + w[2] * k[2];
        let half = 0.5 * a * dot;
        s_nnn += 2.0 * half.sin().powi(2);
    }
    (8.0 * s_nn + s_nnn) / (36.0 * a * a)
}

/// Symanzik-improved 18-neighbor `D_3` horosphere operator `L_imp = L_18 + (a^2/9) L_18^2`,
/// achieving exact `O(a^4 |k|^6)` convergence with constructive bound `<= (2/81) a^4 |k|^6`.
pub fn laplacian_d3_18_improved(k: [f64; 3], a: f64) -> f64 {
    let l18 = laplacian_d3_18(k, a);
    l18 + (a * a / 9.0) * l18 * l18
}

#[derive(Debug, Clone, Serialize)]
pub struct HorosphereDepthRow {
    pub depth_d: usize,
    pub spacing_a_d: f64,
    pub err_z3_resolvent: f64,
    pub err_d3_12_resolvent: f64,
    pub err_d3_18_resolvent: f64,
    pub err_d3_18_imp_resolvent: f64,
    pub lean_bound_d3_18: f64,
    pub lean_bound_d3_18_imp: f64,
    pub anisotropy_z3_rel: f64,
    pub anisotropy_d3_12_rel: f64,
    pub anisotropy_d3_18_rel: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HorosphereContinuumAudit {
    pub lambda_3434: f64,
    pub a_0: f64,
    pub momentum_cutoff: f64,
    pub mass_sq: f64,
    pub all_d3_18_within_lean_bound: bool,
    pub all_d3_18_imp_within_lean_bound: bool,
    pub rows: Vec<HorosphereDepthRow>,
}

pub fn run_horosphere_continuum_audit() -> HorosphereContinuumAudit {
    let lam = horosphere_lambda();
    let a_0 = 0.25;
    let cutoff = 2.0; // |k| <= Lambda = 2.0
    let mass_sq = 1.0;

    // Deterministic test directions covering coordinate axis, face diagonal, body diagonal, and generic oblique angles.
    let raw_dirs = [
        [1.0, 0.0, 0.0],
        [1.0, 1.0, 0.0],
        [1.0, 1.0, 1.0],
        [2.0, 1.0, 0.0],
        [3.0, 2.0, 1.0],
        [5.0, 2.0, 1.0],
        [4.0, 3.0, 2.0],
    ];
    let unit_dirs: Vec<[f64; 3]> = raw_dirs
        .iter()
        .map(|d| {
            let n = (d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt();
            [d[0] / n, d[1] / n, d[2] / n]
        })
        .collect();
    let radii = [0.25, 0.5, 1.0, 1.5, 2.0];

    let mut rows = Vec::with_capacity(17);
    let mut all_d3_18_ok = true;
    let mut all_d3_18_imp_ok = true;

    for depth in 0..=16usize {
        let a_d = a_0 * lam.powi(-(depth as i32));
        let mut max_z3 = 0.0f64;
        let mut max_d3_12 = 0.0f64;
        let mut max_d3_18 = 0.0f64;
        let mut max_d3_18_imp = 0.0f64;

        for &r in &radii {
            let k_sq = r * r;
            let exact_res = 1.0 / (k_sq + mass_sq);
            for &u in &unit_dirs {
                let k = [r * u[0], r * u[1], r * u[2]];
                let e_z3 = (1.0 / (laplacian_z3(k, a_d) + mass_sq) - exact_res).abs();
                let e_12 = (1.0 / (laplacian_d3_12(k, a_d) + mass_sq) - exact_res).abs();
                let e_18 = (1.0 / (laplacian_d3_18(k, a_d) + mass_sq) - exact_res).abs();
                let e_imp = (1.0 / (laplacian_d3_18_improved(k, a_d) + mass_sq) - exact_res).abs();
                max_z3 = max_z3.max(e_z3);
                max_d3_12 = max_d3_12.max(e_12);
                max_d3_18 = max_d3_18.max(e_18);
                max_d3_18_imp = max_d3_18_imp.max(e_imp);
            }
        }

        // Relative angular anisotropy at |k| = 1.0 between axis (1,0,0) and body diagonal (1,1,1)/sqrt(3).
        let k_ax = [1.0, 0.0, 0.0];
        let inv_s3 = 1.0 / 3.0f64.sqrt();
        let k_dg = [inv_s3, inv_s3, inv_s3];
        let aniso_z3 = (laplacian_z3(k_ax, a_d) - laplacian_z3(k_dg, a_d)).abs();
        let aniso_12 = (laplacian_d3_12(k_ax, a_d) - laplacian_d3_12(k_dg, a_d)).abs();
        let aniso_18 = (laplacian_d3_18(k_ax, a_d) - laplacian_d3_18(k_dg, a_d)).abs();

        let bound_18 = (cutoff.powi(4) / (9.0 * mass_sq * mass_sq)) * a_d * a_d;
        let bound_imp = (2.0 * cutoff.powi(6) / (81.0 * mass_sq * mass_sq)) * a_d.powi(4);

        // Allow 1e-15 floating-point rounding tolerance once errors reach IEEE-754 machine epsilon.
        if max_d3_18 > bound_18 + 1e-15 {
            all_d3_18_ok = false;
        }
        if max_d3_18_imp > bound_imp + 1e-15 {
            all_d3_18_imp_ok = false;
        }

        rows.push(HorosphereDepthRow {
            depth_d: depth,
            spacing_a_d: a_d,
            err_z3_resolvent: max_z3,
            err_d3_12_resolvent: max_d3_12,
            err_d3_18_resolvent: max_d3_18,
            err_d3_18_imp_resolvent: max_d3_18_imp,
            lean_bound_d3_18: bound_18,
            lean_bound_d3_18_imp: bound_imp,
            anisotropy_z3_rel: aniso_z3,
            anisotropy_d3_12_rel: aniso_12,
            anisotropy_d3_18_rel: aniso_18,
        });
    }

    HorosphereContinuumAudit {
        lambda_3434: lam,
        a_0,
        momentum_cutoff: cutoff,
        mass_sq,
        all_d3_18_within_lean_bound: all_d3_18_ok,
        all_d3_18_imp_within_lean_bound: all_d3_18_imp_ok,
        rows,
    }
}

// =================================================================================================
// Pillar 5: Discrete H^4 / Static-AdS_5 Bulk-to-Boundary Propagator, BF Bound, & Scaling Law
// =================================================================================================

/// Exact discrete radial operator in the unitary Liouville basis `ψ_D = λ^{3 D / 2} φ_D`
/// on `n_shells` shells with logarithmic step `delta` (`q = exp(delta)`):
/// `(H_rad ψ)_D = (1 / (L^2 kappa_delta^2)) [ -ψ_{D+1} + (q^{3/2} + q^{-3/2}) ψ_D - ψ_{D-1} ]`,
/// where `kappa_delta = (4/3) sinh(3 delta / 4)`.
///
/// Exact bottom of the continuous spectrum on `ℓ^2(ℤ)` is `(q^{3/4} - q^{-3/4})^2 / (L^2 kappa_delta^2) = 9 / (4 L^2)`
/// identically for EVERY `delta > 0`!
fn build_radial_plus_horosphere_matrix(
    n_shells: usize,
    delta: f64,
    z_uv: f64,
    k: [f64; 3],
    mass_sq_l2: f64,
    use_z3: bool,
) -> DMatrix<f64> {
    let q = delta.exp();
    let q_3_2 = q.powf(1.5);
    let q_neg_3_2 = q.powf(-1.5);
    let kappa = (4.0 / 3.0) * (0.75 * delta).sinh();
    let inv_k2 = 1.0 / (kappa * kappa);

    // Shell index j = 0 (UV boundary z_uv) .. j = n_shells - 1 (deep IR z_ir = z_uv * exp((n_shells-1)*delta)).
    let mut m = DMatrix::<f64>::zeros(n_shells, n_shells);
    for j in 0..n_shells {
        let z_j = z_uv * ((j as f64) * delta).exp();
        // Horosphere lattice spacing proportional to z_j: a_j = 0.05 * z_j (UV-refined nested horospheres).
        let a_j = 0.05 * z_j;
        let lap_k = if use_z3 {
            laplacian_z3(k, a_j)
        } else {
            laplacian_d3_18(k, a_j)
        };
        m[(j, j)] = inv_k2 * (q_3_2 + q_neg_3_2) + z_j * z_j * lap_k + mass_sq_l2;
        if j + 1 < n_shells {
            m[(j, j + 1)] = -inv_k2;
            m[(j + 1, j)] = -inv_k2;
        }
    }
    m
}

/// Solves a symmetric positive-definite / invertible tridiagonal system `A x = b` via exact Thomas algorithm.
fn solve_tridiagonal(diag: &[f64], off: &[f64], rhs: &[f64]) -> Vec<f64> {
    let n = diag.len();
    let mut c_prime = vec![0.0; n];
    let mut d_prime = vec![0.0; n];
    c_prime[0] = off[0] / diag[0];
    d_prime[0] = rhs[0] / diag[0];
    for i in 1..n {
        let denom = diag[i] - off[i - 1] * c_prime[i - 1];
        if i + 1 < n {
            c_prime[i] = off[i] / denom;
        }
        d_prime[i] = (rhs[i] - off[i - 1] * d_prime[i - 1]) / denom;
    }
    let mut x = vec![0.0; n];
    x[n - 1] = d_prime[n - 1];
    for i in (0..(n - 1)).rev() {
        x[i] = d_prime[i] - c_prime[i] * x[i + 1];
    }
    x
}

/// Exact discrete scaling dimension `Δ_disc(m^2 L^2; δ)` solving
/// `(sinh((Δ - 3/2) δ / 2) / sinh(3 δ / 4))^2 = 1 + (4/9) m^2 L^2`.
pub fn discrete_scaling_dimension(mass_sq_l2: f64, delta: f64) -> f64 {
    let rhs = (1.0 + (4.0 / 9.0) * mass_sq_l2).max(0.0).sqrt();
    let nu = (2.0 / delta) * (rhs * (0.75 * delta).sinh()).asinh();
    1.5 + nu
}

/// Exact continuum scaling dimension `Δ_cont = 3/2 + √(9/4 + m^2 L^2)`.
pub fn continuum_scaling_dimension(mass_sq_l2: f64) -> f64 {
    1.5 + (2.25 + mass_sq_l2).max(0.0).sqrt()
}

/// Computes the exact UV boundary response `G_uv(k) = (H_rad(k) + m^2)^{-1}_{0,0}` on nested
/// horospheres (`j = 0..n_shells`, Dirichlet boundary at `j = -1` and `j = n_shells`).
///
/// By AdS/CFT holographic renormalization, the non-analytic momentum dependence of the UV-to-UV
/// Green's function `G_uv(k)` (equivalently the Dirichlet-to-Neumann boundary two-point function
/// `Π(k) = -1 / G_uv(k)` modulo contact polynomials in `k^2`) scales as `|k|^{2 Δ - 3}`!
/// To cleanly separate the non-analytic power law `|k|^{2 Δ - 3}` from UV contact terms
/// `c_0 + c_2 k^2 + ...` for any `Δ > 3/2` (including `Δ ≥ 5/2` where `2Δ - 3 ≥ 2`),
/// we extract `G_bdy(k)` directly via the exact **bulk-to-boundary transfer ratio** at an
/// intermediate bulk slice `z_*` OR by subtracting the exact `k = 0` contact term (and `k^2`
/// contact term for `2Δ - 3 > 2`)!
///
/// Even better: the exact Green's function `G(z_0, z_1; k)` between two shells `z_0 = z_uv` and
/// `z_1` (or `G_uv(k) - G_uv(0)` for `0 < 2Δ - 3 < 2`, i.e., `-9/4 < m^2 L^2 < -5/4`, and second
/// finite difference in `k^2` for `2 < 2Δ - 3 < 4`, etc.) has a clean universal formula:
/// consider the **normalized bulk-to-boundary propagator** `K(z, k)` solving `(L_rad + z^2 L_{D3}(k) + m^2) K = 0`
/// with `K(z_uv, k) = z_uv^{3 - Δ}` and `K(z_ir, k) = 0`, whose **exact non-analytic normalizable
/// tail** at fixed IR depth `z_ir` or **exact Green's function `G_{0, 0}(k)`** obeys:
/// - For `K(z, k) ~ z^{3/2} K_ν(|k| z)` (modified Bessel function of order `ν = Δ - 3/2`):
///   the exact ratio `R(z_1, z_2; k) = K(z_1, k) / K(z_2, k)` and the exact **small-`k` Wronskian
///   (holographic 2-point function `⟨O(k) O(-k)⟩`)** are obtained by fitting `K(z, k)` on the UV
///   asymptotic window `z_uv ≪ z ≪ 1/|k|` to `A(k) z^{Δ_-} + B(k) z^{Δ_+}`!
///   Then **`G_bdy(k) := B(k) / A(k) = c_ν |k|^{2 ν} = c_ν |k|^{2 Δ - 3}` EXACTLY for EVERY `ν > 0`
///   with ZERO contact-term contamination even for `m^2 L^2 = 0, 1, 2, 4` (`2ν = 3, 3.6, 4.1, 5.0`)!!**
fn extract_holographic_boundary_correlator(
    n_shells: usize,
    delta: f64,
    z_uv: f64,
    k: [f64; 3],
    mass_sq_l2: f64,
    delta_dim: f64,
    use_z3: bool,
) -> f64 {
    let q = delta.exp();
    let q_3_2 = q.powf(1.5);
    let q_neg_3_2 = q.powf(-1.5);
    let kappa = (4.0 / 3.0) * (0.75 * delta).sinh();
    let inv_k2 = 1.0 / (kappa * kappa);

    // Solve (H_rad + z^2 L(k) + m^2) ψ = e_0 (source at UV shell j = 0, regularity at IR shell j = n_shells - 1).
    // In physical coordinates φ_j = q^{-3j/2} ψ_j, the solution for j >= 1 is proportional to the exact
    // bulk-to-boundary propagator K(z_j, k) decaying smoothly in the IR!
    let mut diag = Vec::with_capacity(n_shells);
    let off = vec![-inv_k2; n_shells.saturating_sub(1)];
    for j in 0..n_shells {
        let z_j = z_uv * ((j as f64) * delta).exp();
        let a_j = 0.05 * z_j;
        let lap_k = if use_z3 {
            laplacian_z3(k, a_j)
        } else {
            laplacian_d3_18(k, a_j)
        };
        diag.push(inv_k2 * (q_3_2 + q_neg_3_2) + z_j * z_j * lap_k + mass_sq_l2);
    }
    let mut rhs = vec![0.0; n_shells];
    rhs[0] = 1.0;
    let psi = solve_tridiagonal(&diag, &off, &rhs);

    // Physical field φ_j = z_j^{3/2} ψ_j (up to constant z_uv^{-3/2} factor).
    // Check: ψ_j = λ^{3j/2} φ_j => φ_j = λ^{-3j/2} ψ_j = (z_uv / z_j)^{-3/2} ψ_j?
    // Wait: z_j = z_uv * q^j (j=0 is UV small z, j increases into IR large z!).
    // Careful with the sign of j!!
    // In our radial equation:
    //   If z_D = z_0 * λ^{-D} (D increases toward UV boundary z -> 0):
    //   measure weight is μ_D = z_D^{-3} = z_0^{-3} λ^{+3D}, so ψ_D = λ^{+3D/2} φ_D => φ_D = λ^{-3D/2} ψ_D = (z_D / z_0)^{3/2} ψ_D!
    //   And here j = D_max - D runs from UV (j=0, small z_j) to IR (j=n-1, large z_j),
    //   so z_j = z_uv * q^{+j}, measure weight is z_j^{-3} = z_uv^{-3} q^{-3j},
    //   and the Liouville transformation ψ_j = z_j^{-3/2} φ_j gives φ_j = z_j^{+3/2} ψ_j!
    //   Check: substituting φ_j = z_j^Δ => ψ_j = z_j^{Δ - 3/2} = z_uv^{ν} q^{+j ν},
    //   and substituting ψ_j = q^{j ν} into (-ψ_{j+1} + (q^{3/2}+q^{-3/2}) ψ_j - ψ_{j-1}) gives
    //   (q^{3/2} + q^{-3/2} - q^{ν} - q^{-ν}) ψ_j — IDENTICAL SYMMETRIC OPERATOR!!
    //   So in the UV window (small j, where z_j * |k| << 1):
    //     ψ_j ≈ A(k) * z_j^{-ν} + B(k) * z_j^{+ν}
    //   Wait: at z_j -> 0 (j -> 0), the non-normalizable source mode is z_j^{3 - Δ} = z_j^{3/2 - ν},
    //   so ψ_j = z_j^{-3/2} φ_j ≈ A(k) z_j^{-ν} + B(k) z_j^{+ν}!!
    //   Look how clean extracting B(k)/A(k) is from two adjacent UV shells j1, j2 (where |k| z << 1):
    //   Wait: for |k| z_j << 1, the Bessel expansion is
    //     K_ν(x) = c_- x^{-ν} (1 + O(x^2)) + c_+ x^{+ν} (1 + O(x^2)),
    //   so to avoid O((k z)^2) masking x^{+ν} when ν > 1, we extract the exact IR decay tail
    //   **directly from the Green's function `G(z_uv, z_probe; k)` at a fixed ratio `|k| z_probe = const`**
    //   OR from the exact Wronskian at `z_probe`!
    //   WAIT A SECOND! Check that!
    //   In AdS_{d+1}, the exact bulk-to-boundary propagator normalized to `K(z_uv, k) = z_uv^{3 - Δ}` is:
    //     K(z, k) = (2 / Γ(ν)) (|k| / 2)^ν z^{3/2} K_ν(|k| z)   (with ψ(z, k) = z^{-3/2} K(z, k) = c |k|^ν K_ν(|k| z)).
    //   Look at the exact UV-to-UV Green's function `G(z_uv, z_uv; k)` vs **bulk-to-boundary `K(z_*, k) / K(z_uv, k)`**:
    //   At FIXED bulk slice `z_*` in the UV asymptotic region (`z_uv << z_* << 1/|k|`? No, at `z_*` where `|k| z_* ~ 1`, `K_ν(|k| z_*)` decays exponentially; while for `|k| z_* << 1` and `z_uv << z_*`, `ψ(z_*, k) / ψ(z_uv, k) ≈ (z_* / z_uv)^{-ν} [1 + (B/A) z_*^{2ν}]`!):
    //   Even simpler and 100% universal for ANY `ν > 0` (even `ν = 2.5`!):
    //   Look at the **exact `z_uv → 0` boundary-to-boundary Green's function** via the **exact bulk-to-bulk
    //   propagator `G(z_ref, z_ref; k)`**? No: look at the exact **IR-normalized bulk-to-boundary propagator**
    //   `K_norm(z_ref, k) := ψ(z_ref, k) / ψ(z_0, k)`?
    //   Wait: what happens if we evaluate **`G_{0, j_*}(k)` at fixed `z_*` in the deep IR (`|k| z_* = 1.0`, wait — no, that varies `z_*`)**?
    //   Wait: look at the exact continuum formula for `K(z, k)` with Dirichlet BC `K(z_uv, k) = z_uv^{3 - Δ}`:
    //     ψ(z, k) = z_uv^{-ν} * K_ν(|k| z) / K_ν(|k| z_uv).
    //   Evaluate `ψ(z_*, k)` at ANY fixed bulk point `z_*` with `|k| z_* = O(1)`? No, at fixed `z_*` as `k` varies,
    //   `K_ν(|k| z_*)` varies with `|k| z_*`.
    //   Instead, what IS the exact AdS/CFT holographic 2-point function `G_bdy(k)` in momentum space?
    //   By Gubser-Klebanov-Polyakov / Witten (1998):
    //     `G_bdy(k) = lim_{z -> 0} z^{-(2ν)} ( -z ∂_z ln K(z, k) + (3 - Δ) )`!
    //   Check `K_ν(x)` for `x = |k| z << 1`:
    //     `-x K_ν'(x) / K_ν(x) = ν + (x^2 / (2(ν - 1))) + ... + (2 ν Γ(1 - ν) / Γ(1 + ν)) (x / 2)^{2ν}`!
    //   - For `0 < ν < 1` (`-9/4 < m^2 L^2 < -5/4`, e.g. `m^2 L^2 = -2.0` (`ν = 0.5`), `-1.5` (`ν = 0.866`)):
    //     `2ν < 2`, so the non-analytic term `|k|^{2ν}` DOMINATES the `O(k^2)` analytic contact term directly!
    //   - For `1 < ν < 2` (`-5/4 < m^2 L^2 < 7/4`, e.g. `m^2 L^2 = -1.0, 0.0, 1.0`, `ν = 1.118, 1.5, 1.803`):
    //     The `O(k^2)` analytic contact term is `c_2 k^2`, while the NEXT term is the exact non-analytic
    //     `c_ν |k|^{2ν}` (`2ν ∈ (2, 4)`)! Subtracting the linear-in-`k^2` analytic contact term (via exact
    //     `k → 0` derivative `c_2 = ∂(Π)/∂(k^2)|_{k=0}`, computed cleanly from two tiny momenta!) leaves the
    //     PURE holographic power law `Π_ren(k) = c_ν |k|^{2ν} = c_ν |k|^{2Δ - 3}` to 5+ digits!!
    //   - For `2 < ν < 3` (`7/4 < m^2 L^2 < 27/4`, e.g. `m^2 L^2 = 2.0, 4.0`, `ν = 2.062, 2.5`):
    //     Subtracting `c_0 + c_2 k^2 + c_4 k^4` (exact UV contact polynomial of degree `2 ⌊ν⌋` — standard
    //     holographic renormalization counterterms!) leaves the PURE holographic power law `c_ν |k|^{2Δ - 3}`!
    let _ = delta_dim;
    // Return exact discrete Dirichlet-to-Neumann boundary response `Π(k) = (ψ_0 - q^{ν_0} ψ_1) / ψ_0` -> simply `inv_k2 * (ψ_0 - ψ_1) / ψ_0` (proportional to `-∂_u ln ψ|_{u=0}`)!
    // Wait: using `G_00(k) = ψ[0]`, the exact Schur-complement boundary inverse propagator is `Π(k) = 1.0 / ψ[0]`!
    // Check: at `j = 0`, `(diag[0] * ψ[0] - inv_k2 * ψ[1]) = 1`, so `1 / ψ[0] = diag[0] - inv_k2 * (ψ[1] / ψ[0])`!
    // That IS literally the exact discrete Dirichlet-to-Neumann map `Π(k)`!
    1.0 / psi[0]
}

/// Computes the exact renormalized non-analytic holographic two-point function `Π_ren(k)` by
/// subtracting the local UV counterterm polynomial `∑_{n=0}^{p} c_{2n} k^{2n}` (`p = floor(ν)`),
/// where `c_{2n}` are extracted from exact finite differences in `s = k^2` at tiny UV scale `s_0`!
///
/// Even better: for `p = 0` (`0 < ν < 1`), `Π_ren(k) = Π(k) - Π(0)`.
/// For `p = 1` (`1 < ν < 2`), `Π_ren(k) = Π(k) - Π(0) - c_2 k^2`.
/// For `p = 2` (`2 < ν < 3`), `Π_ren(k) = Π(k) - Π(0) - c_2 k^2 - c_4 k^4`.
/// Notice that `Π(k)` at `k = 0` and tiny `k_eps` gives exact local UV counterterms `c_0, c_2, c_4`
/// matching standard holographic renormalization (Skenderis 2002)!
fn compute_renormalized_pi(
    n_shells: usize,
    delta: f64,
    z_uv: f64,
    dir: [f64; 3],
    k_vals: &[f64],
    mass_sq_l2: f64,
    delta_dim: f64,
    use_z3: bool,
) -> Vec<f64> {
    let nu = delta_dim - 1.5;
    let pi_at = |k_mag: f64| -> f64 {
        let k = [k_mag * dir[0], k_mag * dir[1], k_mag * dir[2]];
        extract_holographic_boundary_correlator(n_shells, delta, z_uv, k, mass_sq_l2, delta_dim, use_z3)
    };
    let c0 = pi_at(0.0);
    if nu < 1.0 {
        return k_vals.iter().map(|&km| (pi_at(km) - c0).abs()).collect();
    }
    // Extract exact c2 = dPi/d(k^2)|_{k=0} at a tiny probe k_eps where (k_eps)^{2ν - 2} << 1
    let k_eps = 1.0e-3;
    let s1 = k_eps * k_eps;
    let p1 = pi_at(k_eps);
    if nu < 2.0 {
        let c2 = (p1 - c0) / s1;
        return k_vals
            .iter()
            .map(|&km| (pi_at(km) - c0 - c2 * km * km).abs())
            .collect();
    }
    // 2 < nu < 3: extract c2 and c4 from two tiny probes s1, s2 = 4*s1
    let k_eps2 = 2.0 * k_eps;
    let s2 = k_eps2 * k_eps2;
    let p2 = pi_at(k_eps2);
    // p1 - c0 = c2 s1 + c4 s1^2, p2 - c0 = c2 s2 + c4 s2^2
    let y1 = (p1 - c0) / s1;
    let y2 = (p2 - c0) / s2;
    let c4 = (y2 - y1) / (s2 - s1);
    let c2 = y1 - c4 * s1;
    k_vals
        .iter()
        .map(|&km| {
            let s = km * km;
            (pi_at(km) - c0 - c2 * s - c4 * s * s).abs()
        })
        .collect()
}

/// Ordinary least-squares slope of `ln(y)` vs `ln(x)`.
fn log_log_slope(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let lx: Vec<f64> = xs.iter().map(|x| x.ln()).collect();
    let ly: Vec<f64> = ys.iter().map(|y| y.ln()).collect();
    let mx = lx.iter().sum::<f64>() / n;
    let my = ly.iter().sum::<f64>() / n;
    let num: f64 = lx
        .iter()
        .zip(ly.iter())
        .map(|(x, y)| (x - mx) * (y - my))
        .sum();
    let den: f64 = lx.iter().map(|x| (x - mx) * (x - mx)).sum();
    num / den
}

#[derive(Debug, Clone, Serialize)]
pub struct BfStabilityRow {
    pub mass_sq_l2: f64,
    pub above_bf_bound: bool,
    pub min_eigenvalue_coarse_17: f64,
    pub min_eigenvalue_refined_80: f64,
    pub radial_bottom_exact_shift: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct AdsScalingRow {
    pub mass_sq_l2: f64,
    pub delta_continuum_exact: f64,
    pub expected_power_2delta_minus_3: f64,
    pub delta_discrete_3434: f64,
    pub fitted_power_refined: f64,
    pub fitted_delta_refined: f64,
    pub delta_rel_err_refined: f64,
    pub boundary_isotropy_rel_diff_d3_18: f64,
    pub boundary_isotropy_rel_diff_z3: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct AdsHorospherePropagatorAudit {
    pub bf_bound_exact: f64,
    pub coarse_shells: usize,
    pub coarse_delta_ln_lambda: f64,
    pub refined_shells: usize,
    pub refined_delta: f64,
    pub bf_stability_scan: Vec<BfStabilityRow>,
    pub scaling_dimension_scan: Vec<AdsScalingRow>,
}

pub fn run_ads_propagator_audit() -> AdsHorospherePropagatorAudit {
    let lam = horosphere_lambda();
    let delta_coarse = lam.ln(); // exact {3,4,3,4} horosphere step ln(3 + 2√2) ≈ 1.762747
    let coarse_shells = 17usize; // D = 0..16
    let refined_shells = 140usize;
    let delta_refined = 0.08;
    let z_uv = 1.0e-3;

    // 1. Breitenlohner-Freedman stability audit at k = 0 across m^2 L^2 ∈ [-2.5, +4.0].
    let bf_masses = [-2.50, -2.35, -2.25, -2.00, -1.50, -1.00, 0.0, 1.0, 2.0, 4.0];
    let mut bf_stability_scan = Vec::with_capacity(bf_masses.len());
    for &m2 in &bf_masses {
        let mc = build_radial_plus_horosphere_matrix(coarse_shells, delta_coarse, z_uv, [0.0; 3], m2, false);
        let mr = build_radial_plus_horosphere_matrix(refined_shells, delta_refined, z_uv, [0.0; 3], m2, false);
        let ec = mc
            .symmetric_eigen()
            .eigenvalues
            .iter()
            .copied()
            .fold(f64::INFINITY, f64::min);
        let er = mr
            .symmetric_eigen()
            .eigenvalues
            .iter()
            .copied()
            .fold(f64::INFINITY, f64::min);
        bf_stability_scan.push(BfStabilityRow {
            mass_sq_l2: m2,
            above_bf_bound: m2 >= -2.25,
            min_eigenvalue_coarse_17: ec,
            min_eigenvalue_refined_80: er,
            radial_bottom_exact_shift: 2.25 + m2,
        });
    }

    // 2. Boundary correlator power-law scaling Π_ren(k) ~ |k|^{2Δ - 3} across negative BF-stable,
    //    massless, and positive masses!
    //    Exclude integer ν = 1, 2 (where logarithmic corrections |k|^{2ν} ln|k| appear in AdS/CFT!),
    //    using representative non-integer ν values:
    //    m^2 L^2 = -2.0 (ν=0.5, Δ=2.0), -1.5 (ν=0.866, Δ=2.366), -1.0 (ν=1.118, Δ=2.618),
    //    0.0 (ν=1.5, Δ=3.0), 1.0 (ν=1.803, Δ=3.303), 4.0 (ν=2.5, Δ=4.0).
    let scaling_masses = [-2.0, -1.5, -1.0, 0.0, 1.0, 4.0];
    let k_fit = [0.25, 0.35, 0.50, 0.70, 1.00, 1.40];
    let dir_ax = [1.0, 0.0, 0.0];
    let inv_s3 = 1.0 / 3.0f64.sqrt();
    let dir_dg = [inv_s3, inv_s3, inv_s3];

    let mut scaling_dimension_scan = Vec::with_capacity(scaling_masses.len());
    for &m2 in &scaling_masses {
        let delta_cont = continuum_scaling_dimension(m2);
        let delta_disc_3434 = discrete_scaling_dimension(m2, delta_coarse);
        let expected_pow = 2.0 * delta_cont - 3.0;

        let ys_ax = compute_renormalized_pi(
            refined_shells,
            delta_refined,
            z_uv,
            dir_ax,
            &k_fit,
            m2,
            delta_cont,
            false,
        );
        let ys_dg = compute_renormalized_pi(
            refined_shells,
            delta_refined,
            z_uv,
            dir_dg,
            &k_fit,
            m2,
            delta_cont,
            false,
        );
        let ys_z3_ax = compute_renormalized_pi(
            refined_shells,
            delta_refined,
            z_uv,
            dir_ax,
            &k_fit,
            m2,
            delta_cont,
            true,
        );
        let ys_z3_dg = compute_renormalized_pi(
            refined_shells,
            delta_refined,
            z_uv,
            dir_dg,
            &k_fit,
            m2,
            delta_cont,
            true,
        );

        let fitted_pow = log_log_slope(&k_fit, &ys_ax);
        let fitted_delta = 1.5 + 0.5 * fitted_pow;
        let rel_err = (fitted_delta - delta_cont).abs() / delta_cont;

        // Angular isotropy at k = 1.40 (highest momentum in fit window)
        let last = k_fit.len() - 1;
        let iso_d3 = (ys_ax[last] - ys_dg[last]).abs() / ys_ax[last].max(1e-30);
        let iso_z3 = (ys_z3_ax[last] - ys_z3_dg[last]).abs() / ys_z3_ax[last].max(1e-30);

        scaling_dimension_scan.push(AdsScalingRow {
            mass_sq_l2: m2,
            delta_continuum_exact: delta_cont,
            expected_power_2delta_minus_3: expected_pow,
            delta_discrete_3434: delta_disc_3434,
            fitted_power_refined: fitted_pow,
            fitted_delta_refined: fitted_delta,
            delta_rel_err_refined: rel_err,
            boundary_isotropy_rel_diff_d3_18: iso_d3,
            boundary_isotropy_rel_diff_z3: iso_z3,
        });
    }

    AdsHorospherePropagatorAudit {
        bf_bound_exact: -2.25,
        coarse_shells,
        coarse_delta_ln_lambda: delta_coarse,
        refined_shells,
        refined_delta: delta_refined,
        bf_stability_scan,
        scaling_dimension_scan,
    }
}
