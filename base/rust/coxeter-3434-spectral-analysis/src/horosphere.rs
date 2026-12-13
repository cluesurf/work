#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact `ℤ[√2]` and `ℚ` horospherical Radon transform, Helgason-Fourier transform,
//! `O^+(4,1)` Poisson kernel cocycle, `D_∞^3` parabolic cusp invariance, `ℍ⁴` continuum
//! spherical function `φ_s(arccosh 3)`, and `W(F_4)` boundary harmonic anisotropy on `{3,4,3,4}`.

use std::collections::BTreeMap;
use std::f64::consts::{PI, SQRT_2};

use coxeter_3434::{
    bilin_2g_exact, enumerate_shells, f4_stabilizer_and_facet_reflections, mat5_exact_vec_mul,
    reflection_exact, Mat5Exact, Vec5Exact, ZSqrt2, BASE_CELL_CENTER, IDEAL_VERTEX,
};
use serde::Serialize;

/// Canonical 24 `D_4` integer roots matching `Work.Base.D4.root24` in exact index order.
pub const D4_ROOTS_24: [[i32; 4]; 24] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [-1, 1, 0, 0],
    [-1, -1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [-1, 0, 1, 0],
    [-1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [-1, 0, 0, 1],
    [-1, 0, 0, -1],
    [0, 1, 1, 0],
    [0, 1, -1, 0],
    [0, -1, 1, 0],
    [0, -1, -1, 0],
    [0, 1, 0, 1],
    [0, 1, 0, -1],
    [0, -1, 0, 1],
    [0, -1, 0, -1],
    [0, 0, 1, 1],
    [0, 0, 1, -1],
    [0, 0, -1, 1],
    [0, 0, -1, -1],
];

/// Exact Minkowski pairing `η(x, y) = -x_0 y_0 + ∑_{μ=1}^4 x_μ y_μ` on `ℤ^5`.
#[inline]
pub fn minkowski_dot_i64(x: [i64; 5], y: [i64; 5]) -> i64 {
    -x[0] * y[0] + x[1] * y[1] + x[2] * y[2] + x[3] * y[3] + x[4] * y[4]
}

/// Mirror normal vector `m_a = (1, r_a)` in `ℝ^{1,4}` with `η(m_a, m_a) = +1`.
#[inline]
pub fn mirror_normal(a: usize) -> [i64; 5] {
    let r = D4_ROOTS_24[a];
    [1, r[0] as i64, r[1] as i64, r[2] as i64, r[3] as i64]
}

/// Exact Minkowski facet reflection `F_a(v) = v - 2 η(v, m_a) m_a`.
#[inline]
pub fn reflect_minkowski_i64(a: usize, v: [i64; 5]) -> [i64; 5] {
    let m = mirror_normal(a);
    let d = minkowski_dot_i64(v, m);
    [
        v[0] - 2 * d * m[0],
        v[1] - 2 * d * m[1],
        v[2] - 2 * d * m[2],
        v[3] - 2 * d * m[3],
        v[4] - 2 * d * m[4],
    ]
}

/// Exact `ℚ`-free check that `P(g x, g ξ) == P(g c_0, g ξ) * P(x, ξ)` in `ℤ[√2]` Tits coordinates.
///
/// Since `P(x, ξ) = (-2 ⟨c_0, ξ⟩_G) / (-2 ⟨x, ξ⟩_G)`, the cocycle identity is equivalent to the
/// exact polynomial equality `(-2 ⟨g x, g ξ⟩_G) * (-2 ⟨c_0, ξ⟩_G) == (-2 ⟨g c_0, g ξ⟩_G) * (-2 ⟨x, ξ⟩_G)`.
pub fn verify_tits_cocycle_exact(g: &Mat5Exact, x: &Vec5Exact, xi: &Vec5Exact) -> bool {
    let gx = mat5_exact_vec_mul(g, x);
    let gxi = mat5_exact_vec_mul(g, xi);
    let gc0 = mat5_exact_vec_mul(g, &BASE_CELL_CENTER);

    let lhs = bilin_2g_exact(&gx, &gxi) * bilin_2g_exact(&BASE_CELL_CENTER, xi);
    let rhs = bilin_2g_exact(&gc0, &gxi) * bilin_2g_exact(x, xi);
    lhs == rhs
}

/// Exact `f64` Poisson kernel `P(x, ξ) = (-2 ⟨c_0, ξ⟩_G) / (-2 ⟨x, ξ⟩_G)` in Tits coordinates.
pub fn poisson_kernel_tits(x: &Vec5Exact, xi: &Vec5Exact) -> f64 {
    let num = -bilin_2g_exact(&BASE_CELL_CENTER, xi).to_f64();
    let den = -bilin_2g_exact(x, xi).to_f64();
    assert!(num > 0.0 && den > 0.0, "future lightcone positivity violated");
    num / den
}

/// Adjacency Poisson multiplier `Λ_A(s; u) = ∑_{a=0}^{23} (3 - 2 (r_a · u))^{-s}` on `S³`.
pub fn lambda_a_on_sphere(s: f64, u: [f64; 4]) -> f64 {
    let mut sum = 0.0;
    for r in &D4_ROOTS_24 {
        let dot = (r[0] as f64) * u[0]
            + (r[1] as f64) * u[1]
            + (r[2] as f64) * u[2]
            + (r[3] as f64) * u[3];
        let denom = 3.0 - 2.0 * dot;
        sum += denom.powf(-s);
    }
    sum
}

/// Power moment `M_k(u) = ∑_{a=0}^{23} (r_a · u)^k` of the 24 `D_4` roots along direction `u ∈ S³`.
pub fn d4_root_moment(k: u32, u: [f64; 4]) -> f64 {
    let mut sum = 0.0;
    for r in &D4_ROOTS_24 {
        let dot = (r[0] as f64) * u[0]
            + (r[1] as f64) * u[1]
            + (r[2] as f64) * u[2]
            + (r[3] as f64) * u[3];
        sum += dot.powi(k as i32);
    }
    sum
}

/// High-order Gauss-Chebyshev (second kind) evaluation of the `ℍ⁴` continuum spherical function
/// `φ_s(r) = (2 / π) ∫_0^π (cosh r - sinh r cos θ)^{-s} sin² θ dθ`.
///
/// For `cosh r = 3`, `sinh r = 2 √2`, `n = 128` achieves full IEEE-754 `f64` accuracy (`< 1e-15`).
pub fn h4_spherical_phi(s: f64, cosh_r: f64, n_nodes: usize) -> f64 {
    let sinh_r = (cosh_r * cosh_r - 1.0).sqrt();
    let m = (n_nodes + 1) as f64;
    let mut acc = 0.0;
    for j in 1..=n_nodes {
        let theta = (j as f64) * PI / m;
        let sin_t = theta.sin();
        let cos_t = theta.cos();
        let weight = (2.0 / m) * sin_t * sin_t;
        let kernel = (cosh_r - sinh_r * cos_t).powf(-s);
        acc += weight * kernel;
    }
    acc
}

/// Summary of a boundary direction audit for `Λ_A(s; u)` and Chevalley moments `k = 0..12`.
#[derive(Clone, Debug, Serialize)]
pub struct BoundaryDirectionAudit {
    pub label: String,
    pub direction: [f64; 4],
    pub moment_k2: f64,
    pub moment_k4: f64,
    pub moment_k6: f64,
    pub moment_k8: f64,
    pub moment_k12: f64,
    pub lambda_s1: f64,
    pub lambda_s_three_halves: f64,
    pub lambda_s2: f64,
}

/// Summary of the `ℍ⁴` spherical symmetry check `φ_s(arccosh 3) == φ_{3-s}(arccosh 3)`.
#[derive(Clone, Debug, Serialize)]
pub struct SphericalSymmetryPoint {
    pub s: f64,
    pub dual_s: f64,
    pub phi_s: f64,
    pub phi_dual_s: f64,
    pub twenty_four_phi_s: f64,
    pub abs_symmetry_diff: f64,
}

/// Complete JSON report for the horospherical Radon, Helgason-Fourier, and `ℍ⁴` harmonic audit.
#[derive(Clone, Debug, Serialize)]
pub struct HorosphereReport {
    pub shell_counts_b0_to_b3: Vec<usize>,
    pub total_cells_b0_to_b3: usize,
    pub cusp_stabilizer_facet_count: usize,
    pub cusp_step_denominators_and_counts: Vec<(i64, usize)>,
    pub tits_step_denominators_and_counts: Vec<(i128, usize)>,
    pub exact_cocycle_checks_passed: usize,
    pub exact_cocycle_failures: usize,
    pub exact_parabolic_invariance_checks_passed: usize,
    pub exact_parabolic_invariance_failures: usize,
    pub radon_helgason_mellin_max_error: f64,
    pub fourier_poisson_adjoint_max_error: f64,
    pub left_translation_equivariance_max_error: f64,
    pub spherical_twenty_four_phi_1: f64,
    pub spherical_twenty_four_phi_three_halves: f64,
    pub spherical_twenty_four_phi_2: f64,
    pub spherical_symmetry_max_error: f64,
    pub spherical_symmetry_samples: Vec<SphericalSymmetryPoint>,
    pub lambda_s_three_halves_min_on_s3: f64,
    pub lambda_s_three_halves_mean_on_s3: f64,
    pub lambda_s_three_halves_max_on_s3: f64,
    pub lambda_s_three_halves_relative_spread: f64,
    pub degree_5_design_max_deviation: f64,
    pub non_eigenfunction_ratio_gap_s1: f64,
    pub boundary_directions: Vec<BoundaryDirectionAudit>,
}

/// Run the full exact `ℤ[√2]` horospherical Radon, Helgason-Fourier, and `W(F_4)` boundary audit.
pub fn run_horosphere_audit(max_depth: usize) -> HorosphereReport {
    let summary = enumerate_shells(max_depth);
    let total_cells = summary.nodes.len();

    // 1. Exact Minkowski cusp stabilizer and horosphere-step census at ξ_0 = (1, 1, 0, 0, 0).
    let c0_m = [1i64, 0, 0, 0, 0];
    let xi0_m = [1i64, 1, 0, 0, 0];
    let mut cusp_stab_count = 0usize;
    let mut mink_census: BTreeMap<i64, usize> = BTreeMap::new();
    for a in 0..24 {
        if reflect_minkowski_i64(a, xi0_m) == xi0_m {
            cusp_stab_count += 1;
        }
        let fa_c0 = reflect_minkowski_i64(a, c0_m);
        let denom = -minkowski_dot_i64(fa_c0, xi0_m);
        *mink_census.entry(denom).or_insert(0) += 1;
    }

    // 2. Exact ℤ[√2] Tits step census on Shell 1.
    let (_, facets) = f4_stabilizer_and_facet_reflections();
    let mut tits_census: BTreeMap<i128, usize> = BTreeMap::new();
    for (neighbor, _) in &facets {
        let neg_two_inner = -bilin_2g_exact(&IDEAL_VERTEX, neighbor);
        assert_eq!(neg_two_inner.b, 0, "shell-1 horosphere step is rational");
        assert_eq!(neg_two_inner.a % 2, 0, "doubled inner product is even");
        *tits_census.entry(neg_two_inner.a / 2).or_insert(0) += 1;
    }

    // 3. Exact ℤ[√2] O^+(4,1) cocycle law and D_∞^3 parabolic invariance across B_0..B_3.
    let simple_refs: [Mat5Exact; 5] = [
        reflection_exact(0),
        reflection_exact(1),
        reflection_exact(2),
        reflection_exact(3),
        reflection_exact(4),
    ];
    let mut cocycle_passed = 0usize;
    let mut cocycle_failed = 0usize;
    let mut parabolic_passed = 0usize;
    let mut parabolic_failed = 0usize;

    // Test every cell in B_0..B_3 against all 5 simple Coxeter generators R_0..R_4.
    for node in &summary.nodes {
        for (idx, r_mat) in simple_refs.iter().enumerate() {
            if verify_tits_cocycle_exact(r_mat, &node.center, &IDEAL_VERTEX) {
                cocycle_passed += 1;
            } else {
                cocycle_failed += 1;
            }
            // R_1..R_4 stabilize IDEAL_VERTEX identically (parabolic {4,3,4} subgroup).
            if idx >= 1 {
                let rx = mat5_exact_vec_mul(r_mat, &node.center);
                if bilin_2g_exact(&rx, &IDEAL_VERTEX) == bilin_2g_exact(&node.center, &IDEAL_VERTEX)
                {
                    parabolic_passed += 1;
                } else {
                    parabolic_failed += 1;
                }
            }
        }
    }

    // 4. Discrete horospherical Radon, Helgason-Fourier, Poisson adjointness, and left equivariance.
    // Build 4 distinct boundary cusps in the W({3,4,3,4})-orbit of IDEAL_VERTEX.
    let cusps: Vec<Vec5Exact> = vec![
        IDEAL_VERTEX,
        mat5_exact_vec_mul(&simple_refs[0], &IDEAL_VERTEX),
        mat5_exact_vec_mul(&facets[0].1, &IDEAL_VERTEX),
        mat5_exact_vec_mul(&facets[12].1, &IDEAL_VERTEX),
    ];
    let cusp_weights = [0.25, 0.30, 0.20, 0.25];
    let phi_vals = [1.3, -0.7, 0.9, 0.4];

    // Deterministic finite-support test function f on B_0..B_3 (nonzero on all cells).
    let f_vals: Vec<f64> = summary
        .nodes
        .iter()
        .enumerate()
        .map(|(idx, node)| {
            let sign = if idx % 2 == 0 { 1.0 } else { -1.0 };
            sign / ((1 + node.depth * node.depth) as f64) * ((idx % 7 + 1) as f64) / 7.0
        })
        .collect();

    let s_values = [0.5, 1.0, 1.5, 2.0];
    let mut mellin_max_err = 0.0f64;
    let mut adjoint_max_err = 0.0f64;
    let mut equivariance_max_err = 0.0f64;

    for &s in &s_values {
        // Check Mellin factorization and Fourier-Poisson adjointness across all 4 cusps.
        let mut fourier_vals = vec![0.0; cusps.len()];
        for (c_idx, xi) in cusps.iter().enumerate() {
            let mut radon_buckets: BTreeMap<ZSqrt2, f64> = BTreeMap::new();
            let mut f_hat = 0.0;
            let num_xi = -bilin_2g_exact(&BASE_CELL_CENTER, xi).to_f64();
            for (x_idx, node) in summary.nodes.iter().enumerate() {
                let neg_2g = -bilin_2g_exact(&node.center, xi);
                let p_val = num_xi / neg_2g.to_f64();
                f_hat += f_vals[x_idx] * p_val.powf(s);
                *radon_buckets.entry(neg_2g).or_insert(0.0) += f_vals[x_idx];
            }
            let mut mellin = 0.0;
            for (neg_2g, r_sum) in &radon_buckets {
                let p_val = num_xi / neg_2g.to_f64();
                mellin += r_sum * p_val.powf(s);
            }
            mellin_max_err = mellin_max_err.max((f_hat - mellin).abs());
            fourier_vals[c_idx] = f_hat;
        }

        let lhs_adj: f64 = (0..cusps.len())
            .map(|c_idx| cusp_weights[c_idx] * fourier_vals[c_idx] * phi_vals[c_idx])
            .sum();
        let rhs_adj: f64 = summary
            .nodes
            .iter()
            .enumerate()
            .map(|(x_idx, node)| {
                let poisson_phi: f64 = (0..cusps.len())
                    .map(|c_idx| {
                        cusp_weights[c_idx]
                            * poisson_kernel_tits(&node.center, &cusps[c_idx]).powf(s)
                            * phi_vals[c_idx]
                    })
                    .sum();
                f_vals[x_idx] * poisson_phi
            })
            .sum();
        adjoint_max_err = adjoint_max_err.max((lhs_adj - rhs_adj).abs());

        // Check O^+(4,1) left-translation equivariance:
        // ∑_x f(x) P(g x, ξ)^s == P(g c_0, ξ)^s * ∑_x f(x) P(x, g^{-1} ξ)^s for involutions g = R_i.
        for r_mat in &simple_refs {
            let g_inv_xi = mat5_exact_vec_mul(r_mat, &IDEAL_VERTEX);
            let g_c0 = mat5_exact_vec_mul(r_mat, &BASE_CELL_CENTER);
            let factor = poisson_kernel_tits(&g_c0, &IDEAL_VERTEX).powf(s);
            let mut lhs_eq = 0.0;
            let mut rhs_sum = 0.0;
            for (x_idx, node) in summary.nodes.iter().enumerate() {
                let gx = mat5_exact_vec_mul(r_mat, &node.center);
                lhs_eq += f_vals[x_idx] * poisson_kernel_tits(&gx, &IDEAL_VERTEX).powf(s);
                rhs_sum += f_vals[x_idx] * poisson_kernel_tits(&node.center, &g_inv_xi).powf(s);
            }
            equivariance_max_err = equivariance_max_err.max((lhs_eq - factor * rhs_sum).abs());
        }
    }

    // 5. Continuum H^4 spherical function φ_s(arccosh 3) and s <-> 3 - s symmetry.
    let n_quad = 128;
    let sym_s_list = [0.0, 0.5, 1.0, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0];
    let mut sym_samples = Vec::with_capacity(sym_s_list.len());
    let mut sym_max_err = 0.0f64;
    for &s in &sym_s_list {
        let dual_s = 3.0 - s;
        let phi_s = h4_spherical_phi(s, 3.0, n_quad);
        let phi_dual = h4_spherical_phi(dual_s, 3.0, n_quad);
        let diff = (phi_s - phi_dual).abs();
        sym_max_err = sym_max_err.max(diff);
        sym_samples.push(SphericalSymmetryPoint {
            s,
            dual_s,
            phi_s,
            phi_dual_s: phi_dual,
            twenty_four_phi_s: 24.0 * phi_s,
            abs_symmetry_diff: diff,
        });
    }
    let phi_1 = h4_spherical_phi(1.0, 3.0, n_quad);
    let phi_3_2 = h4_spherical_phi(1.5, 3.0, n_quad);
    let phi_2 = h4_spherical_phi(2.0, 3.0, n_quad);

    // 6. W(F_4) boundary harmonic anisotropy and spherical 5-design audit across S^3.
    let inv_s2 = 1.0 / SQRT_2;
    let inv_s3 = 1.0 / 3.0f64.sqrt();
    let canonical_dirs: [(&str, [f64; 4]); 5] = [
        ("cusp_short_axis_1000", [1.0, 0.0, 0.0, 0.0]),
        ("cusp_short_diag_half", [0.5, 0.5, 0.5, 0.5]),
        ("facet_long_normal_1100", [inv_s2, inv_s2, 0.0, 0.0]),
        ("face_midpoint_1110", [inv_s3, inv_s3, inv_s3, 0.0]),
        (
            "reflected_cusp_F12_1_2_2_0",
            [1.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 0.0],
        ),
    ];

    let mut boundary_directions = Vec::with_capacity(canonical_dirs.len());
    let mut deg5_max_dev = 0.0f64;
    for (label, u) in canonical_dirs {
        let m1 = d4_root_moment(1, u);
        let m2 = d4_root_moment(2, u);
        let m3 = d4_root_moment(3, u);
        let m4 = d4_root_moment(4, u);
        let m5 = d4_root_moment(5, u);
        deg5_max_dev = deg5_max_dev
            .max(m1.abs())
            .max((m2 - 12.0).abs())
            .max(m3.abs())
            .max((m4 - 12.0).abs())
            .max(m5.abs());
        boundary_directions.push(BoundaryDirectionAudit {
            label: label.to_string(),
            direction: u,
            moment_k2: m2,
            moment_k4: m4,
            moment_k6: d4_root_moment(6, u),
            moment_k8: d4_root_moment(8, u),
            moment_k12: d4_root_moment(12, u),
            lambda_s1: lambda_a_on_sphere(1.0, u),
            lambda_s_three_halves: lambda_a_on_sphere(1.5, u),
            lambda_s2: lambda_a_on_sphere(2.0, u),
        });
    }

    // Check extremal values of Λ_A(3/2; u) across a deterministic Hopf grid on S^3 plus canonical axes.
    let mut lam_min = f64::INFINITY;
    let mut lam_max = f64::NEG_INFINITY;
    for d in &boundary_directions {
        lam_min = lam_min.min(d.lambda_s_three_halves);
        lam_max = lam_max.max(d.lambda_s_three_halves);
    }
    let n_a = 12;
    let n_b = 12;
    let n_c = 12;
    for ia in 0..n_a {
        let psi = (ia as f64 + 0.5) * (0.5 * PI) / (n_a as f64);
        let sp = psi.sin();
        let cp = psi.cos();
        for ib in 0..n_b {
            let t1 = (ib as f64 + 0.5) * 2.0 * PI / (n_b as f64);
            for ic in 0..n_c {
                let t2 = (ic as f64 + 0.5) * 2.0 * PI / (n_c as f64);
                let u = [cp * t1.cos(), cp * t1.sin(), sp * t2.cos(), sp * t2.sin()];
                let m2 = d4_root_moment(2, u);
                let m4 = d4_root_moment(4, u);
                let m5 = d4_root_moment(5, u);
                deg5_max_dev = deg5_max_dev
                    .max((m2 - 12.0).abs())
                    .max((m4 - 12.0).abs())
                    .max(m5.abs());
                let lam = lambda_a_on_sphere(1.5, u);
                lam_min = lam_min.min(lam);
                lam_max = lam_max.max(lam);
            }
        }
    }

    let lam_mean = 24.0 * phi_3_2;
    let lam_rel_spread = (lam_max - lam_min) / lam_mean;
    let non_eigen_gap = (boundary_directions[4].lambda_s1 - boundary_directions[0].lambda_s1).abs();

    HorosphereReport {
        shell_counts_b0_to_b3: summary.shell_counts,
        total_cells_b0_to_b3: total_cells,
        cusp_stabilizer_facet_count: cusp_stab_count,
        cusp_step_denominators_and_counts: mink_census.into_iter().collect(),
        tits_step_denominators_and_counts: tits_census.into_iter().collect(),
        exact_cocycle_checks_passed: cocycle_passed,
        exact_cocycle_failures: cocycle_failed,
        exact_parabolic_invariance_checks_passed: parabolic_passed,
        exact_parabolic_invariance_failures: parabolic_failed,
        radon_helgason_mellin_max_error: mellin_max_err,
        fourier_poisson_adjoint_max_error: adjoint_max_err,
        left_translation_equivariance_max_error: equivariance_max_err,
        spherical_twenty_four_phi_1: 24.0 * phi_1,
        spherical_twenty_four_phi_three_halves: lam_mean,
        spherical_twenty_four_phi_2: 24.0 * phi_2,
        spherical_symmetry_max_error: sym_max_err,
        spherical_symmetry_samples: sym_samples,
        lambda_s_three_halves_min_on_s3: lam_min,
        lambda_s_three_halves_mean_on_s3: lam_mean,
        lambda_s_three_halves_max_on_s3: lam_max,
        lambda_s_three_halves_relative_spread: lam_rel_spread,
        degree_5_design_max_deviation: deg5_max_dev,
        non_eigenfunction_ratio_gap_s1: non_eigen_gap,
        boundary_directions,
    }
}
