#![forbid(unsafe_code)]
#![deny(warnings)]

use nalgebra::Matrix4;
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;

// ============================================================================
// Part 1: Exact Non-Commutative 4x4 Matrix Lie-Trotter vs. Palindromic Strang
// ============================================================================

type Mat4C = Matrix4<Complex64>;

fn c(re: f64, im: f64) -> Complex64 {
    Complex64::new(re, im)
}

fn frobenius_norm(m: &Mat4C) -> f64 {
    m.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Exact exp(M) - I for 4x4 skew-Hermitian/complex matrices via
/// scaling-and-squaring in expm1 form: (I + d)^2 - I = 2 d + d^2.
fn mat_expm1(m: &Mat4C) -> Mat4C {
    let norm = frobenius_norm(m);
    let mut s: u32 = 0;
    let mut scaled = *m;
    let mut current_norm = norm;
    while current_norm > 0.015625 {
        scaled *= c(0.5, 0.0);
        current_norm *= 0.5;
        s += 1;
    }

    let mut delta = scaled * c(1.0 / 16.0, 0.0);
    for k in (1..16).rev() {
        delta = (scaled + scaled * delta) * c(1.0 / (k as f64), 0.0);
    }

    for _ in 0..s {
        delta = delta * c(2.0, 0.0) + delta * delta;
    }
    delta
}

/// Exact matrix exponential exp(M) = I + expm1(M).
fn mat_exp(m: &Mat4C) -> Mat4C {
    Mat4C::identity() + mat_expm1(m)
}

/// Compose two displacements from identity: (I + d1)(I + d2) - I = d1 + d2 + d1 d2.
fn compose_expm1(d1: Mat4C, d2: Mat4C) -> Mat4C {
    d1 + d2 + d1 * d2
}

/// Deterministic binary exponentiation in expm1 form: (I + d)^n.
fn mat_pow_from_expm1(mut base_d: Mat4C, mut exp: usize) -> Mat4C {
    let mut acc_d = Mat4C::zeros();
    while exp > 0 {
        if exp & 1 == 1 {
            acc_d = compose_expm1(acc_d, base_d);
        }
        exp >>= 1;
        if exp > 0 {
            base_d = base_d * c(2.0, 0.0) + base_d * base_d;
        }
    }
    Mat4C::identity() + acc_d
}

/// Explicit deterministic non-commuting 4x4 skew-Hermitian generators A, B.
/// A = -i H_A, B = -i H_B where H_A and H_B are Hermitian and [A, B] != 0.
fn noncommuting_skew_hermitian_generators() -> (Mat4C, Mat4C) {
    let i = c(0.0, 1.0);
    let neg_i = c(0.0, -1.0);

    // H_A = 0.8 (sigma_x tensor I) + 0.55 (sigma_z tensor sigma_x) + 0.35 (I tensor sigma_y)
    let h_a = Mat4C::new(
        c(0.0, 0.0),
        c(0.55, -0.35),
        c(0.8, 0.0),
        c(0.0, 0.0),
        c(0.55, 0.35),
        c(0.0, 0.0),
        c(0.0, 0.0),
        c(0.8, 0.0),
        c(0.8, 0.0),
        c(0.0, 0.0),
        c(0.0, 0.0),
        c(-0.55, -0.35),
        c(0.0, 0.0),
        c(0.8, 0.0),
        c(-0.55, 0.35),
        c(0.0, 0.0),
    );

    // H_B = 0.9 (sigma_z tensor I) + 0.6 (sigma_y tensor sigma_z) + 0.45 (sigma_x tensor sigma_x)
    let h_b = Mat4C::new(
        c(0.9, 0.0),
        c(0.0, 0.0),
        c(0.0, -0.6),
        c(0.45, 0.0),
        c(0.0, 0.0),
        c(0.9, 0.0),
        c(0.45, 0.0),
        c(0.0, 0.6),
        c(0.0, 0.6),
        c(0.45, 0.0),
        c(-0.9, 0.0),
        c(0.0, 0.0),
        c(0.45, 0.0),
        c(0.0, -0.6),
        c(0.0, 0.0),
        c(-0.9, 0.0),
    );

    let a = h_a * neg_i;
    let b = h_b * neg_i;

    // Sanity check skew-Hermiticity: A^dagger + A = 0, B^dagger + B = 0.
    let skew_a = frobenius_norm(&(a.adjoint() + a));
    let skew_b = frobenius_norm(&(b.adjoint() + b));
    assert!(skew_a < 1e-15, "A must be skew-Hermitian, defect={skew_a}");
    assert!(skew_b < 1e-15, "B must be skew-Hermitian, defect={skew_b}");
    let _ = i;

    (a, b)
}

#[derive(Debug, Clone, Serialize)]
struct SplittingStepRow {
    steps_n: usize,
    lie_trotter_error_frobenius: f64,
    strang_error_frobenius: f64,
    lie_trotter_unitarity_defect: f64,
    strang_unitarity_defect: f64,
    lie_trotter_ratio_to_prev: Option<f64>,
    strang_ratio_to_prev: Option<f64>,
    lie_trotter_empirical_order: Option<f64>,
    strang_empirical_order: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
struct TrotterStrangReport {
    evolution_time_t: f64,
    matrix_dimension: usize,
    commutator_frobenius_norm: f64,
    skew_hermitian_defect_a: f64,
    skew_hermitian_defect_b: f64,
    exact_unitarity_defect: f64,
    single_step_h: f64,
    single_step_trotter_commutator_residual_div_h3: f64,
    single_step_strang_error_div_h3: f64,
    max_unitarity_defect_all_n: f64,
    final_lie_trotter_ratio: f64,
    final_strang_ratio: f64,
    final_lie_trotter_order: f64,
    final_strang_order: f64,
    rows: Vec<SplittingStepRow>,
}

fn run_trotter_vs_strang() -> TrotterStrangReport {
    let (a, b) = noncommuting_skew_hermitian_generators();
    let comm = a * b - b * a;
    let comm_norm = frobenius_norm(&comm);
    assert!(comm_norm > 1.0, "generators must be strongly non-commuting");

    let skew_a = frobenius_norm(&(a.adjoint() + a));
    let skew_b = frobenius_norm(&(b.adjoint() + b));

    let t = 1.0_f64;
    let u_exact = mat_exp(&((a + b) * c(t, 0.0)));
    let exact_unitarity_defect =
        frobenius_norm(&(u_exact.adjoint() * u_exact - Mat4C::identity()));
    assert!(exact_unitarity_defect < 1e-13);

    // Single-step Taylor cancellation check at h = 1e-3.
    let h = 1e-3_f64;
    let u_ex_h = mat_exp(&((a + b) * c(h, 0.0)));
    let u_1_h = mat_exp(&(a * c(h, 0.0))) * mat_exp(&(b * c(h, 0.0)));
    let u_2_h = mat_exp(&(a * c(0.5 * h, 0.0)))
        * mat_exp(&(b * c(h, 0.0)))
        * mat_exp(&(a * c(0.5 * h, 0.0)));
    let trotter_minus_comm = u_1_h - u_ex_h - comm * c(0.5 * h * h, 0.0);
    let single_step_trotter_commutator_residual_div_h3 =
        frobenius_norm(&trotter_minus_comm) / (h * h * h);
    let single_step_strang_error_div_h3 = frobenius_norm(&(u_2_h - u_ex_h)) / (h * h * h);

    let ns = [10usize, 20, 40, 80, 160, 320];
    let mut rows = Vec::with_capacity(ns.len());
    let mut prev_err_1: Option<f64> = None;
    let mut prev_err_2: Option<f64> = None;
    let mut max_unitarity_defect = exact_unitarity_defect;

    for &n in &ns {
        let dt = t / (n as f64);
        let d_a_dt = mat_expm1(&(a * c(dt, 0.0)));
        let d_b_dt = mat_expm1(&(b * c(dt, 0.0)));
        let d_a_half_dt = mat_expm1(&(a * c(0.5 * dt, 0.0)));

        let step_1_d = compose_expm1(d_a_dt, d_b_dt);
        let step_2_d = compose_expm1(compose_expm1(d_a_half_dt, d_b_dt), d_a_half_dt);

        let u_1 = mat_pow_from_expm1(step_1_d, n);
        let u_2 = mat_pow_from_expm1(step_2_d, n);

        let err_1 = frobenius_norm(&(u_1 - u_exact));
        let err_2 = frobenius_norm(&(u_2 - u_exact));
        let unit_1 = frobenius_norm(&(u_1.adjoint() * u_1 - Mat4C::identity()));
        let unit_2 = frobenius_norm(&(u_2.adjoint() * u_2 - Mat4C::identity()));
        max_unitarity_defect = max_unitarity_defect.max(unit_1).max(unit_2);

        let ratio_1 = prev_err_1.map(|p| err_1 / p);
        let ratio_2 = prev_err_2.map(|p| err_2 / p);
        let order_1 = prev_err_1.map(|p| (p / err_1).log2());
        let order_2 = prev_err_2.map(|p| (p / err_2).log2());

        rows.push(SplittingStepRow {
            steps_n: n,
            lie_trotter_error_frobenius: err_1,
            strang_error_frobenius: err_2,
            lie_trotter_unitarity_defect: unit_1,
            strang_unitarity_defect: unit_2,
            lie_trotter_ratio_to_prev: ratio_1,
            strang_ratio_to_prev: ratio_2,
            lie_trotter_empirical_order: order_1,
            strang_empirical_order: order_2,
        });

        prev_err_1 = Some(err_1);
        prev_err_2 = Some(err_2);
    }

    let last = rows.last().expect("non-empty rows");
    TrotterStrangReport {
        evolution_time_t: t,
        matrix_dimension: 4,
        commutator_frobenius_norm: comm_norm,
        skew_hermitian_defect_a: skew_a,
        skew_hermitian_defect_b: skew_b,
        exact_unitarity_defect,
        single_step_h: h,
        single_step_trotter_commutator_residual_div_h3,
        single_step_strang_error_div_h3,
        max_unitarity_defect_all_n: max_unitarity_defect,
        final_lie_trotter_ratio: last.lie_trotter_ratio_to_prev.unwrap(),
        final_strang_ratio: last.strang_ratio_to_prev.unwrap(),
        final_lie_trotter_order: last.lie_trotter_empirical_order.unwrap(),
        final_strang_order: last.strang_empirical_order.unwrap(),
        rows,
    }
}

// ============================================================================
// Part 2: Exact Second-Order 4D Regge-Schlafli Variation (Discrete Canonical Energy)
// ============================================================================

/// Exact 2nd-order Taylor jet (f, f', f'') for machine-precision differentiation.
#[derive(Debug, Clone, Copy)]
struct Jet2 {
    v: f64,
    d1: f64,
    d2: f64,
}

impl Jet2 {
    fn constant(v: f64) -> Self {
        Self {
            v,
            d1: 0.0,
            d2: 0.0,
        }
    }

    fn var(t: f64) -> Self {
        Self {
            v: t,
            d1: 1.0,
            d2: 0.0,
        }
    }

    fn add(self, o: Self) -> Self {
        Self {
            v: self.v + o.v,
            d1: self.d1 + o.d1,
            d2: self.d2 + o.d2,
        }
    }

    fn sub(self, o: Self) -> Self {
        Self {
            v: self.v - o.v,
            d1: self.d1 - o.d1,
            d2: self.d2 - o.d2,
        }
    }

    fn neg(self) -> Self {
        Self {
            v: -self.v,
            d1: -self.d1,
            d2: -self.d2,
        }
    }

    fn mul(self, o: Self) -> Self {
        Self {
            v: self.v * o.v,
            d1: self.d1 * o.v + self.v * o.d1,
            d2: self.d2 * o.v + 2.0 * self.d1 * o.d1 + self.v * o.d2,
        }
    }

    fn scale(self, s: f64) -> Self {
        Self {
            v: self.v * s,
            d1: self.d1 * s,
            d2: self.d2 * s,
        }
    }

    fn div(self, o: Self) -> Self {
        let inv = 1.0 / o.v;
        let v = self.v * inv;
        let d1 = (self.d1 - v * o.d1) * inv;
        let d2 = (self.d2 - 2.0 * d1 * o.d1 - v * o.d2) * inv;
        Self { v, d1, d2 }
    }

    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let d1 = self.d1 / (2.0 * s);
        let d2 = (self.d2 - 2.0 * d1 * d1) / (2.0 * s);
        Self { v: s, d1, d2 }
    }

    fn sin(self) -> Self {
        let s = self.v.sin();
        let c = self.v.cos();
        Self {
            v: s,
            d1: c * self.d1,
            d2: c * self.d2 - s * self.d1 * self.d1,
        }
    }

    fn cos(self) -> Self {
        let s = self.v.sin();
        let c = self.v.cos();
        Self {
            v: c,
            d1: -s * self.d1,
            d2: -s * self.d2 - c * self.d1 * self.d1,
        }
    }

    fn acos(self) -> Self {
        // d/dx acos(x) = -1 / sqrt(1 - x^2)
        // d^2/dx^2 acos(x) = -x / (1 - x^2)^(3/2)
        let one_minus_x2 = 1.0 - self.v * self.v;
        let denom = one_minus_x2.sqrt();
        let fp = -1.0 / denom;
        let fpp = -self.v / (one_minus_x2 * denom);
        Self {
            v: self.v.acos(),
            d1: fp * self.d1,
            d2: fp * self.d2 + fpp * self.d1 * self.d1,
        }
    }
}

type Vec4J = [Jet2; 4];

fn vec4_sub(a: Vec4J, b: Vec4J) -> Vec4J {
    [
        a[0].sub(b[0]),
        a[1].sub(b[1]),
        a[2].sub(b[2]),
        a[3].sub(b[3]),
    ]
}

fn vec4_dot(a: Vec4J, b: Vec4J) -> Jet2 {
    a[0].mul(b[0])
        .add(a[1].mul(b[1]))
        .add(a[2].mul(b[2]))
        .add(a[3].mul(b[3]))
}

fn det3_j(m: [[Jet2; 3]; 3]) -> Jet2 {
    let c0 = m[1][1].mul(m[2][2]).sub(m[1][2].mul(m[2][1]));
    let c1 = m[1][0].mul(m[2][2]).sub(m[1][2].mul(m[2][0]));
    let c2 = m[1][0].mul(m[2][1]).sub(m[1][1].mul(m[2][0]));
    m[0][0].mul(c0).sub(m[0][1].mul(c1)).add(m[0][2].mul(c2))
}

/// 4D wedge/cross product of 3 vectors in R^4: orthogonal to all three.
fn wedge3_in_r4(e1: Vec4J, e2: Vec4J, e3: Vec4J) -> Vec4J {
    let mut out = [Jet2::constant(0.0); 4];
    for k in 0..4 {
        let mut rows = [0usize; 3];
        let mut idx = 0;
        for r in 0..4 {
            if r != k {
                rows[idx] = r;
                idx += 1;
            }
        }
        let m = [
            [e1[rows[0]], e2[rows[0]], e3[rows[0]]],
            [e1[rows[1]], e2[rows[1]], e3[rows[1]]],
            [e1[rows[2]], e2[rows[2]], e3[rows[2]]],
        ];
        let d = det3_j(m);
        out[k] = if k % 2 == 0 { d } else { d.neg() };
    }
    out
}

/// Smoothly deforming non-degenerate Euclidean 4-simplex in R^4.
fn simplex_vertices(t: Jet2) -> [Vec4J; 5] {
    let z = Jet2::constant(0.0);
    let v0 = [z, z, z, z];
    let v1 = [
        Jet2::constant(1.0).add(t.sin().scale(0.15)),
        t.scale(0.05),
        z,
        z,
    ];
    let v2 = [
        t.scale(0.20),
        Jet2::constant(1.1).add(t.cos().scale(0.12)),
        t.scale(1.3).sin().scale(0.08),
        z,
    ];
    let v3 = [
        t.cos().scale(0.10),
        t.scale(0.9).sin().scale(0.15),
        Jet2::constant(1.05).add(t.scale(1.1).sin().scale(0.14)),
        t.scale(0.07),
    ];
    let v4 = [
        t.scale(1.5).sin().scale(0.06),
        t.scale(0.09),
        t.scale(1.2).cos().scale(0.11),
        Jet2::constant(1.2).add(t.scale(0.8).cos().scale(0.13)),
    ];
    [v0, v1, v2, v3, v4]
}

struct SimplexGeometryJet {
    areas: Vec<Jet2>,
    thetas: Vec<Jet2>,
    epsilons: Vec<Jet2>,
    s_regge: Jet2,
}

fn evaluate_simplex_jet(t_val: f64) -> SimplexGeometryJet {
    let t = Jet2::var(t_val);
    let verts = simplex_vertices(t);

    // Compute outward unit normal n_i for each of the 5 tetrahedral facets (opposite vertex i).
    let mut normals: [Vec4J; 5] = [[Jet2::constant(0.0); 4]; 5];
    for i in 0..5 {
        let mut facet_verts = Vec::with_capacity(4);
        for k in 0..5 {
            if k != i {
                facet_verts.push(verts[k]);
            }
        }
        let e1 = vec4_sub(facet_verts[1], facet_verts[0]);
        let e2 = vec4_sub(facet_verts[2], facet_verts[0]);
        let e3 = vec4_sub(facet_verts[3], facet_verts[0]);
        let w = wedge3_in_r4(e1, e2, e3);
        let w_norm = vec4_dot(w, w).sqrt();
        assert!(w_norm.v > 1e-6, "degenerate 4-simplex facet {i}");

        let mut n = [
            w[0].div(w_norm),
            w[1].div(w_norm),
            w[2].div(w_norm),
            w[3].div(w_norm),
        ];
        // Ensure outward orientation: n_i . (v_i - u_0) < 0.
        let inward_test = vec4_dot(n, vec4_sub(verts[i], facet_verts[0]));
        if inward_test.v > 0.0 {
            n = [n[0].neg(), n[1].neg(), n[2].neg(), n[3].neg()];
        }
        normals[i] = n;
    }

    // Evaluate all 10 triangular hinges (i < j), spanned by {0,1,2,3,4} \ {i, j}.
    let two_pi = Jet2::constant(2.0 * PI);
    let mut areas = Vec::with_capacity(10);
    let mut thetas = Vec::with_capacity(10);
    let mut epsilons = Vec::with_capacity(10);
    let mut s_regge = Jet2::constant(0.0);

    for i in 0..5 {
        for j in (i + 1)..5 {
            let mut tri = Vec::with_capacity(3);
            for k in 0..5 {
                if k != i && k != j {
                    tri.push(verts[k]);
                }
            }
            let a = vec4_sub(tri[1], tri[0]);
            let b = vec4_sub(tri[2], tri[0]);
            let aa = vec4_dot(a, a);
            let bb = vec4_dot(b, b);
            let ab = vec4_dot(a, b);
            let area = aa.mul(bb).sub(ab.mul(ab)).sqrt().scale(0.5);

            // Interior dihedral angle theta_{ij} = arccos(-n_i . n_j).
            let cos_theta = vec4_dot(normals[i], normals[j]).neg();
            let theta = cos_theta.acos();
            let eps = two_pi.sub(theta);

            s_regge = s_regge.add(area.mul(eps));
            areas.push(area);
            thetas.push(theta);
            epsilons.push(eps);
        }
    }

    SimplexGeometryJet {
        areas,
        thetas,
        epsilons,
        s_regge,
    }
}

fn s_regge_scalar(t: f64) -> f64 {
    evaluate_simplex_jet(t).s_regge.v
}

/// 6th-order central finite difference for 1st derivative.
fn fd6_first(f: fn(f64) -> f64, t: f64, h: f64) -> f64 {
    (-f(t - 3.0 * h) + 9.0 * f(t - 2.0 * h) - 45.0 * f(t - h)
        + 45.0 * f(t + h) - 9.0 * f(t + 2.0 * h) + f(t + 3.0 * h))
        / (60.0 * h)
}

/// 6th-order central finite difference for 2nd derivative.
fn fd6_second(f: fn(f64) -> f64, t: f64, h: f64) -> f64 {
    (2.0 * f(t - 3.0 * h) - 27.0 * f(t - 2.0 * h) + 270.0 * f(t - h) - 490.0 * f(t)
        + 270.0 * f(t + h) - 27.0 * f(t + 2.0 * h) + 2.0 * f(t + 3.0 * h))
        / (180.0 * h * h)
}

#[derive(Debug, Clone, Serialize)]
struct ReggeSchlafliPoint {
    t: f64,
    s_regge: f64,
    s_regge_prime_exact_jet: f64,
    s_regge_prime_fd6: f64,
    sum_a_prime_eps: f64,
    first_order_schlafli_sum_a_theta_prime: f64,
    first_order_regge_identity_error_jet: f64,
    first_order_regge_identity_error_fd6: f64,
    s_regge_double_prime_exact_jet: f64,
    s_regge_double_prime_fd6: f64,
    sum_a_double_prime_eps_plus_a_prime_eps_prime: f64,
    sum_a_theta_double_prime: f64,
    neg_sum_a_prime_theta_prime: f64,
    second_order_schlafli_defect: f64,
    second_order_regge_hessian_error_jet: f64,
    second_order_regge_hessian_error_fd6: f64,
}

#[derive(Debug, Clone, Serialize)]
struct ReggeHessianReport {
    simplex_dimension: usize,
    hinge_count: usize,
    fd6_step_h: f64,
    max_first_order_schlafli_defect: f64,
    max_second_order_schlafli_defect: f64,
    max_second_order_regge_hessian_error_jet: f64,
    max_second_order_regge_hessian_error_fd6: f64,
    points: Vec<ReggeSchlafliPoint>,
}

fn run_regge_schlafli_hessian() -> ReggeHessianReport {
    let ts = [0.0_f64, 0.37, 0.85];
    let h = 2e-2_f64;

    let mut points = Vec::with_capacity(ts.len());
    let mut max_sch1 = 0.0_f64;
    let mut max_sch2 = 0.0_f64;
    let mut max_hess_jet = 0.0_f64;
    let mut max_hess_fd6 = 0.0_f64;

    for &t in &ts {
        let g = evaluate_simplex_jet(t);
        let s_fd1 = fd6_first(s_regge_scalar, t, h);
        let s_fd2 = fd6_second(s_regge_scalar, t, h);

        let sum_a_theta_prime: f64 = g
            .areas
            .iter()
            .zip(g.thetas.iter())
            .map(|(a, th)| a.v * th.d1)
            .sum();
        let sum_a_prime_eps: f64 = g
            .areas
            .iter()
            .zip(g.epsilons.iter())
            .map(|(a, ep)| a.d1 * ep.v)
            .sum();

        let sum_a_theta_double_prime: f64 = g
            .areas
            .iter()
            .zip(g.thetas.iter())
            .map(|(a, th)| a.v * th.d2)
            .sum();
        let neg_sum_a_prime_theta_prime: f64 = -g
            .areas
            .iter()
            .zip(g.thetas.iter())
            .map(|(a, th)| a.d1 * th.d1)
            .sum::<f64>();

        let second_order_schlafli_defect =
            (sum_a_theta_double_prime - neg_sum_a_prime_theta_prime).abs();

        let canonical_hessian: f64 = g
            .areas
            .iter()
            .zip(g.epsilons.iter())
            .map(|(a, ep)| a.d2 * ep.v + a.d1 * ep.d1)
            .sum();

        let err1_jet = (g.s_regge.d1 - sum_a_prime_eps).abs();
        let err1_fd6 = (s_fd1 - sum_a_prime_eps).abs();
        let err2_jet = (g.s_regge.d2 - canonical_hessian).abs();
        let err2_fd6 = (s_fd2 - canonical_hessian).abs();

        max_sch1 = max_sch1.max(sum_a_theta_prime.abs());
        max_sch2 = max_sch2.max(second_order_schlafli_defect);
        max_hess_jet = max_hess_jet.max(err2_jet);
        max_hess_fd6 = max_hess_fd6.max(err2_fd6);

        points.push(ReggeSchlafliPoint {
            t,
            s_regge: g.s_regge.v,
            s_regge_prime_exact_jet: g.s_regge.d1,
            s_regge_prime_fd6: s_fd1,
            sum_a_prime_eps,
            first_order_schlafli_sum_a_theta_prime: sum_a_theta_prime,
            first_order_regge_identity_error_jet: err1_jet,
            first_order_regge_identity_error_fd6: err1_fd6,
            s_regge_double_prime_exact_jet: g.s_regge.d2,
            s_regge_double_prime_fd6: s_fd2,
            sum_a_double_prime_eps_plus_a_prime_eps_prime: canonical_hessian,
            sum_a_theta_double_prime,
            neg_sum_a_prime_theta_prime,
            second_order_schlafli_defect,
            second_order_regge_hessian_error_jet: err2_jet,
            second_order_regge_hessian_error_fd6: err2_fd6,
        });
    }

    ReggeHessianReport {
        simplex_dimension: 4,
        hinge_count: 10,
        fd6_step_h: h,
        max_first_order_schlafli_defect: max_sch1,
        max_second_order_schlafli_defect: max_sch2,
        max_second_order_regge_hessian_error_jet: max_hess_jet,
        max_second_order_regge_hessian_error_fd6: max_hess_fd6,
        points,
    }
}

#[derive(Debug, Clone, Serialize)]
struct Payload {
    crate_name: &'static str,
    trotter_vs_strang: TrotterStrangReport,
    regge_schlafli_hessian: ReggeHessianReport,
}

#[derive(Debug, Clone, Serialize)]
struct SignedResults {
    payload: Payload,
    payload_sha256: String,
}

fn compute_results() -> SignedResults {
    let payload = Payload {
        crate_name: "noncommutative-trotter-and-regge-hessian",
        trotter_vs_strang: run_trotter_vs_strang(),
        regge_schlafli_hessian: run_regge_schlafli_hessian(),
    };
    let canonical_json =
        serde_json::to_string(&payload).expect("serialize canonical payload for sha256");
    let mut hasher = Sha256::new();
    hasher.update(canonical_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    SignedResults {
        payload,
        payload_sha256,
    }
}

fn main() {
    let signed = compute_results();
    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("results.json");
    let pretty = serde_json::to_string_pretty(&signed).expect("serialize signed results");
    fs::write(&out_path, format!("{pretty}\n")).expect("write results.json");

    let ts = &signed.payload.trotter_vs_strang;
    let rh = &signed.payload.regge_schlafli_hessian;

    println!("=== noncommutative-trotter-and-regge-hessian ===");
    println!(
        "Generators: dim={}, ||[A,B]||_F={:.6}, max_unitarity_defect={:.3e}",
        ts.matrix_dimension, ts.commutator_frobenius_norm, ts.max_unitarity_defect_all_n
    );
    for r in &ts.rows {
        println!(
            "  n={:3} | err_1={:.6e} (ratio={:?}, p={:?}) | err_2={:.6e} (ratio={:?}, p={:?})",
            r.steps_n,
            r.lie_trotter_error_frobenius,
            r.lie_trotter_ratio_to_prev.map(|x| (x * 1e4).round() / 1e4),
            r.lie_trotter_empirical_order
                .map(|x| (x * 1e4).round() / 1e4),
            r.strang_error_frobenius,
            r.strang_ratio_to_prev.map(|x| (x * 1e4).round() / 1e4),
            r.strang_empirical_order.map(|x| (x * 1e4).round() / 1e4),
        );
    }
    println!(
        "4D Regge-Schlafli Hessian (10 hinges): max_sch1={:.3e}, max_sch2={:.3e}, max_hess_jet={:.3e}, max_hess_fd6={:.3e}",
        rh.max_first_order_schlafli_defect,
        rh.max_second_order_schlafli_defect,
        rh.max_second_order_regge_hessian_error_jet,
        rh.max_second_order_regge_hessian_error_fd6,
    );
    println!("payload_sha256: {}", signed.payload_sha256);
    println!("wrote: {}", out_path.display());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_trotter_strang_orders_and_unitarity() {
        let res = compute_results();
        let ts = &res.payload.trotter_vs_strang;
        assert!(ts.commutator_frobenius_norm > 1.0);
        assert!(ts.max_unitarity_defect_all_n < 1e-13);
        assert!((ts.final_lie_trotter_ratio - 0.5).abs() < 0.01);
        assert!((ts.final_strang_ratio - 0.25).abs() < 0.01);
        assert!((ts.final_lie_trotter_order - 1.0).abs() < 0.02);
        assert!((ts.final_strang_order - 2.0).abs() < 0.02);
    }

    #[test]
    fn verify_4d_regge_schlafli_second_order_hessian() {
        let res = compute_results();
        let rh = &res.payload.regge_schlafli_hessian;
        assert_eq!(rh.hinge_count, 10);
        assert!(rh.max_first_order_schlafli_defect < 1e-13);
        assert!(rh.max_second_order_schlafli_defect < 1e-13);
        assert!(rh.max_second_order_regge_hessian_error_jet < 1e-13);
        assert!(rh.max_second_order_regge_hessian_error_fd6 < 1e-10);
    }
}
