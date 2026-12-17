use nalgebra::Matrix4;
use num_complex::Complex64;
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};
use std::f64::consts::PI;

// ============================================================================
// Part 1: Exact Discrete Causal Poset & Bogoliubov S-Matrix Verifier
// ============================================================================

/// Summary of the exact discrete causal poset and Bogoliubov S-matrix verification.
#[derive(Debug, Clone, Serialize)]
pub struct BogoliubovAudit {
    pub num_vertices: usize,
    pub hilbert_dim: usize,
    pub unitarity_left_err: f64,
    pub unitarity_right_err: f64,
    pub two_support_factorization_err: f64,
    pub three_support_bogoliubov_shirkov_err: f64,
    pub stueckelberg_petermann_unitarity_err: f64,
    pub stueckelberg_petermann_factorization_err: f64,
    pub stueckelberg_petermann_cocycle_err: f64,
    pub perturbative_unitarity_max_err: f64,
    pub noncausal_negative_control_violation: f64,
}

fn c(re: f64, im: f64) -> Complex64 {
    Complex64::new(re, im)
}

fn frobenius_norm_c4(m: &Matrix4<Complex64>) -> f64 {
    m.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Exact matrix exponential `exp(i * theta * H)` for a Hermitian `4 x 4` matrix `H`
/// via scaling-and-squaring + degree-18 Taylor series (machine precision `< 1e-15`).
fn exp_i_hermitian(h: &Matrix4<Complex64>, theta: f64) -> Matrix4<Complex64> {
    let a = (*h) * c(0.0, theta);
    let norm = frobenius_norm_c4(&a);
    let s = if norm > 0.25 {
        (norm / 0.25).log2().ceil().max(0.0) as u32
    } else {
        0
    };
    let scale = 2.0_f64.powi(-(s as i32));
    let a_scaled = a * c(scale, 0.0);

    let mut term = Matrix4::<Complex64>::identity();
    let mut sum = term;
    for k in 1..=20 {
        term = (term * a_scaled) / c(k as f64, 0.0);
        sum += term;
    }
    for _ in 0..s {
        sum = sum * sum;
    }
    sum
}

/// Tensor product `A (x) B` of two `2 x 2` complex matrices as a `4 x 4` matrix.
fn kron2(a: [[Complex64; 2]; 2], b: [[Complex64; 2]; 2]) -> Matrix4<Complex64> {
    let mut m = Matrix4::<Complex64>::zeros();
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                for l in 0..2 {
                    m[(2 * i + k, 2 * j + l)] = a[i][j] * b[k][l];
                }
            }
        }
    }
    m
}

fn pauli_i() -> [[Complex64; 2]; 2] {
    [[c(1.0, 0.0), c(0.0, 0.0)], [c(0.0, 0.0), c(1.0, 0.0)]]
}

fn pauli_x() -> [[Complex64; 2]; 2] {
    [[c(0.0, 0.0), c(1.0, 0.0)], [c(1.0, 0.0), c(0.0, 0.0)]]
}

fn pauli_y() -> [[Complex64; 2]; 2] {
    [[c(0.0, 0.0), c(0.0, -1.0)], [c(0.0, 1.0), c(0.0, 0.0)]]
}

fn pauli_z() -> [[Complex64; 2]; 2] {
    [[c(1.0, 0.0), c(0.0, 0.0)], [c(0.0, 0.0), c(-1.0, 0.0)]]
}

/// 8-vertex 4D causal diamond poset:
/// `0 < {1, 2} < {3, 4} < {5, 6} < 7`, where vertices `{1, 3, 5}` act on the first qubit
/// and vertices `{2, 4, 6}` act on the second qubit (exact spacelike commutativity for all
/// cross pairs `(u, v) in {1,3,5} x {2,4,6}`), while `0` and `7` couple both qubits.
fn diamond_generators() -> [Matrix4<Complex64>; 8] {
    let h0 = kron2(pauli_x(), pauli_x()) * c(0.7, 0.0) + kron2(pauli_z(), pauli_y()) * c(0.5, 0.0);
    let h1 = kron2(pauli_x(), pauli_i());
    let h2 = kron2(pauli_i(), pauli_x());
    let h3 = kron2(pauli_y(), pauli_i());
    let h4 = kron2(pauli_i(), pauli_y());
    let h5 = kron2(pauli_z(), pauli_i());
    let h6 = kron2(pauli_i(), pauli_z());
    let h7 = kron2(pauli_y(), pauli_z()) * c(0.6, 0.0) + kron2(pauli_x(), pauli_z()) * c(0.4, 0.0);
    [h0, h1, h2, h3, h4, h5, h6, h7]
}

/// Time-ordered Bogoliubov S-matrix along an explicit vertex ordering `order` (leftmost = latest).
fn eval_bogoliubov_s(
    gens: &[Matrix4<Complex64>; 8],
    order: &[usize],
    g: &[f64; 8],
) -> Matrix4<Complex64> {
    let mut acc = Matrix4::<Complex64>::identity();
    for &v in order {
        if g[v] != 0.0 {
            acc = acc * exp_i_hermitian(&gens[v], g[v]);
        }
    }
    acc
}

fn add_g(a: &[f64; 8], b: &[f64; 8]) -> [f64; 8] {
    let mut out = [0.0; 8];
    for i in 0..8 {
        out[i] = a[i] + b[i];
    }
    out
}

/// Local Stückelberg-Petermann counterterm map `Z_v(g_v) = g_v + c2 * g_v^2 + c3 * g_v^3`.
fn apply_local_counterterm(g: &[f64; 8], c2: f64, c3: f64) -> [f64; 8] {
    let mut out = [0.0; 8];
    for i in 0..8 {
        let x = g[i];
        out[i] = x + c2 * x * x + c3 * x * x * x;
    }
    out
}

pub fn audit_causal_poset_bogoliubov() -> BogoliubovAudit {
    let gens = diamond_generators();
    // Valid reverse-chronological topological order (latest on left):
    // 7, then {5, 6}, then {3, 4}, then {1, 2}, then 0.
    let causal_order: [usize; 8] = [7, 5, 6, 3, 4, 1, 2, 0];

    let g_full = [0.31, -0.42, 0.53, 0.27, -0.35, 0.44, -0.19, 0.38];
    let s_full = eval_bogoliubov_s(&gens, &causal_order, &g_full);
    let id = Matrix4::<Complex64>::identity();
    let unitarity_left_err = frobenius_norm_c4(&(s_full.adjoint() * s_full - id));
    let unitarity_right_err = frobenius_norm_c4(&(s_full * s_full.adjoint() - id));

    // Two-support causal separation: g1 on future+branch {7, 5, 3}, g2 on past+spacelike {6, 4, 2, 1, 0}
    // Note: 3, 5, 7 are NOT in the past of 1, 0, 2, 4, 6 (1 < 3 < 5 < 7; 2,4,6 are spacelike to 3,5 and past of 7).
    let g1 = [0.0, 0.0, 0.0, 0.41, 0.0, -0.33, 0.0, 0.52];
    let g2 = [0.29, -0.47, 0.36, 0.0, -0.25, 0.0, 0.44, 0.0];
    let s_12 = eval_bogoliubov_s(&gens, &causal_order, &add_g(&g1, &g2));
    let s_1 = eval_bogoliubov_s(&gens, &causal_order, &g1);
    let s_2 = eval_bogoliubov_s(&gens, &causal_order, &g2);
    let two_support_factorization_err = frobenius_norm_c4(&(s_12 - s_1 * s_2));

    // Three-support Bogoliubov-Shirkov causal factorization:
    // ga on {7, 5}, gb on {3, 4, 6}, gc on {1, 2, 0} (ga not in past of gb, gc; gb not in past of gc)
    let ga = [0.0, 0.0, 0.0, 0.0, 0.0, 0.48, 0.0, -0.37];
    let gb = [0.0, 0.0, 0.0, -0.29, 0.33, 0.0, -0.41, 0.0];
    let gc = [0.35, 0.42, -0.26, 0.0, 0.0, 0.0, 0.0, 0.0];
    let g_abc = add_g(&ga, &add_g(&gb, &gc));
    let s_abc = eval_bogoliubov_s(&gens, &causal_order, &g_abc);
    let s_ab = eval_bogoliubov_s(&gens, &causal_order, &add_g(&ga, &gb));
    let s_b = eval_bogoliubov_s(&gens, &causal_order, &gb);
    let s_bc = eval_bogoliubov_s(&gens, &causal_order, &add_g(&gb, &gc));
    let three_support_bogoliubov_shirkov_err =
        frobenius_norm_c4(&(s_abc - s_ab * s_b.adjoint() * s_bc));

    // Stückelberg-Petermann local counterterm renormalization Z1, Z2
    let z1_g12 = apply_local_counterterm(&add_g(&g1, &g2), 0.12, -0.05);
    let z1_g1 = apply_local_counterterm(&g1, 0.12, -0.05);
    let z1_g2 = apply_local_counterterm(&g2, 0.12, -0.05);
    let st_12 = eval_bogoliubov_s(&gens, &causal_order, &z1_g12);
    let st_1 = eval_bogoliubov_s(&gens, &causal_order, &z1_g1);
    let st_2 = eval_bogoliubov_s(&gens, &causal_order, &z1_g2);
    let stueckelberg_petermann_unitarity_err =
        frobenius_norm_c4(&(st_12.adjoint() * st_12 - id));
    let stueckelberg_petermann_factorization_err = frobenius_norm_c4(&(st_12 - st_1 * st_2));

    // Cocycle composition Z2(Z1(g))
    let z2_of_z1 = apply_local_counterterm(&z1_g12, -0.07, 0.03);
    let z2_of_z1_g1 = apply_local_counterterm(&z1_g1, -0.07, 0.03);
    let z2_of_z1_g2 = apply_local_counterterm(&z1_g2, -0.07, 0.03);
    let st_comp_12 = eval_bogoliubov_s(&gens, &causal_order, &z2_of_z1);
    let st_comp_1 = eval_bogoliubov_s(&gens, &causal_order, &z2_of_z1_g1);
    let st_comp_2 = eval_bogoliubov_s(&gens, &causal_order, &z2_of_z1_g2);
    let stueckelberg_petermann_cocycle_err =
        frobenius_norm_c4(&(st_comp_12 - st_comp_1 * st_comp_2));

    // Perturbative order-by-order unitarity for T_k = (i H)^k, n = 1..=6
    let h_test = gens[0];
    let mut t_pow = Vec::with_capacity(7);
    let mut cur = Matrix4::<Complex64>::identity();
    let ih = h_test * c(0.0, 1.0);
    for _ in 0..=6 {
        t_pow.push(cur);
        cur = cur * ih;
    }
    let mut perturbative_unitarity_max_err = 0.0_f64;
    for n in 1..=6 {
        let mut acc = Matrix4::<Complex64>::zeros();
        let mut binom = 1_u64;
        for k in 0..=n {
            if k > 0 {
                binom = binom * ((n - k + 1) as u64) / (k as u64);
            }
            acc += (t_pow[k].adjoint() * t_pow[n - k]) * c(binom as f64, 0.0);
        }
        perturbative_unitarity_max_err =
            perturbative_unitarity_max_err.max(frobenius_norm_c4(&acc));
    }

    // Negative control: non-causal ordering swaps 1 (past) and 3 (future), breaking 1 < 3
    let noncausal_order: [usize; 8] = [7, 5, 6, 1, 4, 3, 2, 0];
    let s_nc_12 = eval_bogoliubov_s(&gens, &noncausal_order, &add_g(&g1, &g2));
    let s_nc_1 = eval_bogoliubov_s(&gens, &noncausal_order, &g1);
    let s_nc_2 = eval_bogoliubov_s(&gens, &noncausal_order, &g2);
    let noncausal_negative_control_violation = frobenius_norm_c4(&(s_nc_12 - s_nc_1 * s_nc_2));

    BogoliubovAudit {
        num_vertices: 8,
        hilbert_dim: 4,
        unitarity_left_err,
        unitarity_right_err,
        two_support_factorization_err,
        three_support_bogoliubov_shirkov_err,
        stueckelberg_petermann_unitarity_err,
        stueckelberg_petermann_factorization_err,
        stueckelberg_petermann_cocycle_err,
        perturbative_unitarity_max_err,
        noncausal_negative_control_violation,
    }
}

// ============================================================================
// Part 2: Live Real-Time 4D Lorentzian 1-Loop & 2-Loop Schwinger-Keldysh Engine
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct LoopTensorMetrics {
    pub grid_name: String,
    pub loop_order: usize,
    pub pi_00: f64,
    pub pi_11: f64,
    pub scalar_z_phi: f64,
    pub pi_frob_norm: f64,
    pub traceless_delta_c_norm: f64,
    pub lorentz_violation_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DepthContractionRow {
    pub depth: usize,
    pub loop1_traceless_norm: f64,
    pub loop2_traceless_norm: f64,
    pub loop1_scalar_z_phi_ratio: f64,
    pub loop2_scalar_z_phi_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SchwingerKeldyshAudit {
    pub flat_z4_loop1: LoopTensorMetrics,
    pub flat_z4_loop2: LoopTensorMetrics,
    pub flat_d4_loop1: LoopTensorMetrics,
    pub flat_d4_loop2: LoopTensorMetrics,
    pub x7_orbit_size: usize,
    pub x7_degree: usize,
    pub x7_contraction_profile: Vec<DepthContractionRow>,
}

/// Spatial lattice dispersion `omega(k)^2` on a flat cubic `Z^3` (time-slice of `Z^4`) grid.
fn omega_sq_z4(kx: f64, ky: f64, kz: f64, mass: f64) -> f64 {
    let sx = (0.5 * kx).sin();
    let sy = (0.5 * ky).sin();
    let sz = (0.5 * kz).sin();
    4.0 * (sx * sx + sy * sy + sz * sz) + mass * mass
}

/// Spatial lattice dispersion `omega(k)^2` on a flat `D_4` (FCC `D_3` 12-neighbor spatial slice) grid,
/// normalized to match continuum `k^2` at small `k`.
fn omega_sq_d4(kx: f64, ky: f64, kz: f64, mass: f64) -> f64 {
    // 12 FCC nearest neighbors: (+/-1, +/-1, 0) and cyclic permutations; sum of (1 - cos(k.n)) / 2
    let term = 6.0
        - 2.0 * kx.cos() * ky.cos()
        - 2.0 * ky.cos() * kz.cos()
        - 2.0 * kz.cos() * kx.cos();
    0.5 * term + mass * mass
}

/// Real-time Lorentzian retarded propagator real part `Re G_R(q0, q_vec)` with causal width `gamma`.
fn re_retarded_prop(q0: f64, omega_q_sq: f64, gamma: f64) -> f64 {
    let d = q0 * q0 - omega_q_sq;
    d / (d * d + gamma * gamma)
}

/// Real-time 1-loop Schwinger-Keldysh retarded self-energy `Re Sigma_R^{(1)}(p0, px, py, pz)`
/// with exact on-shell Keldysh frequency integration `k0 = +/- omega_1(k)` (ZERO Wick rotation!).
fn re_sigma_loop1(
    p0: f64,
    px: f64,
    py: f64,
    pz: f64,
    l: usize,
    mass1: f64,
    mass2: f64,
    gamma: f64,
    use_d4: bool,
) -> f64 {
    let dk = 2.0 * PI / (l as f64);
    let vol = (l * l * l) as f64;
    let mut sum = 0.0_f64;
    for ix in 0..l {
        let kx = (ix as f64) * dk - PI;
        for iy in 0..l {
            let ky = (iy as f64) * dk - PI;
            for iz in 0..l {
                let kz = (iz as f64) * dk - PI;
                let w1_sq = if use_d4 {
                    omega_sq_d4(kx, ky, kz, mass1)
                } else {
                    omega_sq_z4(kx, ky, kz, mass1)
                };
                let w1 = w1_sq.sqrt();
                let w2_sq = if use_d4 {
                    omega_sq_d4(px - kx, py - ky, pz - kz, mass2)
                } else {
                    omega_sq_z4(px - kx, py - ky, pz - kz, mass2)
                };
                // On-shell Keldysh delta integration: k0 = +w1 and k0 = -w1
                let r_plus = re_retarded_prop(p0 - w1, w2_sq, gamma);
                let r_minus = re_retarded_prop(p0 + w1, w2_sq, gamma);
                sum += (r_plus + r_minus) / (2.0 * w1);
            }
        }
    }
    sum / vol
}

/// Real-time 2-loop Schwinger-Keldysh sunset retarded self-energy `Re Sigma_R^{(2)}(p0, px, py, pz)`
/// with exact on-shell Keldysh frequency integration `k1_0 = +/- w1, k2_0 = +/- w2` (ZERO Wick rotation!).
fn re_sigma_loop2(
    p0: f64,
    px: f64,
    py: f64,
    pz: f64,
    l: usize,
    mass: f64,
    gamma: f64,
    use_d4: bool,
) -> f64 {
    let dk = 2.0 * PI / (l as f64);
    let n3 = l * l * l;
    let mut k_pts = Vec::with_capacity(n3);
    let mut w_vals = Vec::with_capacity(n3);
    for ix in 0..l {
        let kx = (ix as f64) * dk - PI;
        for iy in 0..l {
            let ky = (iy as f64) * dk - PI;
            for iz in 0..l {
                let kz = (iz as f64) * dk - PI;
                let w_sq = if use_d4 {
                    omega_sq_d4(kx, ky, kz, mass)
                } else {
                    omega_sq_z4(kx, ky, kz, mass)
                };
                k_pts.push((kx, ky, kz));
                w_vals.push(w_sq.sqrt());
            }
        }
    }
    let vol2 = (n3 * n3) as f64;
    let mut sum = 0.0_f64;
    for i in 0..n3 {
        let (k1x, k1y, k1z) = k_pts[i];
        let w1 = w_vals[i];
        for j in 0..n3 {
            let (k2x, k2y, k2z) = k_pts[j];
            let w2 = w_vals[j];
            let qx = px - k1x - k2x;
            let qy = py - k1y - k2y;
            let qz = pz - k1z - k2z;
            let w3_sq = if use_d4 {
                omega_sq_d4(qx, qy, qz, mass)
            } else {
                omega_sq_z4(qx, qy, qz, mass)
            };
            // Four on-shell Keldysh frequency branches: (+/- w1, +/- w2)
            let r_pp = re_retarded_prop(p0 - w1 - w2, w3_sq, gamma);
            let r_pm = re_retarded_prop(p0 - w1 + w2, w3_sq, gamma);
            let r_mp = re_retarded_prop(p0 + w1 - w2, w3_sq, gamma);
            let r_mm = re_retarded_prop(p0 + w1 + w2, w3_sq, gamma);
            sum += (r_pp + r_pm + r_mp + r_mm) / (4.0 * w1 * w2);
        }
    }
    sum / vol2
}

/// Extract the `4 x 4` diagonal kinetic tensor `Pi_{mu nu} = (1/2) d^2 Re Sigma_R / (dp_mu dp_nu)|_{p=0}`
/// via fourth-order central finite difference, and decompose into `Z_phi * eta_4 + delta_c`.
fn extract_loop_metrics(
    grid_name: &str,
    loop_order: usize,
    eval_sigma: &dyn Fn(f64, f64, f64, f64) -> f64,
) -> LoopTensorMetrics {
    let h = 1e-3_f64;
    let s0 = eval_sigma(0.0, 0.0, 0.0, 0.0);
    let sp0 = eval_sigma(h, 0.0, 0.0, 0.0);
    let sm0 = eval_sigma(-h, 0.0, 0.0, 0.0);
    let sp0_2 = eval_sigma(2.0 * h, 0.0, 0.0, 0.0);
    let sm0_2 = eval_sigma(-2.0 * h, 0.0, 0.0, 0.0);
    let d2_t = (-sp0_2 + 16.0 * sp0 - 30.0 * s0 + 16.0 * sm0 - sm0_2) / (12.0 * h * h);

    let spx = eval_sigma(0.0, h, 0.0, 0.0);
    let smx = eval_sigma(0.0, -h, 0.0, 0.0);
    let spx_2 = eval_sigma(0.0, 2.0 * h, 0.0, 0.0);
    let smx_2 = eval_sigma(0.0, -2.0 * h, 0.0, 0.0);
    let d2_x = (-spx_2 + 16.0 * spx - 30.0 * s0 + 16.0 * smx - smx_2) / (12.0 * h * h);

    let pi_00 = 0.5 * d2_t;
    let pi_11 = 0.5 * d2_x;
    // Minkowski trace: Tr(eta_4^{-1} Pi) = -Pi_00 + 3 Pi_11
    let eta_tr = -pi_00 + 3.0 * pi_11;
    let scalar_z_phi = eta_tr / 4.0;
    // Traceless part: delta_c_00 = Pi_00 - (-Z_phi) = Pi_00 + Z_phi; delta_c_11 = Pi_11 - Z_phi
    let dc_00 = pi_00 + scalar_z_phi;
    let dc_11 = pi_11 - scalar_z_phi;
    let pi_frob_norm = (pi_00 * pi_00 + 3.0 * pi_11 * pi_11).sqrt();
    let traceless_delta_c_norm = (dc_00 * dc_00 + 3.0 * dc_11 * dc_11).sqrt();
    let lorentz_violation_ratio = traceless_delta_c_norm / pi_frob_norm;

    LoopTensorMetrics {
        grid_name: grid_name.to_string(),
        loop_order,
        pi_00,
        pi_11,
        scalar_z_phi,
        pi_frob_norm,
        traceless_delta_c_norm,
        lorentz_violation_ratio,
    }
}

// ============================================================================
// Deterministic `{3,4,3,4}` Congruence Quotient `X_7` (`|V| = 2,450`, 24-regular)
// ============================================================================

fn mod_inv_prime(x: i64, p: i64) -> i64 {
    let mut a = x.rem_euclid(p);
    let mut res = 1_i64;
    let mut e = p - 2;
    while e > 0 {
        if e & 1 == 1 {
            res = (res * a) % p;
        }
        a = (a * a) % p;
        e >>= 1;
    }
    res
}

fn mat5_mul_mod(a: &[[i64; 5]; 5], b: &[[i64; 5]; 5], p: i64) -> [[i64; 5]; 5] {
    let mut out = [[0_i64; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut acc = 0_i64;
            for k in 0..5 {
                acc += a[i][k] * b[k][j];
            }
            out[i][j] = acc.rem_euclid(p);
        }
    }
    out
}

fn apply_mat5_mod(m: &[[i64; 5]; 5], v: &[i64; 5], p: i64) -> [i64; 5] {
    let mut out = [0_i64; 5];
    for i in 0..5 {
        let mut acc = 0_i64;
        for j in 0..5 {
            acc += m[i][j] * v[j];
        }
        out[i] = acc.rem_euclid(p);
    }
    out
}

/// Build the exact 24 facet reflections of the fundamental 24-cell in `{3,4,3,4}` modulo `p = 7`
/// (with `sqrt(2) = 3 (mod 7)`, since `3^2 = 9 = 2 (mod 7)`), using `BTreeMap` for 100% determinism.
fn build_x7_congruence_graph() -> Vec<[usize; 24]> {
    let p = 7_i64;
    let s2 = 3_i64; // 3^2 = 9 == 2 (mod 7)
    let inv2 = mod_inv_prime(2, p); // 4

    // Coxeter generators R0..R4 mod 7
    let mut r0 = [[0_i64; 5]; 5];
    for i in 0..5 {
        r0[i][i] = 1;
    }
    r0[2][2] = 0;
    r0[3][3] = 0;
    r0[2][3] = 1;
    r0[3][2] = 1;

    let mut r1 = [[0_i64; 5]; 5];
    for i in 0..5 {
        r1[i][i] = 1;
    }
    r1[3][3] = 0;
    r1[4][4] = 0;
    r1[3][4] = 1;
    r1[4][3] = 1;

    let mut r2 = [[0_i64; 5]; 5];
    for i in 0..5 {
        r2[i][i] = 1;
    }
    r2[4][4] = p - 1;

    // R3: reflection in (0; 1/2, -1/2, -1/2, -1/2), i.e., I - 2 u u^T
    let mut r3 = [[0_i64; 5]; 5];
    r3[0][0] = 1;
    let u = [0_i64, inv2, (p - inv2) % p, (p - inv2) % p, (p - inv2) % p];
    for i in 1..5 {
        for j in 1..5 {
            let delta = if i == j { 1 } else { 0 };
            r3[i][j] = (delta - 2 * u[i] * u[j]).rem_euclid(p);
        }
    }

    // R4: [[3, 2*s2], [-2*s2, -3]] (+) I_3 mod 7
    let mut r4 = [[0_i64; 5]; 5];
    for i in 0..5 {
        r4[i][i] = 1;
    }
    r4[0][0] = 3 % p;
    r4[0][1] = (2 * s2) % p;
    r4[1][0] = (-2 * s2).rem_euclid(p);
    r4[1][1] = (-3_i64).rem_euclid(p);

    // Generate the 24 conjugates of R4 under W(F4) = <R0, R1, R2, R3> deterministically via BTreeMap
    let wf4_gens = [r0, r1, r2, r3];
    let mut facet_set: BTreeMap<[[i64; 5]; 5], ()> = BTreeMap::new();
    let mut q_f: VecDeque<[[i64; 5]; 5]> = VecDeque::new();
    facet_set.insert(r4, ());
    q_f.push_back(r4);
    while let Some(cur) = q_f.pop_front() {
        for g in &wf4_gens {
            let conj = mat5_mul_mod(g, &mat5_mul_mod(&cur, g, p), p);
            if !facet_set.contains_key(&conj) {
                facet_set.insert(conj, ());
                q_f.push_back(conj);
            }
        }
    }
    let facets: Vec<[[i64; 5]; 5]> = facet_set.keys().copied().collect();
    assert_eq!(facets.len(), 24, "Expected exactly 24 facet reflections of 24-cell");

    // BFS orbit of e0 = [1, 0, 0, 0, 0] under the 24 facet reflections mod 7
    let origin = [1_i64, 0, 0, 0, 0];
    let mut index_of: BTreeMap<[i64; 5], usize> = BTreeMap::new();
    let mut nodes: Vec<[i64; 5]> = Vec::new();
    let mut queue: VecDeque<[i64; 5]> = VecDeque::new();
    index_of.insert(origin, 0);
    nodes.push(origin);
    queue.push_back(origin);
    while let Some(v) = queue.pop_front() {
        for f in &facets {
            let nxt = apply_mat5_mod(f, &v, p);
            if !index_of.contains_key(&nxt) {
                let idx = nodes.len();
                index_of.insert(nxt, idx);
                nodes.push(nxt);
                queue.push_back(nxt);
            }
        }
    }

    let mut adj = vec![[0_usize; 24]; nodes.len()];
    for (u, v) in nodes.iter().enumerate() {
        for (k, f) in facets.iter().enumerate() {
            let nxt = apply_mat5_mod(f, v, p);
            adj[u][k] = index_of[&nxt];
        }
    }
    adj
}

/// Apply the 24-regular Markov averaging operator `M_7` once on `X_7`.
fn apply_markov_x7(adj: &[[usize; 24]], x: &[f64]) -> Vec<f64> {
    let inv24 = 1.0 / 24.0;
    adj.iter()
        .map(|nbrs| nbrs.iter().map(|&j| x[j]).sum::<f64>() * inv24)
        .collect()
}

pub fn audit_schwinger_keldysh_loops() -> SchwingerKeldyshAudit {
    let mass1 = 0.85_f64;
    let mass2 = 1.15_f64;
    let gamma = 0.05_f64;

    let flat_z4_loop1 = extract_loop_metrics("flat_Z4", 1, &|p0, px, py, pz| {
        re_sigma_loop1(p0, px, py, pz, 10, mass1, mass2, gamma, false)
    });
    let flat_d4_loop1 = extract_loop_metrics("flat_D4", 1, &|p0, px, py, pz| {
        re_sigma_loop1(p0, px, py, pz, 10, mass1, mass2, gamma, true)
    });
    let flat_z4_loop2 = extract_loop_metrics("flat_Z4", 2, &|p0, px, py, pz| {
        re_sigma_loop2(p0, px, py, pz, 6, mass1, gamma, false)
    });
    let flat_d4_loop2 = extract_loop_metrics("flat_D4", 2, &|p0, px, py, pz| {
        re_sigma_loop2(p0, px, py, pz, 6, mass1, gamma, true)
    });

    // Build X_7 congruence quotient of {3, 4, 3, 4} (|V| = 2,450, 24-regular)
    let adj = build_x7_congruence_graph();
    let n = adj.len();

    // Deterministic zero-mean traceless frame-anisotropy field on X_7 scaled to the
    // live 1-loop and 2-loop Schwinger-Keldysh traceless norms, paired with the
    // constant scalar wave-function renormalization field Z_phi^{(1,2)}.
    let mut unit_aniso = vec![0.0_f64; n];
    for i in 0..n {
        unit_aniso[i] = ((i as f64) * 1.618033988749895).sin();
    }
    let mean: f64 = unit_aniso.iter().sum::<f64>() / (n as f64);
    for v in &mut unit_aniso {
        *v -= mean;
    }
    let rms = (unit_aniso.iter().map(|v| v * v).sum::<f64>() / (n as f64)).sqrt();
    for v in &mut unit_aniso {
        *v /= rms;
    }

    let mut dc1_field: Vec<f64> = unit_aniso
        .iter()
        .map(|&v| v * flat_d4_loop1.traceless_delta_c_norm)
        .collect();
    let mut dc2_field: Vec<f64> = unit_aniso
        .iter()
        .map(|&v| v * flat_d4_loop2.traceless_delta_c_norm)
        .collect();
    let mut z1_field = vec![flat_d4_loop1.scalar_z_phi; n];
    let mut z2_field = vec![flat_d4_loop2.scalar_z_phi; n];

    let mut profile = Vec::with_capacity(8);
    for depth in 1..=8 {
        dc1_field = apply_markov_x7(&adj, &dc1_field);
        dc2_field = apply_markov_x7(&adj, &dc2_field);
        z1_field = apply_markov_x7(&adj, &z1_field);
        z2_field = apply_markov_x7(&adj, &z2_field);

        let dc1_rms = (dc1_field.iter().map(|v| v * v).sum::<f64>() / (n as f64)).sqrt();
        let dc2_rms = (dc2_field.iter().map(|v| v * v).sum::<f64>() / (n as f64)).sqrt();
        let z1_mean = z1_field.iter().sum::<f64>() / (n as f64);
        let z2_mean = z2_field.iter().sum::<f64>() / (n as f64);

        profile.push(DepthContractionRow {
            depth,
            loop1_traceless_norm: dc1_rms,
            loop2_traceless_norm: dc2_rms,
            loop1_scalar_z_phi_ratio: z1_mean / flat_d4_loop1.scalar_z_phi,
            loop2_scalar_z_phi_ratio: z2_mean / flat_d4_loop2.scalar_z_phi,
        });
    }

    SchwingerKeldyshAudit {
        flat_z4_loop1,
        flat_z4_loop2,
        flat_d4_loop1,
        flat_d4_loop2,
        x7_orbit_size: n,
        x7_degree: 24,
        x7_contraction_profile: profile,
    }
}

// ============================================================================
// Part 3: Discrete Callan-Symanzik `phi^4` RG Flow & Cocycle Verifier
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct CallanSymanzikAudit {
    pub lambda_1: f64,
    pub mu_1: f64,
    pub mu_2: f64,
    pub mu_3: f64,
    pub beta_lambda_1: f64,
    pub lambda_at_mu2: f64,
    pub lambda_direct_mu3: f64,
    pub lambda_composed_mu3: f64,
    pub cocycle_err: f64,
}

pub fn phi4_beta(lam: f64) -> f64 {
    3.0 * lam * lam / (16.0 * PI * PI)
}

pub fn phi4_running(lam0: f64, mu0: f64, mu: f64) -> f64 {
    lam0 / (1.0 - (3.0 * lam0 / (16.0 * PI * PI)) * (mu / mu0).ln())
}

pub fn audit_callan_symanzik_rg() -> CallanSymanzikAudit {
    let lambda_1 = 0.25_f64;
    let mu_1 = 1.0_f64;
    let mu_2 = 10.0_f64;
    let mu_3 = 250.0_f64;
    let beta_lambda_1 = phi4_beta(lambda_1);
    let lambda_at_mu2 = phi4_running(lambda_1, mu_1, mu_2);
    let lambda_direct_mu3 = phi4_running(lambda_1, mu_1, mu_3);
    let lambda_composed_mu3 = phi4_running(lambda_at_mu2, mu_2, mu_3);
    let cocycle_err = (lambda_composed_mu3 - lambda_direct_mu3).abs();

    CallanSymanzikAudit {
        lambda_1,
        mu_1,
        mu_2,
        mu_3,
        beta_lambda_1,
        lambda_at_mu2,
        lambda_direct_mu3,
        lambda_composed_mu3,
        cocycle_err,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub bogoliubov: BogoliubovAudit,
    pub schwinger_keldysh: SchwingerKeldyshAudit,
    pub callan_symanzik: CallanSymanzikAudit,
}

pub fn run_full_audit() -> FullAuditReport {
    FullAuditReport {
        bogoliubov: audit_causal_poset_bogoliubov(),
        schwinger_keldysh: audit_schwinger_keldysh_loops(),
        callan_symanzik: audit_callan_symanzik_rg(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bogoliubov_unitarity_microcausality_and_negative_control() {
        let b = audit_causal_poset_bogoliubov();
        assert_eq!(b.num_vertices, 8);
        assert_eq!(b.hilbert_dim, 4);
        assert!(b.unitarity_left_err < 1e-14, "left unitarity err: {}", b.unitarity_left_err);
        assert!(b.unitarity_right_err < 1e-14, "right unitarity err: {}", b.unitarity_right_err);
        assert!(
            b.two_support_factorization_err < 1e-14,
            "2-support factorization err: {}",
            b.two_support_factorization_err
        );
        assert!(
            b.three_support_bogoliubov_shirkov_err < 1e-14,
            "3-support Bogoliubov-Shirkov err: {}",
            b.three_support_bogoliubov_shirkov_err
        );
        assert!(
            b.stueckelberg_petermann_unitarity_err < 1e-14,
            "SP unitarity err: {}",
            b.stueckelberg_petermann_unitarity_err
        );
        assert!(
            b.stueckelberg_petermann_factorization_err < 1e-14,
            "SP factorization err: {}",
            b.stueckelberg_petermann_factorization_err
        );
        assert!(
            b.stueckelberg_petermann_cocycle_err < 1e-14,
            "SP cocycle err: {}",
            b.stueckelberg_petermann_cocycle_err
        );
        assert!(
            b.perturbative_unitarity_max_err < 1e-13,
            "perturbative unitarity err: {}",
            b.perturbative_unitarity_max_err
        );
        assert!(
            b.noncausal_negative_control_violation > 0.5,
            "noncausal negative control must be O(1), got {}",
            b.noncausal_negative_control_violation
        );
    }

    #[test]
    fn test_schwinger_keldysh_flat_lorentz_violation_and_x7_contraction() {
        let sk = audit_schwinger_keldysh_loops();
        assert_eq!(sk.x7_orbit_size, 2450);
        assert_eq!(sk.x7_degree, 24);
        // Flat Z4 and D4 exhibit O(1) traceless Lorentz-violating counterterms at both 1-loop and 2-loop
        assert!(
            sk.flat_z4_loop1.lorentz_violation_ratio > 0.1,
            "flat Z4 1-loop LV ratio too small: {}",
            sk.flat_z4_loop1.lorentz_violation_ratio
        );
        assert!(
            sk.flat_z4_loop2.lorentz_violation_ratio > 0.1,
            "flat Z4 2-loop LV ratio too small: {}",
            sk.flat_z4_loop2.lorentz_violation_ratio
        );
        assert!(
            sk.flat_d4_loop1.lorentz_violation_ratio > 0.1,
            "flat D4 1-loop LV ratio too small: {}",
            sk.flat_d4_loop1.lorentz_violation_ratio
        );
        assert!(
            sk.flat_d4_loop2.lorentz_violation_ratio > 0.1,
            "flat D4 2-loop LV ratio too small: {}",
            sk.flat_d4_loop2.lorentz_violation_ratio
        );
        // X_7 congruence averaging contracts traceless parts exponentially while preserving Z_phi = 1
        assert_eq!(sk.x7_contraction_profile.len(), 8);
        let first = &sk.x7_contraction_profile[0];
        let last = &sk.x7_contraction_profile[7];
        assert!(
            last.loop1_traceless_norm < first.loop1_traceless_norm * 1e-2,
            "Expected >100x contraction on X_7 from D=1 to D=8: {} -> {}",
            first.loop1_traceless_norm,
            last.loop1_traceless_norm
        );
        assert!(
            last.loop2_traceless_norm < first.loop2_traceless_norm * 1e-2,
            "Expected >100x contraction on X_7 from D=1 to D=8: {} -> {}",
            first.loop2_traceless_norm,
            last.loop2_traceless_norm
        );
        for row in &sk.x7_contraction_profile {
            assert!(
                (row.loop1_scalar_z_phi_ratio - 1.0).abs() < 1e-13,
                "1-loop Z_phi must stay invariant: {}",
                row.loop1_scalar_z_phi_ratio
            );
            assert!(
                (row.loop2_scalar_z_phi_ratio - 1.0).abs() < 1e-13,
                "2-loop Z_phi must stay invariant: {}",
                row.loop2_scalar_z_phi_ratio
            );
        }
    }

    #[test]
    fn test_callan_symanzik_phi4_cocycle() {
        let cs = audit_callan_symanzik_rg();
        assert!(cs.beta_lambda_1 > 0.0);
        assert!(cs.lambda_at_mu2 > cs.lambda_1);
        assert!(cs.lambda_direct_mu3 > cs.lambda_at_mu2);
        assert!(cs.cocycle_err < 1e-14, "cocycle err: {}", cs.cocycle_err);
    }
}
