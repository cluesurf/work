#![forbid(unsafe_code)]
#![deny(warnings)]

//! Non-radial `M_pair(ζ_18)` Herglotz-Cayley optical identity and multi-shell `B_1..B_3`
//! resolvent singular-value auditor on the 4D hyperbolic `{3,4,3,4}` Coxeter group.
//!
//! Uses `cyclotomic9` for exact `ℤ[ζ_9][1/6]` verification of `ζ_18 = -ζ_9^5`, minimal cubics
//! for `g = |ζ_18 - 1|^2` and `v = cot²(π/18)`, and exact `B_1..B_3` non-radial `W(Γ_24)`
//! adjacency (zero radial lumping) across the exact `1/3 + 1/3 + 1/3` spectral partition of `S¹`:
//! - Bare continuous spectrum `Σ_cont = [2π/3, π] ∪ [-π/3, 0]` (`1/3` of `S¹`),
//! - Pole-free upper half-gap `I_+ = [π/3, 2π/3) ∪ [-2π/3, -π/3)` (`1/3` of `S¹`),
//! - Bound-state-bearing lower half-gap `I_- = (0, π/3) ∪ (-π, -2π/3)` (`1/3` of `S¹`).

use std::collections::HashMap;
use std::f64::consts::PI;

use cyclotomic9::{mat12_conj_transpose, mat12_identity, mat12_mixer, mat12_mul, Z9Dyadic6, ZCyc9};
use nalgebra::{Complex, DMatrix};
use serde::Serialize;

use crate::horosphere::{reflect_minkowski_i64, D4_ROOTS_24};

/// Exact `1/3` Lebesgue measure fraction for each of `Σ_cont`, `I_+`, and `I_-` on `S¹`.
pub const SPECTRAL_THIRD_FRACTION: f64 = 1.0 / 3.0;

/// Exact 12 antipodal facet-reflection line pairs `(a_pos, a_neg)` on `D_4`.
pub fn d4_antipodal_lines() -> [(usize, usize); 12] {
    let mut lines = [(0usize, 0usize); 12];
    let mut used = [false; 24];
    let mut count = 0usize;
    for a in 0..24 {
        if used[a] {
            continue;
        }
        let ra = D4_ROOTS_24[a];
        let mut opp = None;
        for b in (a + 1)..24 {
            let rb = D4_ROOTS_24[b];
            if ra[0] == -rb[0] && ra[1] == -rb[1] && ra[2] == -rb[2] && ra[3] == -rb[3] {
                opp = Some(b);
                break;
            }
        }
        let b = opp.expect("every D_4 root has a unique antipodal partner");
        used[a] = true;
        used[b] = true;
        lines[count] = (a, b);
        count += 1;
    }
    assert_eq!(count, 12);
    lines
}

/// Exact non-radial finite ball `B_R` of `W(Γ_24)` in Minkowski `ℤ^5` coordinates.
pub struct NonRadialBall {
    pub radius: usize,
    pub centers: Vec<[i64; 5]>,
    pub depths: Vec<usize>,
    /// Exact 24-facet neighbor table: `neighbors[u][a]` is `Some(v)` iff `F_a(centers[u]) ∈ B_R`.
    pub neighbors: Vec<[Option<usize>; 24]>,
}

impl NonRadialBall {
    /// Build the exact unlumped non-radial ball `B_radius` (`B_1 = 25`, `B_2 = 481`, `B_3 = 8857`).
    pub fn build(radius: usize) -> Self {
        let origin = [1i64, 0, 0, 0, 0];
        let mut index_of: HashMap<[i64; 5], usize> = HashMap::new();
        let mut centers: Vec<[i64; 5]> = Vec::new();
        let mut depths: Vec<usize> = Vec::new();

        index_of.insert(origin, 0);
        centers.push(origin);
        depths.push(0);

        let mut head = 0usize;
        while head < centers.len() {
            let d = depths[head];
            if d < radius {
                let v = centers[head];
                for a in 0..24 {
                    let nb = reflect_minkowski_i64(a, v);
                    if let std::collections::hash_map::Entry::Vacant(e) = index_of.entry(nb) {
                        let id = centers.len();
                        e.insert(id);
                        centers.push(nb);
                        depths.push(d + 1);
                    }
                }
            }
            head += 1;
        }

        let n = centers.len();
        let mut neighbors = vec![[None; 24]; n];
        for u in 0..n {
            let v = centers[u];
            for a in 0..24 {
                let nb = reflect_minkowski_i64(a, v);
                if let Some(&w) = index_of.get(&nb) {
                    neighbors[u][a] = Some(w);
                }
            }
        }

        Self {
            radius,
            centers,
            depths,
            neighbors,
        }
    }

    /// Build exact sparse geodesic-line distance pairs `(u, v, signed_step)` inside `B_R`:
    /// for each cell `u`, walk outward along each of the 12 antipodal lines `(a_pos, a_neg)`
    /// in both directions (`+1, +2, ...` alternating `a_pos, a_neg`, and `-1, -2, ...`
    /// alternating `a_neg, a_pos`) while staying inside `B_R`.
    ///
    /// Because the 12 line subgroups `⟨s_{l+}, s_{l-}⟩ ≅ D_∞` intersect only at `u` in `W(Γ_24)`,
    /// every off-diagonal matrix element `(P_s G_0(z) P_s)_{u, v}` is strictly determined by this
    /// sparse geodesic-line adjacency with zero cross-line interference!
    pub fn sparse_line_couplings(&self) -> Vec<Vec<(usize, i32)>> {
        let lines = d4_antipodal_lines();
        let n = self.centers.len();
        let mut rows: Vec<Vec<(usize, i32)>> = vec![Vec::new(); n];
        for u in 0..n {
            // Because W(Γ_24) is bipartite, flipping (ap, an) on odd-depth cells gives every
            // geodesic line a globally consistent orientation so dist_l(v, u) == -dist_l(u, v).
            let odd = (self.depths[u] & 1) == 1;
            for &(ap_raw, an_raw) in &lines {
                let (ap, an) = if odd { (an_raw, ap_raw) } else { (ap_raw, an_raw) };
                // Positive geodesic ray: alternating ap, an, ap, ...
                let mut cur = u;
                let mut step = 1i32;
                while let Some(next) = self.neighbors[cur][if step % 2 == 1 { ap } else { an }] {
                    rows[u].push((next, step));
                    cur = next;
                    step += 1;
                    if step > (2 * self.radius as i32 + 2) {
                        break;
                    }
                }
                // Negative geodesic ray: alternating an, ap, an, ...
                let mut cur = u;
                let mut step = 1i32;
                while let Some(next) = self.neighbors[cur][if step % 2 == 1 { an } else { ap }] {
                    rows[u].push((next, -step));
                    cur = next;
                    step += 1;
                    if step > (2 * self.radius as i32 + 2) {
                        break;
                    }
                }
            }
        }
        rows
    }
}

/// Exact `W(F_4)`-symmetric 1D bare-walk resolvent coefficients `⟨s_{1D} | G_{1D}(e^{iE}; n) | s_{1D}⟩`
/// for the bare direction coin `a = (1 + ω)/2` (`|a|^2 = 1/4`), `b = (1 - ω)/2` (`|b|^2 = 3/4`)
/// with symmetric line vector `|s_{1D}⟩ = (|+⟩ + |-⟩) / √2`.
///
/// In momentum space `k ∈ [-π, π)`, `G_{1D}(e^{iE}; k) = U_{1D}(k) (e^{iE} I - U_{1D}(k))^{-1}` obeys
/// `⟨s_{1D} | G_{1D}(e^{iE}; k) | s_{1D}⟩ = -1/2 + i h_sym(k)`, where (`φ = E - π/3`, `w = 2 cos φ`):
///
/// `h_sym(k) = (sin φ - (√3 / 2) cos k) / (w - cos k) = √3 / 2 + (sin φ - (√3 / 2) w) / (w - cos k)`.
///
/// Because `h_sym(k)` is real and even in `k`, its real-space Fourier coefficients `h_sym(n)` are
/// strictly real and even (`h_sym(-n) = h_sym(n)`), making `H_sym(E) = P_s Im G_0^{ret}(e^{iE}) P_s`
/// real-symmetric on `ℓ²(W(Γ_24))`!
///
/// In the bare spectral gap `|w| > 1` (`s_w = sign(w)`, `q = √(w² - 1)`, `r = |w| - q ∈ (0, 1)`,
/// `r_signed = s_w * r`), exact contour integration gives:
/// - `C(E) = (s_w sin φ - (√3 / 2) |w|) / q`, which satisfies the exact algebraic cancellation
///   `((√3 / 2) |w|)² - sin² φ = w² - 1 = q²`, hence `C(E) = -q / (s_w sin φ + (√3 / 2) |w|) = -q / (2 |sin E|)`
///   on the pole-free upper half-gap `I_+ = [π/3, 2π/3) ∪ [-2π/3, -π/3)` (`s_w sin φ ≥ 0`),
/// - Diagonal (`n = 0`): `h_sym(0) = √3 / 2 + C(E)`,
/// - Off-diagonal (`n ≠ 0`, `m = |n| ≥ 1`): `h_sym(n) = C(E) * r_signed^m`.
///
/// At the upper gap edges `E → 2π/3⁻` and `E → -π/3⁻` (`q → 0⁺`, `r → 1⁻`, `2 |sin E| → √3`),
/// `C(E) → 0⁻`, `h_sym(0) → √3 / 2`, and `|C(E)| r / (1 - r) = r (|w| + 1) / ((1 + r)(s_w sin φ + (√3 / 2)|w|)) → 1 / √3`,
/// yielding the exact finite uniform Schur ceiling `√3 / 2 + 2 / √3 = 7 / (2 √3) ≈ 2.020726 < (1/2) cot(π/18)`.
/// Conversely, on the lower half-gap `I_- = (0, π/3) ∪ (-π, -2π/3)` (`s_w sin φ < 0`), the two numerator
/// terms add instead of cancel, driving `C(E) → -∞` and `h_sym(0) → -∞` as `E → 0⁺` and `E → -π⁺`.
#[derive(Clone, Copy, Debug)]
pub struct BareLineResolvent1D {
    pub energy: f64,
    pub phi: f64,
    pub w: f64,
    pub in_gap: bool,
    pub is_upper_edge_limit: bool,
    pub decay_r: f64,
    pub r_signed: f64,
    pub coupling_c: f64,
    pub diag_im: f64,
    /// Exact cancellation-free `|C(E)| * r / (1 - r)` (smooth limit `1 / √3` at `2π/3⁻` and `-π/3⁻`).
    pub offdiag_geom_sum: f64,
    /// Exact 1D Bloch range `[min_k h_sym(k), max_k h_sym(k)]`.
    pub bloch_min: f64,
    pub bloch_max: f64,
}

impl BareLineResolvent1D {
    /// Evaluate the exact `W(F_4)`-symmetric 1D line resolvent at quasi-energy `energy ∈ [-π, π]`.
    pub fn evaluate(energy: f64) -> Self {
        let sqrt3_half = 3.0f64.sqrt() * 0.5;
        let phi = energy - PI / 3.0;
        let w = 2.0 * phi.cos();
        let w2_minus_1 = w * w - 1.0;
        if w2_minus_1 <= 0.0 {
            return Self {
                energy,
                phi,
                w,
                in_gap: false,
                is_upper_edge_limit: false,
                decay_r: 1.0,
                r_signed: w.signum(),
                coupling_c: f64::NEG_INFINITY,
                diag_im: f64::NEG_INFINITY,
                offdiag_geom_sum: f64::INFINITY,
                bloch_min: f64::NEG_INFINITY,
                bloch_max: f64::INFINITY,
            };
        }
        let s_w = w.signum();
        let w_abs = w.abs();
        let q = w2_minus_1.sqrt();
        let r_abs = w_abs - q;
        let r_signed = s_w * r_abs;
        let sw_sin = s_w * phi.sin();

        let (coupling_c, offdiag_geom_sum) = if sw_sin >= 0.0 {
            // Upper half-gap I_+: exact cancellation-free form valid arbitrarily close to q = 0^+.
            let denom = sw_sin + sqrt3_half * w_abs;
            let c = -q / denom;
            let geom_sum = (r_abs * (w_abs + 1.0)) / ((1.0 + r_abs) * denom);
            (c, geom_sum)
        } else {
            // Lower half-gap I_-: both terms in numerator are negative (zero cancellation).
            let num = sw_sin - sqrt3_half * w_abs;
            let c = num / q;
            let geom_sum = ((-num) * r_abs * (w_abs + 1.0)) / (w2_minus_1 * (1.0 + r_abs));
            (c, geom_sum)
        };
        let diag_im = sqrt3_half + coupling_c;

        // Exact 1D Bloch endpoints: h_sym(k=0) = -(1/2) cot(E/2), h_sym(k=π) = +(1/2) tan(E/2).
        let half_e = 0.5 * energy;
        let h_k0 = -0.5 * half_e.cos() / half_e.sin();
        let h_kpi = 0.5 * half_e.sin() / half_e.cos();
        let bloch_min = h_k0.min(h_kpi);
        let bloch_max = h_k0.max(h_kpi);

        Self {
            energy,
            phi,
            w,
            in_gap: true,
            is_upper_edge_limit: false,
            decay_r: r_abs,
            r_signed,
            coupling_c,
            diag_im,
            offdiag_geom_sum,
            bloch_min,
            bloch_max,
        }
    }

    /// Exact analytic right-edge limit of `I_+` at `E → 2π/3⁻` (`branch_sign = +1.0`) or
    /// `E → -π/3⁻` (`branch_sign = -1.0`), where `q → 0⁺`, `r → 1⁻`, `C(E) → 0⁻`,
    /// `h_sym(0) → √3 / 2`, and `|C(E)| r / (1 - r) → 1 / √3`.
    pub fn evaluate_upper_edge(branch_sign: f64) -> Self {
        let s_w = if branch_sign >= 0.0 { 1.0 } else { -1.0 };
        let energy = if s_w > 0.0 {
            2.0 * PI / 3.0
        } else {
            -PI / 3.0
        };
        let phi = energy - PI / 3.0;
        let sqrt3 = 3.0f64.sqrt();
        Self {
            energy,
            phi,
            w: s_w,
            in_gap: true,
            is_upper_edge_limit: true,
            decay_r: 1.0,
            r_signed: s_w,
            coupling_c: 0.0,
            diag_im: sqrt3 * 0.5,
            offdiag_geom_sum: 1.0 / sqrt3,
            bloch_min: -1.0 / (2.0 * sqrt3),
            bloch_max: sqrt3 * 0.5,
        }
    }

    /// Exact real-symmetric matrix entry `h_sym(n) = ⟨s_{1D}, 0 | Im G_{1D}^{ret}(e^{iE}) | s_{1D}, n⟩`.
    ///
    /// Strictly real and even (`h_sym(-n) = h_sym(n)`), so `H_sym(E)` is real-symmetric on `ℓ²(W(Γ_24))`.
    #[inline]
    pub fn symmetric_h_entry(&self, n: i32) -> f64 {
        if n == 0 {
            return self.diag_im;
        }
        let m = n.unsigned_abs() as i32;
        self.coupling_c * self.r_signed.powi(m)
    }

    /// Rigorous infinite-graph non-radial operator-norm upper bounds on
    /// `‖P_s (G_0^{ret}(e^{iE}) - g_0 I) P_s‖_{ℓ² → ℓ²}`:
    ///
    /// - Pure Schur `ℓ¹` bound (uses `‖A^{(m)}‖ ≤ 24` for all `m ≥ 1`):
    ///   `2 * |C(E)| * r / (1 - r) = 2 * offdiag_geom_sum`
    /// - Spectral-radius-sharpened `{3,4,3,4}` bound (uses `‖A‖ = ρ(A) ≤ rho_a_upper` for `m = 1`
    ///   and the exact Schur tail `24 / 12 = 2` for `m ≥ 2`):
    ///   `(rho_a_upper / 12) * |C(E)| * r + 2 * |C(E)| * r² / (1 - r)`.
    pub fn infinite_graph_offdiag_norm_bound(&self, rho_a_upper: f64) -> (f64, f64) {
        if !self.in_gap {
            return (f64::INFINITY, f64::INFINITY);
        }
        let pure_schur = 2.0 * self.offdiag_geom_sum;
        let sharpened = (rho_a_upper / 12.0) * self.coupling_c.abs() * self.decay_r
            + 2.0 * self.offdiag_geom_sum * self.decay_r;
        (pure_schur, sharpened)
    }

    /// Exact 12-line Parseval / Plancherel operator-norm upper bound `max_{k} |h_sym(k)|`.
    pub fn parseval_norm_bound(&self) -> f64 {
        if !self.in_gap {
            return f64::INFINITY;
        }
        self.bloch_min.abs().max(self.bloch_max.abs())
    }
}

/// Exact real-symmetric Lanczos solver with full modified Gram-Schmidt reorthogonalization
/// returning `(lambda_min, lambda_max)` of the sparse non-radial `|B_R| × |B_R|` real-symmetric
/// operator `H_sym(E) = P_s Im G_0^{ret}(e^{iE}) P_s`.
fn sparse_symmetric_extreme_eigenvalues(
    n: usize,
    couplings: &[Vec<(usize, i32)>],
    res1d: &BareLineResolvent1D,
    lanczos_steps: usize,
) -> (f64, f64) {
    if res1d.coupling_c == 0.0 {
        return (res1d.diag_im, res1d.diag_im);
    }
    let m = lanczos_steps.min(n);
    let inv12 = 1.0 / 12.0;

    // Deterministic non-radial starting vector with nonzero radial and non-radial projections.
    let mut q0: Vec<f64> = (0..n)
        .map(|i| {
            let radial = 1.0;
            let osc = (((i * 37 + 13) % 97) as f64 - 48.0) / 48.0;
            radial + 0.75 * osc
        })
        .collect();
    let norm0: f64 = q0.iter().map(|x| x * x).sum::<f64>().sqrt();
    for x in &mut q0 {
        *x /= norm0;
    }

    let mut basis: Vec<Vec<f64>> = Vec::with_capacity(m);
    basis.push(q0);
    let mut alphas = Vec::with_capacity(m);
    let mut betas = Vec::with_capacity(m);

    // Precompute h_sym(k) / 12 for k = 1..=9 (even in ±k).
    let mut h_step = [0.0f64; 10];
    for (k, slot) in h_step.iter_mut().enumerate().skip(1) {
        *slot = res1d.symmetric_h_entry(k as i32) * inv12;
    }
    let h_diag = res1d.diag_im;

    for step in 0..m {
        let q_cur = &basis[step];
        let mut w = vec![0.0f64; n];
        for u in 0..n {
            let mut acc = h_diag * q_cur[u];
            for &(v, d_step) in &couplings[u] {
                let d_abs = d_step.unsigned_abs() as usize;
                acc += h_step[d_abs] * q_cur[v];
            }
            w[u] = acc;
        }
        let alpha: f64 = q_cur.iter().zip(w.iter()).map(|(qi, wi)| qi * wi).sum();
        alphas.push(alpha);

        if step > 0 {
            let beta_prev = betas[step - 1];
            let q_prev = &basis[step - 1];
            for u in 0..n {
                w[u] -= alpha * q_cur[u] + beta_prev * q_prev[u];
            }
        } else {
            for u in 0..n {
                w[u] -= alpha * q_cur[u];
            }
        }

        // Full modified Gram-Schmidt reorthogonalization against previous basis vectors
        // eliminates loss of orthogonality and ghost Ritz values on clustered spectra.
        for q_j in &basis {
            let dot: f64 = q_j.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
            for u in 0..n {
                w[u] -= dot * q_j[u];
            }
        }

        let beta: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if beta < 1e-13 || step + 1 == m {
            break;
        }
        betas.push(beta);
        let inv_beta = 1.0 / beta;
        for x in &mut w {
            *x *= inv_beta;
        }
        basis.push(w);
    }

    let k = alphas.len();
    let mut tri = DMatrix::<f64>::zeros(k, k);
    for i in 0..k {
        tri[(i, i)] = alphas[i];
        if i + 1 < k {
            tri[(i, i + 1)] = betas[i];
            tri[(i + 1, i)] = betas[i];
        }
    }
    let eig = tri.symmetric_eigen();
    let mut l_min = f64::INFINITY;
    let mut l_max = f64::NEG_INFINITY;
    for &lam in eig.eigenvalues.iter() {
        l_min = l_min.min(lam);
        l_max = l_max.max(lam);
    }
    (l_min, l_max)
}

/// Exact dense real-symmetric eigendecomposition on small balls (`B_1 = 25`, `B_2 = 481`) verifying Lanczos accuracy.
fn dense_symmetric_extreme_eigenvalues(
    n: usize,
    couplings: &[Vec<(usize, i32)>],
    res1d: &BareLineResolvent1D,
) -> (f64, f64) {
    let inv12 = 1.0 / 12.0;
    let mut mat = DMatrix::<f64>::zeros(n, n);
    for u in 0..n {
        mat[(u, u)] = res1d.diag_im;
        for &(v, d_step) in &couplings[u] {
            mat[(u, v)] += res1d.symmetric_h_entry(d_step) * inv12;
        }
    }
    let eig = mat.symmetric_eigen();
    let mut l_min = f64::INFINITY;
    let mut l_max = f64::NEG_INFINITY;
    for &lam in eig.eigenvalues.iter() {
        l_min = l_min.min(lam);
        l_max = l_max.max(lam);
    }
    (l_min, l_max)
}

/// Exact algebraic verification of `ζ_18`, `g = |ζ_18 - 1|^2`, `v = cot²(π/18)`, and `M_pair`.
#[derive(Clone, Debug, Serialize)]
pub struct CyclotomicAlgebraCheck {
    pub mixer_order_18_exact: bool,
    pub mixer_unitary_exact: bool,
    pub g_cubic_zero_in_zcyc9: bool,
    pub g_value: f64,
    pub cot_pi_over_18: f64,
    pub half_cot_pi_over_18: f64,
    pub v_cubic_residual: f64,
    pub cot_exceeds_17_over_3: bool,
    pub zeta18_minus_1_abs: f64,
}

/// Per-ball non-radial diagnostic summary across the entire closed upper half-gap `I_+`.
#[derive(Clone, Debug, Serialize)]
pub struct BallNonRadialSummary {
    pub ball_label: String,
    pub radius: usize,
    pub vertex_count: usize,
    pub max_nonradial_im_g0_norm: f64,
    pub min_nonradial_im_g0_eigenvalue: f64,
    pub max_nonradial_im_g0_eigenvalue: f64,
    pub min_sigma_min_i_minus_k_bs: f64,
    pub max_sigma_min_i_minus_k_bs: f64,
    pub all_points_bounded_away_from_zero: bool,
}

/// Sample point on the pole-free upper half-gap `I_+ = [π/3, 2π/3) ∪ [-2π/3, -π/3)`.
#[derive(Clone, Debug, Serialize)]
pub struct UpperGapSamplePoint {
    pub energy: f64,
    pub branch: String,
    pub is_upper_edge_limit: bool,
    pub diag_im_g0: f64,
    pub coupling_c: f64,
    pub inf_parseval_norm_bound: f64,
    pub inf_schur_norm_bound: f64,
    pub inf_rho_a_sharpened_norm_bound: f64,
    pub inf_herglotz_cleared: bool,
    pub inf_centered_disk_cleared: bool,
    pub b3_lambda_min: f64,
    pub b3_lambda_max: f64,
    pub b3_nonradial_im_g0_norm: f64,
    pub b3_sigma_min_i_minus_k_bs: f64,
}

/// Sample point on the lower half-gap `I_- = (0, π/3) ∪ (-π, -2π/3)`.
#[derive(Clone, Debug, Serialize)]
pub struct LowerGapSamplePoint {
    pub energy: f64,
    pub diag_im_g0: f64,
    pub inf_schur_norm_bound: f64,
    pub inf_rho_a_sharpened_norm_bound: f64,
    pub b3_lambda_min: f64,
    pub b3_sigma_min_i_minus_k_bs: f64,
    pub inf_sharpened_cleared: bool,
    pub b3_crossed_bound_state_threshold: bool,
}

/// Exact diagnostic audit of the bound-state-bearing lower half-gap `I_- = (0, π/3) ∪ (-π, -2π/3)`.
#[derive(Clone, Debug, Serialize)]
pub struct LowerHalfGapAudit {
    pub amenable_1d_threshold_energy: f64,
    pub pure_schur_at_pi_over_9: f64,
    pub rho_a_sharpened_at_pi_over_9: f64,
    pub rho_a_sharpened_certified_floor_energy: f64,
    pub diagonal_crossing_energy: f64,
    pub b1_pole_crossing_energy: f64,
    pub b2_pole_crossing_energy: f64,
    pub b3_pole_crossing_energy: f64,
    pub lower_gap_samples: Vec<LowerGapSamplePoint>,
}

/// Complete JSON report for the non-radial `M_pair(ζ_18)` Herglotz-Cayley and `B_1..B_3` audit.
#[derive(Clone, Debug, Serialize)]
pub struct NonRadialAuditReport {
    pub cyclotomic_algebra: CyclotomicAlgebraCheck,
    pub continuous_spectrum_fraction_of_circle: f64,
    pub upper_half_gap_fraction_of_circle: f64,
    pub lower_half_gap_fraction_of_circle: f64,
    pub upper_half_gap_dense_sample_count: usize,
    pub rho_a_upper_used: f64,
    pub exact_upper_edge_schur_limit: f64,
    pub exact_upper_edge_parseval_limit: f64,
    pub inf_pure_schur_herglotz_cleared_fraction: f64,
    pub inf_rho_a_sharpened_herglotz_cleared_fraction: f64,
    pub inf_centered_disk_cleared_fraction: f64,
    pub max_inf_pure_schur_im_g0_norm_on_upper_gap: f64,
    pub max_inf_sharpened_im_g0_norm_on_upper_gap: f64,
    pub max_inf_parseval_im_g0_norm_on_upper_gap: f64,
    pub half_cot_threshold: f64,
    pub balls: Vec<BallNonRadialSummary>,
    pub lanczos_vs_dense_max_error_b1: f64,
    pub lower_half_gap: LowerHalfGapAudit,
    pub representative_upper_gap_samples: Vec<UpperGapSamplePoint>,
}

/// Verify `g^3 - 6 g^2 + 9 g - 1 = 0` directly inside the exact ring `ℤ[ζ_9]` using `cyclotomic9`.
pub fn verify_cyclotomic_algebra() -> CyclotomicAlgebraCheck {
    let z = Z9Dyadic6::mixer_phase();
    let order_18 = z.pow(18) == Z9Dyadic6::ONE && z.pow(9) == Z9Dyadic6::NEG_ONE;

    let m = mat12_mixer();
    let m_dag = mat12_conj_transpose(&m);
    let unitary = mat12_mul(&m, &m_dag) == mat12_identity();

    // g = (ζ_18 - 1) * conj(ζ_18 - 1) ∈ ℤ[ζ_9]
    let z_int = -ZCyc9::pow_zeta(5);
    let diff = z_int - ZCyc9::ONE;
    let g_int = diff.norm_sq_in_ring();
    let g2 = g_int * g_int;
    let g3 = g2 * g_int;
    let cubic = g3 - g2.scale(6) + g_int.scale(9) - ZCyc9::ONE;
    let g_cubic_zero = cubic == ZCyc9::ZERO;

    let theta = PI / 18.0;
    let sin_t = theta.sin();
    let cos_t = theta.cos();
    let cot_t = cos_t / sin_t;
    let v = cot_t * cot_t;
    let v_res = (v * v * v - 33.0 * v * v + 27.0 * v - 3.0).abs();
    let g_val = 4.0 * sin_t * sin_t;

    CyclotomicAlgebraCheck {
        mixer_order_18_exact: order_18,
        mixer_unitary_exact: unitary,
        g_cubic_zero_in_zcyc9: g_cubic_zero,
        g_value: g_val,
        cot_pi_over_18: cot_t,
        half_cot_pi_over_18: 0.5 * cot_t,
        v_cubic_residual: v_res,
        cot_exceeds_17_over_3: cot_t > 17.0 / 3.0,
        zeta18_minus_1_abs: 2.0 * sin_t,
    }
}

/// Deterministic bisection locating the root of a monotone continuous function `f(E) = 0`
/// on `[lo, hi]` with `f(lo) < 0 < f(hi)`.
fn bisect_crossing<F: Fn(f64) -> f64>(f: F, mut lo: f64, mut hi: f64, iters: usize) -> f64 {
    let f_lo = f(lo);
    let f_hi = f(hi);
    assert!(
        f_lo <= 0.0 && f_hi >= 0.0,
        "bisection bracket invalid: f({lo})={f_lo}, f({hi})={f_hi}"
    );
    for _ in 0..iters {
        let mid = 0.5 * (lo + hi);
        if f(mid) <= 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Run the full non-radial `M_pair(ζ_18)` audit across the exact `1/3 + 1/3 + 1/3` spectral
/// partition of `S¹`: inclusive 200-point audit over the entire pole-free upper half-gap
/// `I_+ = [π/3, 2π/3) ∪ [-2π/3, -π/3)` (including exact analytic endpoints `π/3, 2π/3⁻, -2π/3, -π/3⁻`)
/// plus bound-state pole localization and hyperbolic `ρ(A)`-sharpened extension inside `I_-`.
pub fn run_nonradial_audit(rho_a_upper: f64, is_smoke: bool) -> NonRadialAuditReport {
    let alg = verify_cyclotomic_algebra();
    let half_cot = alg.half_cot_pi_over_18;
    let z_minus_1 = alg.zeta18_minus_1_abs;

    let upper_len = PI / 3.0;
    let lower_len = PI / 3.0;

    // 200 dense inclusive points (100 on [π/3, 2π/3⁻] and 100 on [-2π/3, -π/3⁻])
    // using t = i / (n_per_branch - 1) so BOTH exact endpoints are sampled inclusively.
    let n_per_branch = if is_smoke { 41 } else { 100 };
    let mut grid: Vec<(BareLineResolvent1D, &'static str)> = Vec::with_capacity(2 * n_per_branch);
    for i in 0..n_per_branch {
        let res = if i + 1 == n_per_branch {
            BareLineResolvent1D::evaluate_upper_edge(1.0)
        } else {
            let t = (i as f64) / ((n_per_branch - 1) as f64);
            BareLineResolvent1D::evaluate(PI / 3.0 + t * upper_len)
        };
        grid.push((res, "upper_half_gap_pos"));
    }
    for i in 0..n_per_branch {
        let res = if i + 1 == n_per_branch {
            BareLineResolvent1D::evaluate_upper_edge(-1.0)
        } else {
            let t = (i as f64) / ((n_per_branch - 1) as f64);
            BareLineResolvent1D::evaluate(-2.0 * PI / 3.0 + t * lower_len)
        };
        grid.push((res, "upper_half_gap_neg"));
    }

    // Build exact non-radial balls B_1 (25), B_2 (481), B_3 (8857).
    let b1 = NonRadialBall::build(1);
    let b1_coup = b1.sparse_line_couplings();
    let b2 = NonRadialBall::build(2);
    let b2_coup = b2.sparse_line_couplings();
    let b3 = NonRadialBall::build(3);
    let b3_coup = b3.sparse_line_couplings();

    let mut b1_max_norm = 0.0f64;
    let mut b1_min_eig = f64::INFINITY;
    let mut b1_max_eig = f64::NEG_INFINITY;
    let mut b1_min_sig = f64::INFINITY;
    let mut b1_max_sig = 0.0f64;

    let mut b2_max_norm = 0.0f64;
    let mut b2_min_eig = f64::INFINITY;
    let mut b2_max_eig = f64::NEG_INFINITY;
    let mut b2_min_sig = f64::INFINITY;
    let mut b2_max_sig = 0.0f64;

    let mut b3_max_norm = 0.0f64;
    let mut b3_min_eig = f64::INFINITY;
    let mut b3_max_eig = f64::NEG_INFINITY;
    let mut b3_min_sig = f64::INFINITY;
    let mut b3_max_sig = 0.0f64;

    let mut lanczos_err_b1 = 0.0f64;
    let mut pure_schur_cleared = 0usize;
    let mut sharp_herglotz_cleared = 0usize;
    let mut centered_disk_cleared = 0usize;
    let mut max_inf_pure_schur = 0.0f64;
    let mut max_inf_sharp = 0.0f64;
    let mut max_inf_parseval = 0.0f64;

    let mut samples: Vec<UpperGapSamplePoint> = Vec::new();
    let c_target = Complex::new(-0.5, -half_cot);

    // Explicitly verify monotonicity near the right edge limit (2π/3 - 1e-6 and -π/3 - 1e-6).
    for &near_edge in &[2.0 * PI / 3.0 - 1e-6, -PI / 3.0 - 1e-6] {
        let r_near = BareLineResolvent1D::evaluate(near_edge);
        let (ps_off, sh_off) = r_near.infinite_graph_offdiag_norm_bound(rho_a_upper);
        let ps_tot = r_near.diag_im.abs() + ps_off;
        let sh_tot = r_near.diag_im.abs() + sh_off;
        let edge_lim = 7.0 / (2.0 * 3.0f64.sqrt());
        assert!(
            ps_tot <= edge_lim + 1e-9 && sh_tot <= edge_lim + 1e-9,
            "near-edge upper gap bound exceeded 7/(2√3): ps={ps_tot}, sh={sh_tot}"
        );
    }

    let sample_stride = ((n_per_branch - 1) / 4).max(1);

    for (idx, &(res1d, branch)) in grid.iter().enumerate() {
        assert!(res1d.in_gap, "upper-gap energy {} must lie in bare-walk gap", res1d.energy);

        let (pure_schur_off, sharp_off) = res1d.infinite_graph_offdiag_norm_bound(rho_a_upper);
        let inf_pure_im_bound = res1d.diag_im.abs() + pure_schur_off;
        let inf_sharp_im_bound = res1d.diag_im.abs() + sharp_off;
        let inf_parseval_bound = res1d.parseval_norm_bound();

        max_inf_pure_schur = max_inf_pure_schur.max(inf_pure_im_bound);
        max_inf_sharp = max_inf_sharp.max(inf_sharp_im_bound);
        max_inf_parseval = max_inf_parseval.max(inf_parseval_bound);

        let cleared_pure = inf_pure_im_bound < half_cot;
        let cleared_sharp = inf_sharp_im_bound < half_cot;
        let g0 = Complex::new(-0.5, res1d.diag_im);
        let dist_to_pole = (c_target - g0).norm();
        let cleared_disk = sharp_off < dist_to_pole;

        if cleared_pure {
            pure_schur_cleared += 1;
        }
        if cleared_sharp {
            sharp_herglotz_cleared += 1;
        }
        if cleared_disk {
            centered_disk_cleared += 1;
        }

        // B_1: exact dense + reorthogonalized real-symmetric Lanczos cross-check.
        let (lmin1, lmax1) = dense_symmetric_extreme_eigenvalues(b1.centers.len(), &b1_coup, &res1d);
        let (lmin1_l, lmax1_l) =
            sparse_symmetric_extreme_eigenvalues(b1.centers.len(), &b1_coup, &res1d, 25);
        lanczos_err_b1 = lanczos_err_b1
            .max((lmin1 - lmin1_l).abs())
            .max((lmax1 - lmax1_l).abs());
        let norm1 = lmin1.abs().max(lmax1.abs());
        let sig1 = if half_cot + lmin1 > 0.0 {
            z_minus_1 * (half_cot + lmin1)
        } else {
            0.0
        };
        b1_max_norm = b1_max_norm.max(norm1);
        b1_min_eig = b1_min_eig.min(lmin1);
        b1_max_eig = b1_max_eig.max(lmax1);
        b1_min_sig = b1_min_sig.min(sig1);
        b1_max_sig = b1_max_sig.max(sig1);

        // B_2: reorthogonalized sparse real-symmetric Lanczos (dense cross-checked in smoke/unit tests).
        let (lmin2, lmax2) =
            sparse_symmetric_extreme_eigenvalues(b2.centers.len(), &b2_coup, &res1d, 32);
        if is_smoke && (idx == 0 || idx == n_per_branch / 2) {
            let (d_min2, d_max2) =
                dense_symmetric_extreme_eigenvalues(b2.centers.len(), &b2_coup, &res1d);
            assert!(
                (d_min2 - lmin2).abs() < 1e-11 && (d_max2 - lmax2).abs() < 1e-11,
                "B_2 Lanczos must match exact dense eigensolver: ({lmin2},{lmax2}) vs ({d_min2},{d_max2})"
            );
        }
        let norm2 = lmin2.abs().max(lmax2.abs());
        let sig2 = if half_cot + lmin2 > 0.0 {
            z_minus_1 * (half_cot + lmin2)
        } else {
            0.0
        };
        b2_max_norm = b2_max_norm.max(norm2);
        b2_min_eig = b2_min_eig.min(lmin2);
        b2_max_eig = b2_max_eig.max(lmax2);
        b2_min_sig = b2_min_sig.min(sig2);
        b2_max_sig = b2_max_sig.max(sig2);

        // B_3 (8,857 cells, 100% non-radial, zero lumping): reorthogonalized real-symmetric Lanczos.
        let (lmin3, lmax3) =
            sparse_symmetric_extreme_eigenvalues(b3.centers.len(), &b3_coup, &res1d, 28);
        let norm3 = lmin3.abs().max(lmax3.abs());
        let sig3 = if half_cot + lmin3 > 0.0 {
            z_minus_1 * (half_cot + lmin3)
        } else {
            0.0
        };
        b3_max_norm = b3_max_norm.max(norm3);
        b3_min_eig = b3_min_eig.min(lmin3);
        b3_max_eig = b3_max_eig.max(lmax3);
        b3_min_sig = b3_min_sig.min(sig3);
        b3_max_sig = b3_max_sig.max(sig3);

        // Record representative points cleanly in JSON (endpoints and quartiles of each branch).
        let local_i = idx % n_per_branch;
        if local_i == 0
            || local_i == n_per_branch - 1
            || (local_i % sample_stride == 0 && local_i + sample_stride / 2 < n_per_branch)
        {
            samples.push(UpperGapSamplePoint {
                energy: res1d.energy,
                branch: branch.to_string(),
                is_upper_edge_limit: res1d.is_upper_edge_limit,
                diag_im_g0: res1d.diag_im,
                coupling_c: res1d.coupling_c,
                inf_parseval_norm_bound: inf_parseval_bound,
                inf_schur_norm_bound: inf_pure_im_bound,
                inf_rho_a_sharpened_norm_bound: inf_sharp_im_bound,
                inf_herglotz_cleared: cleared_sharp,
                inf_centered_disk_cleared: cleared_disk,
                b3_lambda_min: lmin3,
                b3_lambda_max: lmax3,
                b3_nonradial_im_g0_norm: norm3,
                b3_sigma_min_i_minus_k_bs: sig3,
            });
        }
    }

    // Audit the bound-state-bearing lower half-gap I_- = (0, π/3) (mirrored on (-π, -2π/3)).
    let e_pi_over_9 = PI / 9.0;
    let r_pi9 = BareLineResolvent1D::evaluate(e_pi_over_9);
    let (ps_off_pi9, sh_off_pi9) = r_pi9.infinite_graph_offdiag_norm_bound(rho_a_upper);
    let pure_schur_pi9 = r_pi9.diag_im.abs() + ps_off_pi9;
    let sharp_pi9 = r_pi9.diag_im.abs() + sh_off_pi9;

    // Bisect where the infinite-graph ρ(A)-sharpened bound crosses (1/2) cot(π/18) inside (0, π/9).
    let sharp_floor_e = bisect_crossing(
        |e| {
            let r = BareLineResolvent1D::evaluate(e);
            let (_, sh) = r.infinite_graph_offdiag_norm_bound(rho_a_upper);
            half_cot - (r.diag_im.abs() + sh)
        },
        0.02,
        e_pi_over_9,
        52,
    );

    // Bisect where the single-site diagonal h_sym(0) crosses -(1/2) cot(π/18) inside (0, π/3).
    // For all E ∈ (0, E_diag), ⟨δ_{c_0}, H_sym(E) δ_{c_0}⟩ < -(1/2) cot(π/18), proving an infinite-graph crossing.
    let diag_cross_e = bisect_crossing(
        |e| BareLineResolvent1D::evaluate(e).diag_im + half_cot,
        0.005,
        PI / 3.0,
        52,
    );

    // Exact finite-ball bound-state pole crossings on B_1, B_2, B_3 in (0, π/3).
    let b1_pole_e = bisect_crossing(
        |e| {
            let r = BareLineResolvent1D::evaluate(e);
            let (lmin, _) = dense_symmetric_extreme_eigenvalues(b1.centers.len(), &b1_coup, &r);
            lmin + half_cot
        },
        0.02,
        PI / 3.0,
        44,
    );
    let b2_pole_e = bisect_crossing(
        |e| {
            let r = BareLineResolvent1D::evaluate(e);
            let (lmin, _) =
                sparse_symmetric_extreme_eigenvalues(b2.centers.len(), &b2_coup, &r, 32);
            lmin + half_cot
        },
        0.02,
        PI / 3.0,
        40,
    );
    let b3_pole_e = bisect_crossing(
        |e| {
            let r = BareLineResolvent1D::evaluate(e);
            let (lmin, _) =
                sparse_symmetric_extreme_eigenvalues(b3.centers.len(), &b3_coup, &r, 28);
            lmin + half_cot
        },
        0.02,
        PI / 3.0,
        36,
    );

    let mut lower_gap_samples = Vec::new();
    for &e in &[0.05, 0.10, 0.15, 0.20, 0.25, e_pi_over_9, 0.50, 0.75, PI / 3.0] {
        let r = BareLineResolvent1D::evaluate(e);
        let (ps_off, sh_off) = r.infinite_graph_offdiag_norm_bound(rho_a_upper);
        let ps_tot = r.diag_im.abs() + ps_off;
        let sh_tot = r.diag_im.abs() + sh_off;
        let (lmin3, _) = sparse_symmetric_extreme_eigenvalues(b3.centers.len(), &b3_coup, &r, 28);
        let sig3 = z_minus_1 * (half_cot + lmin3).abs();
        lower_gap_samples.push(LowerGapSamplePoint {
            energy: e,
            diag_im_g0: r.diag_im,
            inf_schur_norm_bound: ps_tot,
            inf_rho_a_sharpened_norm_bound: sh_tot,
            b3_lambda_min: lmin3,
            b3_sigma_min_i_minus_k_bs: sig3,
            inf_sharpened_cleared: sh_tot < half_cot,
            b3_crossed_bound_state_threshold: lmin3 <= -half_cot,
        });
    }

    let lower_half_gap = LowerHalfGapAudit {
        amenable_1d_threshold_energy: e_pi_over_9,
        pure_schur_at_pi_over_9: pure_schur_pi9,
        rho_a_sharpened_at_pi_over_9: sharp_pi9,
        rho_a_sharpened_certified_floor_energy: sharp_floor_e,
        diagonal_crossing_energy: diag_cross_e,
        b1_pole_crossing_energy: b1_pole_e,
        b2_pole_crossing_energy: b2_pole_e,
        b3_pole_crossing_energy: b3_pole_e,
        lower_gap_samples,
    };

    let total_pts = grid.len() as f64;
    let balls = vec![
        BallNonRadialSummary {
            ball_label: "B_1".to_string(),
            radius: 1,
            vertex_count: b1.centers.len(),
            max_nonradial_im_g0_norm: b1_max_norm,
            min_nonradial_im_g0_eigenvalue: b1_min_eig,
            max_nonradial_im_g0_eigenvalue: b1_max_eig,
            min_sigma_min_i_minus_k_bs: b1_min_sig,
            max_sigma_min_i_minus_k_bs: b1_max_sig,
            all_points_bounded_away_from_zero: b1_min_sig > 0.0,
        },
        BallNonRadialSummary {
            ball_label: "B_2".to_string(),
            radius: 2,
            vertex_count: b2.centers.len(),
            max_nonradial_im_g0_norm: b2_max_norm,
            min_nonradial_im_g0_eigenvalue: b2_min_eig,
            max_nonradial_im_g0_eigenvalue: b2_max_eig,
            min_sigma_min_i_minus_k_bs: b2_min_sig,
            max_sigma_min_i_minus_k_bs: b2_max_sig,
            all_points_bounded_away_from_zero: b2_min_sig > 0.0,
        },
        BallNonRadialSummary {
            ball_label: "B_3".to_string(),
            radius: 3,
            vertex_count: b3.centers.len(),
            max_nonradial_im_g0_norm: b3_max_norm,
            min_nonradial_im_g0_eigenvalue: b3_min_eig,
            max_nonradial_im_g0_eigenvalue: b3_max_eig,
            min_sigma_min_i_minus_k_bs: b3_min_sig,
            max_sigma_min_i_minus_k_bs: b3_max_sig,
            all_points_bounded_away_from_zero: b3_min_sig > 0.0,
        },
    ];

    NonRadialAuditReport {
        cyclotomic_algebra: alg,
        continuous_spectrum_fraction_of_circle: SPECTRAL_THIRD_FRACTION,
        upper_half_gap_fraction_of_circle: SPECTRAL_THIRD_FRACTION,
        lower_half_gap_fraction_of_circle: SPECTRAL_THIRD_FRACTION,
        upper_half_gap_dense_sample_count: grid.len(),
        rho_a_upper_used: rho_a_upper,
        exact_upper_edge_schur_limit: 7.0 / (2.0 * 3.0f64.sqrt()),
        exact_upper_edge_parseval_limit: 3.0f64.sqrt() * 0.5,
        inf_pure_schur_herglotz_cleared_fraction: (pure_schur_cleared as f64) / total_pts,
        inf_rho_a_sharpened_herglotz_cleared_fraction: (sharp_herglotz_cleared as f64) / total_pts,
        inf_centered_disk_cleared_fraction: (centered_disk_cleared as f64) / total_pts,
        max_inf_pure_schur_im_g0_norm_on_upper_gap: max_inf_pure_schur,
        max_inf_sharpened_im_g0_norm_on_upper_gap: max_inf_sharp,
        max_inf_parseval_im_g0_norm_on_upper_gap: max_inf_parseval,
        half_cot_threshold: half_cot,
        balls,
        lanczos_vs_dense_max_error_b1: lanczos_err_b1,
        lower_half_gap,
        representative_upper_gap_samples: samples,
    }
}
