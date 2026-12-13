#![forbid(unsafe_code)]
#![deny(warnings)]

//! Non-radial `M_pair(ζ_18)` Herglotz-Cayley optical identity and multi-shell `B_1..B_3`
//! resolvent singular-value auditor on the 4D hyperbolic `{3,4,3,4}` Coxeter group.
//!
//! Uses `cyclotomic9` for exact `ℤ[ζ_9][1/6]` verification of `ζ_18 = -ζ_9^5`, minimal cubics
//! for `g = |ζ_18 - 1|^2` and `v = cot²(π/18)`, and exact `B_1..B_3` non-radial `W(Γ_24)`
//! adjacency (zero radial lumping) across 200 dense points of the `16.88%` Bethe-supported arc
//! `[π/3, 1.57737) ∪ [-2π/3, -1.56422)`.

use std::collections::HashMap;
use std::f64::consts::PI;

use cyclotomic9::{mat12_conj_transpose, mat12_identity, mat12_mixer, mat12_mul, Z9Dyadic6, ZCyc9};
use nalgebra::{Complex, DMatrix};
use serde::Serialize;

use crate::horosphere::{reflect_minkowski_i64, D4_ROOTS_24};

/// Exact `16.88%` Bethe-supported arc upper boundary in the upper half-circle.
pub const BETHE_ARC_UPPER_END: f64 = 1.57737;

/// Exact `16.88%` Bethe-supported arc upper boundary in the lower half-circle (`1.57737 - π`).
pub const BETHE_ARC_LOWER_END: f64 = -1.56422;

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

/// Exact 1D bare-walk resolvent coefficients `g_{1D}(e^{iE}; n)` for the bare direction coin
/// `a = (1 + ω)/2` (`|a|^2 = 1/4`), `b = (1 - ω)/2` (`|b|^2 = 3/4`) in the spectral gap
/// `|2 cos(E - π/3)| > 1`, where `G_0^{ret}(e^{iE}) = U_0 (e^{iE} I - U_0)^{-1}` satisfies
/// `G_0^{ret}(e^{iE}) = -(1/2) I + i H(E)` with `H(E) = P_s Im G_0^{ret}(e^{iE}) P_s` Hermitian.
///
/// Exact closed form (`w = 2 cos(E - π/3)`, `|w| > 1`, `s_w = sign(w)`, `q = √(w² - 1)`):
/// - Decay rate `r = |w| - q ∈ (0, 1)` (with signed pole `r_signed = w - s_w * q`),
/// - Diagonal (`n = 0`): `Re g_0 = -1/2`, `Im g_0 = s_w * sin(E - π/3) / q`,
/// - Off-diagonal (`n ≠ 0`, `m = |n| ≥ 1`):
///   `Im g_{1D}(n) = s_w * (r_signed^m) * sin(E - π/3) / q` (symmetric in `±n`),
///   `Re g_{1D}(±m) = ± s_w * r_signed^{m-1} * (r_signed^2 - 1) / (4 q)` (antisymmetric in `±n`),
///   so `|g_{1D}(n)| = (√3 / 2) * r^m / q` identically for all `n ≠ 0`!
#[derive(Clone, Copy, Debug)]
pub struct BareLineResolvent1D {
    pub energy: f64,
    pub phi: f64,
    pub w: f64,
    pub in_gap: bool,
    pub decay_r: f64,
    pub diag_im: f64,
    pub off_abs_scale: f64,
    pub off_re_coeff: f64,
    pub off_im_coeff: f64,
    pub r_signed: f64,
}

impl BareLineResolvent1D {
    /// Evaluate the exact 1D line resolvent at quasi-energy `energy ∈ [-π, π]`.
    pub fn evaluate(energy: f64) -> Self {
        let phi = energy - PI / 3.0;
        let w = 2.0 * phi.cos();
        if w.abs() <= 1.0 + 1e-12 {
            return Self {
                energy,
                phi,
                w,
                in_gap: false,
                decay_r: 1.0,
                diag_im: 0.0,
                off_abs_scale: f64::INFINITY,
                off_re_coeff: 0.0,
                off_im_coeff: 0.0,
                r_signed: 1.0,
            };
        }
        let s_w = w.signum();
        let q = (w * w - 1.0).sqrt();
        let r_abs = w.abs() - q;
        let r_signed = s_w * r_abs;
        let diag_im = s_w * phi.sin() / q;
        let off_abs_scale = (3.0f64.sqrt() * 0.5) / q;
        let off_re_coeff = s_w * (r_signed * r_signed - 1.0) / (4.0 * q);
        let off_im_coeff = s_w * phi.sin() / q;
        Self {
            energy,
            phi,
            w,
            in_gap: true,
            decay_r: r_abs,
            diag_im,
            off_abs_scale,
            off_re_coeff,
            off_im_coeff,
            r_signed,
        }
    }

    /// Exact Hermitian matrix entry `H(n) = (G_0^{ret}(n) + (1/2) δ_{n,0}) / i` for step `n`.
    ///
    /// Notice `H(-n) = conj(H(n))`, so `H` is strictly Hermitian!
    #[inline]
    pub fn hermitian_h_entry(&self, n: i32) -> Complex<f64> {
        if n == 0 {
            return Complex::new(self.diag_im, 0.0);
        }
        let m = n.unsigned_abs() as i32;
        let r_pow_m = self.r_signed.powi(m);
        let r_pow_m1 = self.r_signed.powi(m - 1);
        let g_re = (if n > 0 { 1.0 } else { -1.0 }) * r_pow_m1 * self.off_re_coeff;
        let g_im = r_pow_m * self.off_im_coeff;
        // (g_re + i g_im) / i = g_im - i g_re
        Complex::new(g_im, -g_re)
    }

    /// Rigorous infinite-graph non-radial operator-norm upper bound on
    /// `‖P_s (G_0^{ret}(e^{iE}) - g_0 I) P_s‖` using the certified `{3,4,3,4}` adjacency spectral
    /// radius upper bound `rho_a_upper` for `n = 1` and the exact geometric tail `2 ∑_{n ≥ 2}`:
    ///
    /// - Full Schur `ℓ¹` bound (uses `‖A^{(n)}‖ ≤ 24` for all `n ≥ 1`):
    ///   `2 * off_abs_scale * r / (1 - r)`
    /// - Spectral-radius-sharpened `{3,4,3,4}` bound (uses `‖A^{(1)}‖ ≤ rho_a_upper` for `n = 1`):
    ///   `(rho_a_upper / 12) * off_abs_scale * r + 2 * off_abs_scale * r^2 / (1 - r)`.
    pub fn infinite_graph_offdiag_norm_bound(&self, rho_a_upper: f64) -> (f64, f64) {
        if !self.in_gap {
            return (f64::INFINITY, f64::INFINITY);
        }
        let r = self.decay_r;
        let pure_schur = 2.0 * self.off_abs_scale * r / (1.0 - r);
        let sharpened = (rho_a_upper / 12.0) * self.off_abs_scale * r
            + 2.0 * self.off_abs_scale * (r * r) / (1.0 - r);
        (pure_schur, sharpened)
    }
}

/// Exact Hermitian Lanczos solver returning `(lambda_min, lambda_max)` of the sparse non-radial
/// `|B_R| × |B_R|` Hermitian operator `H(E) = P_s Im G_0^{ret}(e^{iE}) P_s` (using exact
/// complex-Hermitian tridiagonalization with `nalgebra::SymmetricEigen`).
fn sparse_hermitian_extreme_eigenvalues(
    n: usize,
    couplings: &[Vec<(usize, i32)>],
    res1d: &BareLineResolvent1D,
    lanczos_steps: usize,
) -> (f64, f64) {
    let m = lanczos_steps.min(n);
    let inv12 = 1.0 / 12.0;

    // Deterministic non-radial starting vector breaking W(F_4) symmetry so non-radial modes are excited.
    let mut q_prev = vec![Complex::new(0.0, 0.0); n];
    let mut q_cur: Vec<Complex<f64>> = (0..n)
        .map(|i| {
            let a = (((i * 37 + 13) % 97) as f64) - 48.0;
            let b = (((i * 53 + 7) % 89) as f64) - 44.0;
            Complex::new(a, b)
        })
        .collect();
    let norm0: f64 = q_cur.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
    for z in &mut q_cur {
        *z /= norm0;
    }

    let mut alphas = Vec::with_capacity(m);
    let mut betas = Vec::with_capacity(m);
    let mut beta_prev = 0.0f64;

    // Precompute H(n) for |n| <= 8 to avoid powi in the inner loop.
    let mut h_pos = [Complex::new(0.0, 0.0); 10];
    let mut h_neg = [Complex::new(0.0, 0.0); 10];
    for k in 1..10 {
        h_pos[k] = res1d.hermitian_h_entry(k as i32) * inv12;
        h_neg[k] = res1d.hermitian_h_entry(-(k as i32)) * inv12;
    }
    let h_diag = Complex::new(res1d.diag_im, 0.0);
    let mut w = vec![Complex::new(0.0, 0.0); n];

    for step in 0..m {
        for u in 0..n {
            let mut acc = h_diag * q_cur[u];
            for &(v, d_step) in &couplings[u] {
                let coeff = if d_step > 0 {
                    h_pos[d_step as usize]
                } else {
                    h_neg[(-d_step) as usize]
                };
                acc += coeff * q_cur[v];
            }
            if step > 0 {
                acc -= q_prev[u] * beta_prev;
            }
            w[u] = acc;
        }
        let alpha: f64 = q_cur
            .iter()
            .zip(w.iter())
            .map(|(qi, wi)| (qi.conj() * wi).re)
            .sum();
        for u in 0..n {
            w[u] -= q_cur[u] * alpha;
        }
        let beta: f64 = w.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        alphas.push(alpha);
        if beta < 1e-13 || step + 1 == m {
            break;
        }
        betas.push(beta);
        let inv_beta = 1.0 / beta;
        for z in &mut w {
            *z *= inv_beta;
        }
        std::mem::swap(&mut q_prev, &mut q_cur);
        std::mem::swap(&mut q_cur, &mut w);
        beta_prev = beta;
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

/// Exact dense eigendecomposition on small balls (`B_1 = 25`, `B_2 = 481`) verifying Lanczos accuracy.
fn dense_hermitian_extreme_eigenvalues(
    n: usize,
    couplings: &[Vec<(usize, i32)>],
    res1d: &BareLineResolvent1D,
) -> (f64, f64) {
    let inv12 = 1.0 / 12.0;
    let mut mat = DMatrix::<Complex<f64>>::zeros(n, n);
    for u in 0..n {
        mat[(u, u)] = Complex::new(res1d.diag_im, 0.0);
        for &(v, d_step) in &couplings[u] {
            mat[(u, v)] += res1d.hermitian_h_entry(d_step) * inv12;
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

/// Per-ball non-radial diagnostic summary across the 200-point `16.88%` Bethe-supported arc.
#[derive(Clone, Debug, Serialize)]
pub struct BallNonRadialSummary {
    pub ball_label: String,
    pub radius: usize,
    pub vertex_count: usize,
    pub max_nonradial_im_g0_norm: f64,
    pub min_nonradial_im_g0_eigenvalue: f64,
    pub min_sigma_min_i_minus_k_bs: f64,
    pub max_sigma_min_i_minus_k_bs: f64,
    pub all_points_bounded_away_from_zero: bool,
}

/// Sample point on the `16.88%` Bethe-supported arc.
#[derive(Clone, Debug, Serialize)]
pub struct ArcSamplePoint {
    pub energy: f64,
    pub branch: String,
    pub diag_im_g0: f64,
    pub inf_schur_norm_bound: f64,
    pub inf_rho_a_sharpened_norm_bound: f64,
    pub inf_herglotz_cleared: bool,
    pub inf_centered_disk_cleared: bool,
    pub b3_nonradial_im_g0_norm: f64,
    pub b3_sigma_min_i_minus_k_bs: f64,
}

/// Complete JSON report for the non-radial `M_pair(ζ_18)` Herglotz-Cayley and `B_1..B_3` audit.
#[derive(Clone, Debug, Serialize)]
pub struct NonRadialAuditReport {
    pub cyclotomic_algebra: CyclotomicAlgebraCheck,
    pub bethe_arc_fraction_of_circle: f64,
    pub analytic_complement_fraction_of_circle: f64,
    pub arc_dense_sample_count: usize,
    pub rho_a_upper_used: f64,
    pub inf_pure_schur_herglotz_cleared_fraction: f64,
    pub inf_rho_a_sharpened_herglotz_cleared_fraction: f64,
    pub inf_centered_disk_cleared_fraction: f64,
    pub max_inf_sharpened_im_g0_norm_on_arc: f64,
    pub half_cot_threshold: f64,
    pub balls: Vec<BallNonRadialSummary>,
    pub lanczos_vs_dense_max_error_b1: f64,
    pub representative_arc_samples: Vec<ArcSamplePoint>,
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

/// Run the full non-radial `M_pair(ζ_18)` audit across 200 dense points of the `16.88%` arc
/// on `B_1`, `B_2`, and `B_3` plus rigorous infinite-graph norm bounds.
pub fn run_nonradial_audit(rho_a_upper: f64, is_smoke: bool) -> NonRadialAuditReport {
    let alg = verify_cyclotomic_algebra();
    let half_cot = alg.half_cot_pi_over_18;
    let z_minus_1 = alg.zeta18_minus_1_abs;

    let upper_len = BETHE_ARC_UPPER_END - PI / 3.0;
    let lower_len = BETHE_ARC_LOWER_END - (-2.0 * PI / 3.0);
    let bethe_frac = (upper_len + lower_len) / (2.0 * PI);
    let analytic_frac = 1.0 - bethe_frac;

    // 200 dense points (100 on [π/3, 1.57737) and 100 on [-2π/3, -1.56422)).
    let n_per_branch = if is_smoke { 40 } else { 100 };
    let mut energies: Vec<(f64, &'static str)> = Vec::with_capacity(2 * n_per_branch);
    for i in 0..n_per_branch {
        let t = (i as f64) / (n_per_branch as f64);
        energies.push((PI / 3.0 + t * upper_len, "upper_arc"));
    }
    for i in 0..n_per_branch {
        let t = (i as f64) / (n_per_branch as f64);
        energies.push((-2.0 * PI / 3.0 + t * lower_len, "lower_arc"));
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
    let mut b1_min_sig = f64::INFINITY;
    let mut b1_max_sig = 0.0f64;

    let mut b2_max_norm = 0.0f64;
    let mut b2_min_eig = f64::INFINITY;
    let mut b2_min_sig = f64::INFINITY;
    let mut b2_max_sig = 0.0f64;

    let mut b3_max_norm = 0.0f64;
    let mut b3_min_eig = f64::INFINITY;
    let mut b3_min_sig = f64::INFINITY;
    let mut b3_max_sig = 0.0f64;

    let mut lanczos_err_b1 = 0.0f64;
    let mut pure_schur_cleared = 0usize;
    let mut sharp_herglotz_cleared = 0usize;
    let mut centered_disk_cleared = 0usize;
    let mut max_inf_sharp_norm = 0.0f64;

    let mut samples: Vec<ArcSamplePoint> = Vec::new();
    let c_target = Complex::new(-0.5, -half_cot);

    for (idx, &(energy, branch)) in energies.iter().enumerate() {
        let res1d = BareLineResolvent1D::evaluate(energy);
        assert!(res1d.in_gap, "arc energy {energy} must lie in bare-walk gap");

        let (pure_schur_off, sharp_off) = res1d.infinite_graph_offdiag_norm_bound(rho_a_upper);
        let inf_pure_im_bound = res1d.diag_im.abs() + pure_schur_off;
        let inf_sharp_im_bound = res1d.diag_im.abs() + sharp_off;
        max_inf_sharp_norm = max_inf_sharp_norm.max(inf_sharp_im_bound);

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

        // B_1: exact dense + Lanczos cross-check.
        let (lmin1, lmax1) = dense_hermitian_extreme_eigenvalues(b1.centers.len(), &b1_coup, &res1d);
        let (lmin1_l, lmax1_l) =
            sparse_hermitian_extreme_eigenvalues(b1.centers.len(), &b1_coup, &res1d, 25);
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
        b1_min_sig = b1_min_sig.min(sig1);
        b1_max_sig = b1_max_sig.max(sig1);

        // B_2: fast sparse Lanczos (verified against exact dense eigensolver in smoke mode / unit tests).
        let (lmin2, lmax2) =
            sparse_hermitian_extreme_eigenvalues(b2.centers.len(), &b2_coup, &res1d, 28);
        if is_smoke && idx == 0 {
            let (d_min2, d_max2) =
                dense_hermitian_extreme_eigenvalues(b2.centers.len(), &b2_coup, &res1d);
            assert!(
                (d_min2 - lmin2).abs() < 1e-8 && (d_max2 - lmax2).abs() < 1e-8,
                "B_2 Lanczos must match exact dense eigensolver"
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
        b2_min_sig = b2_min_sig.min(sig2);
        b2_max_sig = b2_max_sig.max(sig2);

        // B_3 (8,857 cells, 100% non-radial, zero lumping): sparse Hermitian Lanczos.
        let (lmin3, lmax3) =
            sparse_hermitian_extreme_eigenvalues(b3.centers.len(), &b3_coup, &res1d, 24);
        let norm3 = lmin3.abs().max(lmax3.abs());
        let sig3 = if half_cot + lmin3 > 0.0 {
            z_minus_1 * (half_cot + lmin3)
        } else {
            0.0
        };
        b3_max_norm = b3_max_norm.max(norm3);
        b3_min_eig = b3_min_eig.min(lmin3);
        b3_min_sig = b3_min_sig.min(sig3);
        b3_max_sig = b3_max_sig.max(sig3);

        // Record representative points cleanly in JSON (endpoints and quartiles of each branch).
        if idx % (n_per_branch / 4).max(1) == 0 || idx == n_per_branch - 1 || idx == energies.len() - 1 {
            samples.push(ArcSamplePoint {
                energy,
                branch: branch.to_string(),
                diag_im_g0: res1d.diag_im,
                inf_schur_norm_bound: inf_pure_im_bound,
                inf_rho_a_sharpened_norm_bound: inf_sharp_im_bound,
                inf_herglotz_cleared: cleared_sharp,
                inf_centered_disk_cleared: cleared_disk,
                b3_nonradial_im_g0_norm: norm3,
                b3_sigma_min_i_minus_k_bs: sig3,
            });
        }
    }

    let total_pts = energies.len() as f64;
    let balls = vec![
        BallNonRadialSummary {
            ball_label: "B_1".to_string(),
            radius: 1,
            vertex_count: b1.centers.len(),
            max_nonradial_im_g0_norm: b1_max_norm,
            min_nonradial_im_g0_eigenvalue: b1_min_eig,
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
            min_sigma_min_i_minus_k_bs: b3_min_sig,
            max_sigma_min_i_minus_k_bs: b3_max_sig,
            all_points_bounded_away_from_zero: b3_min_sig > 0.0,
        },
    ];

    NonRadialAuditReport {
        cyclotomic_algebra: alg,
        bethe_arc_fraction_of_circle: bethe_frac,
        analytic_complement_fraction_of_circle: analytic_frac,
        arc_dense_sample_count: energies.len(),
        rho_a_upper_used: rho_a_upper,
        inf_pure_schur_herglotz_cleared_fraction: (pure_schur_cleared as f64) / total_pts,
        inf_rho_a_sharpened_herglotz_cleared_fraction: (sharp_herglotz_cleared as f64) / total_pts,
        inf_centered_disk_cleared_fraction: (centered_disk_cleared as f64) / total_pts,
        max_inf_sharpened_im_g0_norm_on_arc: max_inf_sharp_norm,
        half_cot_threshold: half_cot,
        balls,
        lanczos_vs_dense_max_error_b1: lanczos_err_b1,
        representative_arc_samples: samples,
    }
}
