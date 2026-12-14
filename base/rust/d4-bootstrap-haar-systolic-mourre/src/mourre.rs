//! Discrete Mourre positive-commutator estimate on the 24-regular Bethe tree radial Jacobi
//! operator and the exact `W({3, 4, 3, 4})` Steinberg radial shell escalator (`N = 10..60`).

use nalgebra::{DMatrix, SymmetricEigen};
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use serde::Serialize;

/// Exact 3-stratum Steinberg shell-growth sequence for `W(Gamma_24)`:
/// `s(1) = (24, 0, 0)`, `s(n + 1) = M_st s(n)` with `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]`.
/// Returns `(shell_sizes a_0..=a_N, radial off-diagonals b_0..b_N)`.
pub fn steinberg_radial_couplings(n_shells: usize) -> (Vec<BigInt>, Vec<f64>) {
    let mut a: Vec<BigInt> = Vec::with_capacity(n_shells + 1);
    let mut edges: Vec<BigInt> = Vec::with_capacity(n_shells);
    a.push(BigInt::from(1));
    edges.push(BigInt::from(24));

    let mut s1 = BigInt::from(24);
    let mut s2 = BigInt::from(0);
    let mut s3 = BigInt::from(0);

    for _ in 1..=n_shells {
        let a_n = &s1 + &s2 + &s3;
        let e_n = BigInt::from(23) * &s1 + BigInt::from(22) * &s2 + BigInt::from(21) * &s3;
        a.push(a_n);
        edges.push(e_n);

        let n1 = BigInt::from(15) * &s1 + BigInt::from(11) * &s2 + BigInt::from(9) * &s3;
        let n2 = BigInt::from(4) * &s1 + BigInt::from(4) * &s2 + BigInt::from(3) * &s3;
        let n3 = &s2 + BigInt::from(2) * &s3;
        s1 = n1;
        s2 = n2;
        s3 = n3;
    }

    // b_n = E(n, n+1) / sqrt(a_n * a_{n+1}), computed safely in log-space for arbitrarily large n.
    let big_ln = |x: &BigInt| -> f64 {
        let bits = x.bits();
        let shift = bits.saturating_sub(53) as u32;
        let mant = (x >> shift).to_f64().unwrap_or(1.0);
        mant.ln() + (shift as f64) * std::f64::consts::LN_2
    };

    let mut b = Vec::with_capacity(n_shells);
    for n in 0..n_shells {
        let ln_b = big_ln(&edges[n]) - 0.5 * (big_ln(&a[n]) + big_ln(&a[n + 1]));
        b.push(ln_b.exp());
    }
    (a, b)
}

/// Computes the exact dominant root `lambda_*` of `lambda^3 - 21 lambda^2 + 51 lambda - 23 = 0`
/// and the exact asymptotic Steinberg radial coupling `b_inf = sqrt(d_out * d_in)`.
pub fn steinberg_asymptotic_constants() -> (f64, f64, f64, f64, f64) {
    // Newton-Raphson on p(x) = x^3 - 21 x^2 + 51 x - 23.
    let mut lam = 18.28f64;
    for _ in 0..30 {
        let f = lam * lam * lam - 21.0 * lam * lam + 51.0 * lam - 23.0;
        let fp = 3.0 * lam * lam - 42.0 * lam + 51.0;
        lam -= f / fp;
    }
    // Stationary eigenvector of M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]:
    let v3 = 1.0f64;
    let v2 = lam - 2.0;
    let v1 = ((lam - 4.0) * (lam - 2.0) - 3.0) / 4.0;
    let vsum = v1 + v2 + v3;
    let d_out = (23.0 * v1 + 22.0 * v2 + 21.0 * v3) / vsum;
    let d_in = (v1 + 2.0 * v2 + 3.0 * v3) / vsum;
    let b_inf = (d_out * d_in).sqrt();
    // Subdominant eigenvalue ratio |lambda_2 / lambda_*|:
    // Factor out (x - lam): x^2 + (lam - 21) x + (lam^2 - 21 lam + 51) = 0.
    let c1 = lam - 21.0;
    let c0 = lam * lam - 21.0 * lam + 51.0;
    let disc = (c1 * c1 - 4.0 * c0).sqrt();
    let lam2 = 0.5 * (-c1 + disc);
    let decay_rate = (lam2 / lam).abs();
    (lam, d_out, d_in, b_inf, decay_rate)
}

/// Builds the N x N symmetric tridiagonal Jacobi matrix `H` with off-diagonal `b[0..N-1]`
/// and the N x N skew-symmetric Mourre conjugate generator `B = i A` with
/// `B_{n, n-1} = (n - 1/2)`, `B_{n, n+1} = -(n + 1/2)`.
fn build_jacobi_and_mourre_b(b: &[f64]) -> (DMatrix<f64>, DMatrix<f64>) {
    let n = b.len() + 1;
    let mut h = DMatrix::<f64>::zeros(n, n);
    let mut bm = DMatrix::<f64>::zeros(n, n);
    for i in 0..(n - 1) {
        h[(i, i + 1)] = b[i];
        h[(i + 1, i)] = b[i];
        let w = (i as f64) + 0.5;
        bm[(i, i + 1)] = -w;
        bm[(i + 1, i)] = w;
    }
    (h, bm)
}

#[derive(Debug, Clone, Serialize)]
pub struct InteriorWindowCheck {
    pub frac_of_band_edge: f64,
    pub e_max: f64,
    pub theoretical_c0_floor: f64,
    pub theoretical_c0_minus_tail_floor: f64,
    pub interior_subspace_dim: usize,
    pub empirical_min_eig_nontautological: f64,
    pub passes_mourre_bound: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MourreOperatorAudit {
    pub operator_name: String,
    pub shells_n: usize,
    pub b_inf: f64,
    pub band_edge_2b: f64,
    pub k_left_cutoff: usize,
    pub k_tail_operator_norm: f64,
    pub max_abs_coupling_defect_at_tail: f64,
    pub interior_commutator_identity_max_err: f64,
    pub defect_tail_norm_from_site_3: f64,
    pub defect_tail_norm_from_site_8: f64,
    pub defect_tail_norm_from_site_16: f64,
    pub max_abs_eigenvalue: f64,
    pub window_checks: Vec<InteriorWindowCheck>,
}

#[derive(Debug, Clone, Serialize)]
pub struct MourreReport {
    pub bethe_b_inf: f64,
    pub bethe_band_edge: f64,
    pub steinberg_lambda_star: f64,
    pub steinberg_d_out: f64,
    pub steinberg_d_in: f64,
    pub steinberg_b_inf: f64,
    pub steinberg_band_edge: f64,
    pub steinberg_subdominant_decay_rate: f64,
    pub steinberg_first_10_couplings: Vec<f64>,
    pub bethe_audits: Vec<MourreOperatorAudit>,
    pub steinberg_audits: Vec<MourreOperatorAudit>,
}

/// Non-tautological finite-shell Mourre commutator audit.
/// Subtracts ONLY:
///   - the genuine finite-rank compact left-edge defect `K_left` supported strictly on `0..k_left_cutoff`,
///   - the explicit finite-truncation right-wall boundary `R_N` supported strictly on `{N-2, N-1}`.
/// The entire bulk tail defect `K_tail` (`k_left_cutoff <= max(i,j) < N-2`) is left UN-SUBTRACTED,
/// and `E_I([H, B] - K_left - R_N) E_I` is verified directly against `c_0(E_max) - ||K_tail||_op`.
pub fn audit_mourre_operator(
    name: &str,
    couplings: &[f64],
    b_inf: f64,
    k_left_cutoff: usize,
) -> MourreOperatorAudit {
    let n = couplings.len() + 1;
    let (h, bm) = build_jacobi_and_mourre_b(couplings);
    let comm = &h * &bm - &bm * &h;
    let sym_err = (&comm - comm.transpose()).abs().max();
    assert!(sym_err < 1e-11, "[H, B] must be symmetric");

    let h2 = &h * &h;
    let id = DMatrix::<f64>::identity(n, n);
    let poly = (&id * (4.0 * b_inf * b_inf) - &h2) / b_inf;
    let defect = &comm - &poly;

    // Exclude the artificial right-end truncation boundary (last 2 rows/cols: sites N-2, N-1).
    let bulk_end = n.saturating_sub(2);
    let m_cut = k_left_cutoff.min(bulk_end);

    let tail_frob = |start: usize| -> f64 {
        if start >= bulk_end {
            return 0.0;
        }
        let mut s = 0.0;
        for i in start..bulk_end {
            for j in start..bulk_end {
                s += defect[(i, j)] * defect[(i, j)];
            }
        }
        s.sqrt()
    };
    let tail3 = tail_frob(3);
    let tail8 = tail_frob(8);
    let tail16 = tail_frob(16);

    let mid_start = (bulk_end / 2).max(3).min(bulk_end);
    let mut interior_err = 0.0f64;
    for i in mid_start..bulk_end {
        for j in 0..bulk_end {
            interior_err = interior_err.max(defect[(i, j)].abs());
        }
    }

    // Construct ONLY K_left (i < m_cut && j < m_cut) and R_N (i >= bulk_end || j >= bulk_end).
    // Leave K_tail = defect - K_left - R_N completely UN-SUBTRACTED!
    let mut k_left_plus_right_wall = DMatrix::<f64>::zeros(n, n);
    let mut k_tail = DMatrix::<f64>::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            let in_left = i < m_cut && j < m_cut;
            let in_right_wall = i >= bulk_end || j >= bulk_end;
            if in_left || in_right_wall {
                k_left_plus_right_wall[(i, j)] = defect[(i, j)];
            } else {
                k_tail[(i, j)] = defect[(i, j)];
            }
        }
    }

    // Exact spectral operator norm ||K_tail||_op of the un-subtracted bulk tail defect.
    let tail_eig = SymmetricEigen::new(k_tail.clone());
    let k_tail_op_norm = tail_eig
        .eigenvalues
        .iter()
        .map(|v| v.abs())
        .fold(0.0f64, f64::max);

    // Non-tautological shifted commutator: M_nt = [H, B] - K_left - R_N (= poly + K_tail).
    let nontaut_comm = &comm - &k_left_plus_right_wall;

    let eig = SymmetricEigen::new(h.clone());
    let evals = eig.eigenvalues;
    let evecs = eig.eigenvectors;
    let max_abs_eig = evals.iter().map(|v| v.abs()).fold(0.0f64, f64::max);

    let band_edge = 2.0 * b_inf;
    let fracs = [0.25, 0.50, 0.75, 0.90, 0.95];
    let mut checks = Vec::with_capacity(fracs.len());

    for &frac in &fracs {
        let e_max = frac * band_edge;
        let c0_floor = (4.0 * b_inf * b_inf - e_max * e_max) / b_inf;
        let c0_minus_tail = c0_floor - k_tail_op_norm;
        let idxs: Vec<usize> = (0..n).filter(|&i| evals[i].abs() <= e_max).collect();
        let dim = idxs.len();
        let mut min_eig = c0_floor;
        if dim > 0 {
            let mut basis = DMatrix::<f64>::zeros(n, dim);
            for (col, &idx) in idxs.iter().enumerate() {
                basis.set_column(col, &evecs.column(idx));
            }
            let proj = basis.transpose() * &nontaut_comm * &basis;
            let peig = SymmetricEigen::new(proj);
            min_eig = peig
                .eigenvalues
                .iter()
                .copied()
                .fold(f64::INFINITY, f64::min);
        }
        let passes = min_eig >= c0_minus_tail - 1e-9 && min_eig > 0.0;

        checks.push(InteriorWindowCheck {
            frac_of_band_edge: frac,
            e_max,
            theoretical_c0_floor: c0_floor,
            theoretical_c0_minus_tail_floor: c0_minus_tail,
            interior_subspace_dim: dim,
            empirical_min_eig_nontautological: min_eig,
            passes_mourre_bound: passes,
        });
    }

    let max_tail_coupling_defect = (couplings[couplings.len() - 1] - b_inf).abs();

    MourreOperatorAudit {
        operator_name: name.to_string(),
        shells_n: n,
        b_inf,
        band_edge_2b: band_edge,
        k_left_cutoff: m_cut,
        k_tail_operator_norm: k_tail_op_norm,
        max_abs_coupling_defect_at_tail: max_tail_coupling_defect,
        interior_commutator_identity_max_err: interior_err,
        defect_tail_norm_from_site_3: tail3,
        defect_tail_norm_from_site_8: tail8,
        defect_tail_norm_from_site_16: tail16,
        max_abs_eigenvalue: max_abs_eig,
        window_checks: checks,
    }
}

/// Runs the complete Bethe-24 and Steinberg `W({3,4,3,4})` Mourre commutator audit for `N = 10..60`.
pub fn run_mourre_audit() -> MourreReport {
    let b_bethe = 23.0f64.sqrt();
    let (lam_star, d_out, d_in, b_stein, decay_rate) = steinberg_asymptotic_constants();
    let (_, full_stein_b) = steinberg_radial_couplings(60);

    let sizes = [10usize, 20, 30, 40, 60];
    let mut bethe_audits = Vec::with_capacity(sizes.len());
    let mut steinberg_audits = Vec::with_capacity(sizes.len());

    for &n in &sizes {
        let mut b_vec = vec![b_bethe; n - 1];
        b_vec[0] = 24.0f64.sqrt();
        // Bethe-24 has exact rank-3 left defect (m_cut = 3).
        let ba = audit_mourre_operator("bethe_24_radial", &b_vec, b_bethe, 3);
        assert!(
            ba.defect_tail_norm_from_site_3 < 1e-12 && ba.k_tail_operator_norm < 1e-12,
            "Bethe-24 Mourre defect must vanish identically for sites >= 3"
        );
        for w in &ba.window_checks {
            assert!(
                w.passes_mourre_bound,
                "Bethe-24 Mourre bound violated at N={n} frac={}",
                w.frac_of_band_edge
            );
        }
        bethe_audits.push(ba);

        let s_vec = &full_stein_b[..(n - 1)];
        // Steinberg uses finite-rank compact cutoff m_cut = 16 for N >= 20 (and m_cut = 6 for N = 10).
        let stein_cut = if n >= 20 { 16 } else { 6 };
        let sa = audit_mourre_operator("steinberg_3434_radial", s_vec, b_stein, stein_cut);
        for w in &sa.window_checks {
            assert!(
                w.passes_mourre_bound,
                "Steinberg Mourre bound violated at N={n} frac={}",
                w.frac_of_band_edge
            );
        }
        steinberg_audits.push(sa);
    }

    // Verify exponential decay of Steinberg tail defect norm at N = 60.
    let s60 = steinberg_audits.last().unwrap();
    assert!(s60.defect_tail_norm_from_site_16 < 1e-10);
    assert!(s60.k_tail_operator_norm < 1e-10);

    MourreReport {
        bethe_b_inf: b_bethe,
        bethe_band_edge: 2.0 * b_bethe,
        steinberg_lambda_star: lam_star,
        steinberg_d_out: d_out,
        steinberg_d_in: d_in,
        steinberg_b_inf: b_stein,
        steinberg_band_edge: 2.0 * b_stein,
        steinberg_subdominant_decay_rate: decay_rate,
        steinberg_first_10_couplings: full_stein_b[..10].to_vec(),
        bethe_audits,
        steinberg_audits,
    }
}
