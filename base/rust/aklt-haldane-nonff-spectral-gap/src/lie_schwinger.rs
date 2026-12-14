#![forbid(unsafe_code)]

//! Exact single-bond AKLT Schrieffer-Wolff excitation localization (`4.76x` Rayleigh energy,
//! `~21x/site` decay), exact finite-block Step-1 (`|I| = 2, 4, 6`) Lie-Schwinger matrix
//! norm and overlap-commutator certificates, and zero-hidden-constant 1D Cauchy-Kovalevskaya
//! Stirling-BCH infinite-chain stability radii (both assumption-free Gaussian-LR and
//! buffered DFPR benchmark regimes, with explicit negative controls).

use std::collections::BTreeMap;

use nalgebra::DMatrix;
use serde::Serialize;

use crate::mps_nogo::{embed_r_site_sz0, lanczos_ground_state, sz0_indices, SparseMat};
use crate::su2_aklt::{
    build_su2_basis, eigh_matrix, lift_su2, operator_norm, reduce_bond_su2, reduce_contiguous_su2,
    two_site_projectors,
};

/// Single-bond AKLT Schrieffer-Wolff excitation super-localization report.
#[derive(Debug, Clone, Serialize)]
pub struct Sw1LocalizationReport {
    pub chain_length: usize,
    pub sz0_dim: usize,
    pub v0_perp_norm: f64,
    pub chi0_norm: f64,
    pub cg_residual: f64,
    pub rayleigh_energy: f64,
    pub rayleigh_over_aklt_gap: f64,
    pub harmonic_energy: f64,
    pub harmonic_over_aklt_gap: f64,
    pub excitation_density_by_dist: Vec<(usize, f64)>,
    pub adjacent_decay_ratio: f64,
    pub e2_second_order_density: f64,
}

fn dot_slice(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

/// Deterministic projected Conjugate Gradient solving `H_0 x = rhs` on `psi0^perp`.
fn cg_solve_projected(h0: &SparseMat, rhs: &[f64], psi0: &[f64], tol: f64, max_iter: usize) -> Vec<f64> {
    let n = h0.n;
    let project = |v: &mut [f64]| {
        let ov = dot_slice(psi0, v);
        for i in 0..n {
            v[i] -= ov * psi0[i];
        }
    };
    let mut x = vec![0.0f64; n];
    let mut r = rhs.to_vec();
    project(&mut r);
    let mut p = r.clone();
    let mut rs_old = dot_slice(&r, &r);
    let rhs_norm = rs_old.sqrt().max(1e-15);

    for _ in 0..max_iter {
        if rs_old.sqrt() <= tol * rhs_norm {
            break;
        }
        let mut ap = h0.matvec(&p);
        project(&mut ap);
        let pap = dot_slice(&p, &ap);
        if pap <= 1e-34 {
            break;
        }
        let alpha = rs_old / pap;
        for i in 0..n {
            x[i] += alpha * p[i];
            r[i] -= alpha * ap[i];
        }
        project(&mut r);
        let rs_new = dot_slice(&r, &r);
        let beta = rs_new / rs_old;
        for i in 0..n {
            p[i] = r[i] + beta * p[i];
        }
        rs_old = rs_new;
    }
    project(&mut x);
    x
}

/// Measures the exact single-bond SW1 excitation super-localization on a periodic chain of length `l`.
pub fn check_single_bond_sw1_localization(l: usize) -> Sw1LocalizationReport {
    let idx = sz0_indices(l);
    let n_st = idx.len();
    let ops = two_site_projectors();
    let h_aklt = &ops.p2 * 2.0;
    let v_bond = -&ops.p0;
    let all_shifts: Vec<usize> = (0..l).collect();

    let h0 = embed_r_site_sz0(&h_aklt, 2, &all_shifts, l, &idx);
    let (_e0, psi0) = lanczos_ground_state(&h0, 110);

    // Apply single-bond operator -P^(0)_{0,1} to psi0
    let v0_op = embed_r_site_sz0(&v_bond, 2, &[0], l, &idx);
    let v0_psi = v0_op.matvec(&psi0);
    let ov = dot_slice(&psi0, &v0_psi);
    let v0_perp: Vec<f64> = (0..n_st).map(|i| v0_psi[i] - ov * psi0[i]).collect();
    let nrm2 = dot_slice(&v0_perp, &v0_perp);
    let hv = h0.matvec(&v0_perp);
    let rayleigh = dot_slice(&v0_perp, &hv) / nrm2;

    let neg_v0: Vec<f64> = v0_perp.iter().map(|x| -x).collect();
    let chi0 = cg_solve_projected(&h0, &neg_v0, &psi0, 1e-13, 600);
    let h_chi = h0.matvec(&chi0);
    let cg_res = (0..n_st)
        .map(|i| (h_chi[i] + v0_perp[i]).powi(2))
        .sum::<f64>()
        .sqrt();

    let chi_nrm2 = dot_slice(&chi0, &chi0);
    let harmonic = nrm2 / (-dot_slice(&v0_perp, &chi0));

    let mut density_by_dist = Vec::new();
    for j in 0..=(l / 2) {
        let hj = embed_r_site_sz0(&h_aklt, 2, &[j], l, &idx);
        let hj_c = hj.matvec(&chi0);
        let e_j = dot_slice(&chi0, &hj_c) / chi_nrm2;
        density_by_dist.push((j, e_j));
    }

    // 2nd-order perturbation energy density e_2 = sum_r <chi_0 | v_r_perp>
    let mut e2_sum = 0.0;
    for r in 0..l {
        let vr_op = embed_r_site_sz0(&v_bond, 2, &[r], l, &idx);
        let vr_psi = vr_op.matvec(&psi0);
        let ov_r = dot_slice(&psi0, &vr_psi);
        let c_r: f64 = (0..n_st)
            .map(|i| chi0[i] * (vr_psi[i] - ov_r * psi0[i]))
            .sum();
        e2_sum += c_r;
    }

    let aklt_gap = 0.70024;
    let adj_ratio = if density_by_dist.len() >= 3 && density_by_dist[2].1 > 0.0 {
        density_by_dist[1].1 / density_by_dist[2].1
    } else {
        0.0
    };

    Sw1LocalizationReport {
        chain_length: l,
        sz0_dim: n_st,
        v0_perp_norm: nrm2.sqrt(),
        chi0_norm: chi_nrm2.sqrt(),
        cg_residual: cg_res,
        rayleigh_energy: rayleigh,
        rayleigh_over_aklt_gap: rayleigh / aklt_gap,
        harmonic_energy: harmonic,
        harmonic_over_aklt_gap: harmonic / aklt_gap,
        excitation_density_by_dist: density_by_dist,
        adjacent_decay_ratio: adj_ratio,
        e2_second_order_density: e2_sum,
    }
}

/// Exact finite-block Step-1 Lie-Schwinger certificate for buffer width `b` (`|I| = 2 + 2b`).
#[derive(Debug, Clone, Serialize)]
pub struct Step1BlockCert {
    pub buffer_b: usize,
    pub interval_len: usize,
    pub extended_len: usize,
    pub s_op_norm: f64,
    pub c0_ground_shift: f64,
    pub delta_ltqo_norm: f64,
    pub d0_q_block_norm: f64,
    pub d0_full_norm: f64,
    pub boundary_leak_offdiag_norm: f64,
    pub boundary_comm_full_norm: f64,
    pub boundary_comm_qq_norm: f64,
    pub overlap_v_comm_norms: Vec<(i32, f64)>,
    pub overlap_v_comm_sum: f64,
}

/// Computes exact Step-1 generator `S_I = -H_{0,I}^+ Q_I (-P^(0)_{b,b+1}) P_I + h.c.`
/// and certifies its exact operator norm, exact ground-block shift `c_0`, Super-LTQO residual
/// `||P_I (V + c_0 I) P_I||`, `Q_I`-diagonal norm `||Q_I (V + c_0 I) Q_I||`, full `D_0` norm,
/// off-diagonal boundary leak `||[S_I, h_left] P_{I+}||`, full boundary commutator `||[S_I, h_left]||`,
/// `Q_{I+}`-diagonal boundary norm, and EVERY overlapping bond commutator `||[V_j, S_I]||`!
pub fn certify_step1_block_generator(buffer_b: usize) -> Step1BlockCert {
    let l_i = 2 + 2 * buffer_b;
    let l_ip = l_i + 1;
    let ops = two_site_projectors();
    let h_aklt = &ops.p2 * 2.0;
    let v_centered = -(&ops.p0 - DMatrix::<f64>::identity(9, 9) * (1.0 / 3.0));

    let basis_i = build_su2_basis(l_i);
    let mut h0_i: BTreeMap<usize, DMatrix<f64>> = basis_i
        .hw
        .iter()
        .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
        .collect();
    for bond in 0..(l_i - 1) {
        let hb = reduce_bond_su2(&h_aklt, bond, &basis_i);
        for (j, mat) in &hb {
            *h0_i.get_mut(j).unwrap() += mat;
        }
    }
    let v_mid = reduce_bond_su2(&v_centered, buffer_b, &basis_i);

    let mut s_i_blocks: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut s_norm = 0.0f64;
    let mut p_diag_eigs: Vec<f64> = Vec::new();
    let mut p_mats: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut q_mats: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();

    for (&j, hj) in &h0_i {
        let d = hj.nrows();
        let (evs, evecs) = eigh_matrix(hj);
        let mut p_mat = DMatrix::<f64>::zeros(d, d);
        let mut q_mat = DMatrix::<f64>::zeros(d, d);
        let mut hpinv_q = DMatrix::<f64>::zeros(d, d);
        for k in 0..d {
            let col = evecs.column(k);
            let proj = &col * col.transpose();
            if evs[k] < 1e-10 {
                p_mat += &proj;
                // Record eigenvalue of P_I V_mid P_I in this sector (dim 1 in J=0 and J=1)
                let val = (col.transpose() * &v_mid[&j] * &col)[(0, 0)];
                p_diag_eigs.push(val);
            } else {
                q_mat += &proj;
                hpinv_q += &proj * (1.0 / evs[k]);
            }
        }
        let x = -(&hpinv_q * &v_mid[&j] * &p_mat);
        let sj = &x - x.transpose();
        s_norm = s_norm.max(operator_norm(&sj));
        s_i_blocks.insert(j, sj);
        p_mats.insert(j, p_mat);
        q_mats.insert(j, q_mat);
    }

    // Center the 4D ground block P_I V_mid P_I by its minimax midpoint (-c_0):
    //   V_mid + c_0 I = (-c_0) I_shift? Specifically:
    //   D_{0,I} = P_I V_mid P_I + Q_I V_mid Q_I = (-c_0) I + Q_I(V_mid + c_0 I)Q_I + P_I(V_mid + c_0 I)P_I.
    let p_min = p_diag_eigs.iter().copied().fold(f64::INFINITY, f64::min);
    let p_max = p_diag_eigs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let c0_ground_shift = -0.5 * (p_min + p_max);
    let mut delta_ltqo_norm = 0.0f64;
    let mut d0_q_block_norm = 0.0f64;
    let mut d0_full_norm = 0.0f64;
    for &j in h0_i.keys() {
        let d = h0_i[&j].nrows();
        let eye = DMatrix::<f64>::identity(d, d);
        let v_shift = &v_mid[&j] + &eye * c0_ground_shift;
        let p_blk = &p_mats[&j] * &v_shift * &p_mats[&j];
        let q_blk = &q_mats[&j] * &v_shift * &q_mats[&j];
        let d0_blk = &p_mats[&j] * &v_mid[&j] * &p_mats[&j] + &q_mats[&j] * &v_mid[&j] * &q_mats[&j];
        delta_ltqo_norm = delta_ltqo_norm.max(operator_norm(&p_blk));
        d0_q_block_norm = d0_q_block_norm.max(operator_norm(&q_blk));
        d0_full_norm = d0_full_norm.max(operator_norm(&d0_blk));
    }

    // Lift S_I to 3^{L_I} and embed into I+ = [0 .. L_I] (length L_I + 1) on sites [1 .. L_I]!
    let s_i_full = lift_su2(&s_i_blocks, &basis_i);
    let basis_ip = build_su2_basis(l_ip);
    let mut h0_ip: BTreeMap<usize, DMatrix<f64>> = basis_ip
        .hw
        .iter()
        .map(|(&j, u)| (j, DMatrix::<f64>::zeros(u.ncols(), u.ncols())))
        .collect();
    for bond in 0..(l_ip - 1) {
        let hb = reduce_bond_su2(&h_aklt, bond, &basis_ip);
        for (j, mat) in &hb {
            *h0_ip.get_mut(j).unwrap() += mat;
        }
    }
    let h_left = reduce_bond_su2(&h_aklt, 0, &basis_ip);
    let s_ip = reduce_contiguous_su2(&s_i_full, 1, l_i, &basis_ip);

    let mut leak_norm = 0.0f64;
    let mut full_comm_norm = 0.0f64;
    let mut qq_comm_norm = 0.0f64;

    for (&j, hj_ip) in &h0_ip {
        let comm = &s_ip[&j] * &h_left[&j] - &h_left[&j] * &s_ip[&j];
        full_comm_norm = full_comm_norm.max(operator_norm(&comm));
        let (evs, evecs) = eigh_matrix(hj_ip);
        let d = hj_ip.nrows();
        let k_cols: Vec<usize> = (0..d).filter(|&i| evs[i] < 1e-10).collect();
        let q_cols: Vec<usize> = (0..d).filter(|&i| evs[i] >= 1e-10).collect();
        if !k_cols.is_empty() {
            let mut p_ip = DMatrix::<f64>::zeros(d, k_cols.len());
            for (oc, &ic) in k_cols.iter().enumerate() {
                p_ip.set_column(oc, &evecs.column(ic));
            }
            leak_norm = leak_norm.max(operator_norm(&(&comm * &p_ip)));
        }
        if !q_cols.is_empty() {
            let mut q_ip = DMatrix::<f64>::zeros(d, q_cols.len());
            for (oc, &ic) in q_cols.iter().enumerate() {
                q_ip.set_column(oc, &evecs.column(ic));
            }
            qq_comm_norm = qq_comm_norm.max(operator_norm(&(q_ip.transpose() * &comm * &q_ip)));
        }
    }

    // Exact overlapping bond commutators ||[V_j, S_I]||_op for EVERY bond touching I!
    let mut overlap_norms = Vec::new();
    let mut overlap_sum = 0.0f64;

    let v_left = reduce_bond_su2(&v_centered, 0, &basis_ip);
    let mut c_left = 0.0f64;
    for &j in basis_ip.hw.keys() {
        let cm = &v_left[&j] * &s_ip[&j] - &s_ip[&j] * &v_left[&j];
        c_left = c_left.max(operator_norm(&cm));
    }
    overlap_norms.push((-1, c_left));
    overlap_sum += c_left;

    for bond in 0..(l_i - 1) {
        let vb = reduce_bond_su2(&v_centered, bond, &basis_i);
        let mut cb = 0.0f64;
        for &j in basis_i.hw.keys() {
            let cm = &vb[&j] * &s_i_blocks[&j] - &s_i_blocks[&j] * &vb[&j];
            cb = cb.max(operator_norm(&cm));
        }
        overlap_norms.push((bond as i32, cb));
        overlap_sum += cb;
    }

    overlap_norms.push(((l_i - 1) as i32, c_left));
    overlap_sum += c_left;

    Step1BlockCert {
        buffer_b,
        interval_len: l_i,
        extended_len: l_ip,
        s_op_norm: s_norm,
        c0_ground_shift,
        delta_ltqo_norm,
        d0_q_block_norm,
        d0_full_norm,
        boundary_leak_offdiag_norm: leak_norm,
        boundary_comm_full_norm: full_comm_norm,
        boundary_comm_qq_norm: qq_comm_norm,
        overlap_v_comm_norms: overlap_norms,
        overlap_v_comm_sum: overlap_sum,
    }
}

/// Exact bare Gaussian-erfc + 1D single-cut Duhamel Lieb-Robinson + AKLT MPS LTQO
/// linear contraction envelope (under the left-endpoint norm `||W||_kappa`):
///   eta_spec = exp(-sigma^2 * gamma_eff^2 / 2)
///   eta_cut  = 2 * sqrt(2/pi) * (sigma / T) * exp(-T^2 / (2 sigma^2))
///   eta_ltqo = 8 * 3^{-b}
///   eta_2b   = 2 * exp(kappa * (2b + 1)) * (2 J_c T)^{b+1} / (b+1)!
///   eta_bare = exp(2 * kappa * b) * (eta_spec + eta_cut + eta_ltqo) + eta_2b.
pub fn gaussian_lr_linear_contraction(
    gamma_eff: f64,
    sigma: f64,
    b_buf: usize,
    j_c: f64,
    t_cut: f64,
    kappa: f64,
) -> (f64, f64, f64) {
    let eta_spec = (-0.5 * sigma * sigma * gamma_eff * gamma_eff).exp();
    let eta_cut = 2.0
        * (2.0 / std::f64::consts::PI).sqrt()
        * (sigma / t_cut)
        * (-0.5 * t_cut * t_cut / (sigma * sigma)).exp();
    let eta_ltqo = 8.0 * 3.0f64.powi(-(b_buf as i32));
    let x = 2.0 * j_c * t_cut;
    let mut log_fact = 0.0f64;
    for k in 1..=(b_buf + 1) {
        log_fact += (k as f64).ln();
    }
    let eta_lr_bare = 2.0
        * (kappa * ((2 * b_buf + 1) as f64)).exp()
        * (((b_buf + 1) as f64) * x.ln() - log_fact).exp();
    let eta_bare =
        (2.0 * kappa * (b_buf as f64)).exp() * (eta_spec + eta_cut + eta_ltqo) + eta_lr_bare;
    (eta_spec, eta_cut + eta_lr_bare, eta_bare)
}

/// Complete all-orders Step-1 (`|I| = 6`) BCH remainder bounds under the left-endpoint norm
/// at decay `kappa_0` with pre-decay slice `dk_s1 > 0` (`kappa_pre = kappa_0 + dk_s1`).
/// Returns `(e1_total, alpha_step1, d1_norm_k0, d1_straddle_k0, r_s1)`.
#[allow(clippy::too_many_arguments)]
fn complete_step1_bch_bounds(
    lam: f64,
    k0: f64,
    dk_s1: f64,
    gamma_open: f64,
    s1_norm: f64,
    delta_ltqo: f64,
    d0_q_norm: f64,
    d0_full_norm: f64,
    leak_off: f64,
    b_full: f64,
    b_qq: f64,
    v_comm_sum: f64,
) -> (f64, f64, f64, f64, f64) {
    let kpre = k0 + dk_s1;
    // O(lambda) off-diagonal & LTQO terms in V^(1):
    //   Delta_0 (length 6) + b_L^off + b_R^off (length 7)
    let e1_lin = lam * (delta_ltqo * (6.0 * k0).exp() + 2.0 * leak_off * (7.0 * k0).exp());
    // O(lambda^2) p = 1 BCH commutators in V^(1) at TRUE support lengths:
    //   (1/2) ad_{S1}(V)  [7 overlapping bonds, len <= 7]
    //   (1/2) ad_{S1}(D0) [11 overlapping translates, len <= 11]
    //   (1/2) ad_{S1}(B1) [ALL 24 overlapping translates: 12 left + 12 right, len <= 12]
    let e1_quad = (lam * lam)
        * (0.5 * v_comm_sum * (7.0 * k0).exp()
            + 11.0 * s1_norm * d0_full_norm * (11.0 * k0).exp()
            + 24.0 * s1_norm * b_full * (12.0 * k0).exp());
    // O(lambda^3+) ALL p >= 2 BCH terms via exact CK commutator lemma at kappa_pre:
    let r_s1 = 2.0 * (-k0).exp() * lam * s1_norm * (6.0 * kpre).exp() / dk_s1;
    if r_s1 >= 0.99 {
        return (f64::INFINITY, f64::INFINITY, f64::INFINITY, f64::INFINITY, r_s1);
    }
    let v_kpre = (2.0 / 3.0) * (2.0 * kpre).exp();
    let r1_kpre = d0_full_norm * (6.0 * kpre).exp() + 2.0 * b_full * (7.0 * kpre).exp();
    let e1_tail = lam * (v_kpre + r1_kpre / 3.0) * (r_s1 * r_s1) / (1.0 - r_s1);
    let e1 = e1_lin + e1_quad + e1_tail;

    // Exact finite-range Q-diagonal D^(1) = lambda * (d_0 [len 6] + b_L^QQ + b_R^QQ [len 7]):
    let alpha_step1 = lam * (5.0 * d0_q_norm + 12.0 * b_qq) / gamma_open;
    let d1_norm_k0 = lam * (d0_q_norm * (6.0 * k0).exp() + 2.0 * b_qq * (7.0 * k0).exp());
    let d1_straddle_k0 = lam * (5.0 * d0_q_norm * (6.0 * k0).exp() + 12.0 * b_qq * (7.0 * k0).exp());
    (e1, alpha_step1, d1_norm_k0, d1_straddle_k0, r_s1)
}

/// Closed-form zero-hidden-constant contraction witness matching Lean `Theorem 5` & `Theorem 6`.
#[derive(Debug, Clone, Serialize)]
pub struct StabilityRadiusWitness {
    pub regime: String,
    pub is_unconditional: bool,
    pub gamma_open: f64,
    pub alpha_cap: f64,
    pub gamma_eff: f64,
    pub delta_pbc: f64,
    pub b_buffer: usize,
    pub kappa_0: f64,
    pub kappa_inf: f64,
    pub tau: f64,
    pub rho: f64,
    pub eta_bare: f64,
    pub eta_dressed_lr: f64,
    pub eta_exterior_straddle: f64,
    pub eta_lin: f64,
    pub m_s: f64,
    pub b_diag_factor: f64,
    pub c_bch: f64,
    pub lambda_star: f64,
    pub r_1_at_star: f64,
    pub alpha_tot_at_star: f64,
    pub certified_gap_at_star: f64,
    pub neg_ctrl_lambda: f64,
    pub neg_ctrl_fails_contraction: bool,
}

/// Evaluates the exact closed-form geometric contraction theorem (`Theorem 5`) for a given
/// `(gamma_open, alpha_cap, kappa_0, kappa_inf, tau, rho, eta_lin, m_s, b_diag, c_bch)` and
/// Step-1 input `(e1, alpha_step1)`, enforcing self-consistent `alpha_tot <= alpha_cap < 1`
/// and using `1 + c_bch * r1 / (1 - r1)` (valid for all `c_bch > 0`)!
#[allow(clippy::too_many_arguments)]
fn check_closed_form_contraction(
    gamma_open: f64,
    alpha_cap: f64,
    kappa_0: f64,
    kappa_inf: f64,
    tau: f64,
    rho: f64,
    eta_lin: f64,
    m_s: f64,
    b_diag: f64,
    c_bch: f64,
    e1: f64,
    alpha_step1: f64,
) -> (bool, f64, f64) {
    if !(0.0 < kappa_inf
        && kappa_inf < kappa_0
        && 0.0 < rho
        && rho < tau
        && tau < 1.0
        && 0.0 < alpha_cap
        && alpha_cap < 1.0
        && eta_lin < rho)
    {
        return (false, f64::INFINITY, f64::INFINITY);
    }
    let dk1 = (1.0 - tau) * (kappa_0 - kappa_inf);
    let r1 = (2.0 * (-kappa_inf).exp() * m_s * e1) / dk1;
    if r1 >= 0.5 || !r1.is_finite() {
        return (false, r1, f64::INFINITY);
    }
    let lhs_contract = eta_lin + (c_bch * r1) / (1.0 - r1);
    let rel_fac = (-kappa_inf).exp() / (std::f64::consts::E * kappa_inf * gamma_open);
    // Conservative relative-form bound including b_diag = 2 e^{2 kappa_0 b} and (1 + c_bch r1 / (1 - r1)):
    let alpha_tot =
        alpha_step1 + rel_fac * b_diag * (1.0 + (c_bch * r1) / (1.0 - r1)) * e1 / (1.0 - rho);
    let ok = lhs_contract <= rho && alpha_tot <= alpha_cap;
    (ok, r1, alpha_tot)
}

/// Full zero-hidden-constant stability audit separating:
///   (A) UNCONDITIONAL assumption-free all-scales dressed Gaussian-LR theorems (direct, Step-1, Lean exact)
///   (B) CONDITIONAL buffered benchmark regimes (`b_eff = 2`, explicit `e^{2 kappa_0 b_eff}` in `M_S`, `B_D`, `C_BCH`,
///       plus complete all-orders Step-1 BCH remainder, and Lean exact rational instantiation).
#[derive(Debug, Clone, Serialize)]
pub struct StabilityAuditReport {
    pub unconditional_gaussian_lr_direct: StabilityRadiusWitness,
    pub unconditional_gaussian_lr_step1: StabilityRadiusWitness,
    pub lean_unconditional_gaussian_lr: StabilityRadiusWitness,
    pub conditional_buffered_generic_m2: StabilityRadiusWitness,
    pub conditional_buffered_aklt_ltqo: StabilityRadiusWitness,
    pub conditional_buffered_aklt_step1: StabilityRadiusWitness,
    pub lean_conditional_buffered_step1: StabilityRadiusWitness,
}

pub fn run_stability_audit(
    gamma_open_weighted: f64,
    gamma_open_m2_unweighted: f64,
    delta_pbc: f64,
    step1_b2: &Step1BlockCert,
) -> StabilityAuditReport {
    // Helper evaluating UNCONDITIONAL all-scales dressed Gaussian-LR contraction for a given
    // parameter tuple `(alpha_cap, sigma, b_buf, t_cut, k1, kinf, rho, tau)` and `use_step1`.
    let solve_unconditional = |use_step1: bool, label_prefix: &str| -> StabilityRadiusWitness {
        let mut best: Option<StabilityRadiusWitness> = None;
        for &alpha_cap in &[0.02f64, 0.05, 0.10, 0.20] {
            let gamma_eff = (1.0 - alpha_cap) * gamma_open_weighted;
            for &sigma in &[2.4f64, 2.6, 2.8, 3.0, 3.4, 3.8] {
                for &b_buf in &[26usize, 30, 34, 38, 44, 52] {
                    for &t_cut in &[4.0f64, 4.4, 4.8, 5.2, 5.6, 6.2] {
                        if 2.0 * t_cut >= (b_buf as f64) {
                            continue;
                        }
                        for &k1 in &[0.0005f64, 0.001, 0.002] {
                            let kinf = 0.25 * k1;
                            let (_es, _elr, eta_bare) = gaussian_lr_linear_contraction(
                                gamma_eff, sigma, b_buf, 1.0, t_cut, k1,
                            );
                            if eta_bare >= 0.82 {
                                continue;
                            }
                            let rho = (eta_bare + 0.10).min(0.92);
                            let tau = 0.5 * (rho + 1.0);
                            let dk1 = (1.0 - tau) * (k1 - kinf);
                            let m_s = (2.0 / std::f64::consts::PI).sqrt()
                                * sigma
                                * (2.0 * k1 * (b_buf as f64)).exp();
                            let b_diag = 2.0 * (2.0 * k1 * (b_buf as f64)).exp();

                            let eval_lam = |lam: f64| -> (bool, f64, f64, f64, f64, f64, f64) {
                                let (e1, alpha_s1, d1_norm, d1_straddle, _r_s1) = if use_step1 {
                                    complete_step1_bch_bounds(
                                        lam,
                                        k1,
                                        0.25,
                                        gamma_open_weighted,
                                        step1_b2.s_op_norm,
                                        step1_b2.delta_ltqo_norm,
                                        step1_b2.d0_q_block_norm,
                                        step1_b2.d0_full_norm,
                                        step1_b2.boundary_leak_offdiag_norm,
                                        step1_b2.boundary_comm_full_norm,
                                        step1_b2.boundary_comm_qq_norm,
                                        step1_b2.overlap_v_comm_sum,
                                    )
                                } else {
                                    ((2.0 / 3.0) * (2.0 * k1).exp() * lam, 0.0, 0.0, 0.0, 0.0)
                                };
                                if !e1.is_finite() {
                                    return (false, f64::INFINITY, f64::INFINITY, f64::INFINITY, f64::INFINITY, f64::INFINITY, f64::INFINITY);
                                }
                                // Uniform all-scales bound on ||D^(j)||_{k_inf}:
                                let d_tot_kinf = d1_norm + b_diag * e1 / (1.0 - rho);
                                // Piece 2 dressed Duhamel correction (J_c = 1):
                                let eta_dress = 2.0
                                    * (k1 * ((2 * b_buf + 1) as f64)).exp()
                                    * (-2.0 * kinf).exp()
                                    * d_tot_kinf
                                    * (2.0 * t_cut).exp();
                                // Piece 3 exterior diagonal straddling correction (uniform in j):
                                let straddle_sum = d1_straddle
                                    + (b_diag * e1) / (std::f64::consts::E * dk1 * (1.0 - rho / tau));
                                let eta_ext = 4.0 * (-kinf).exp() * m_s * straddle_sum;
                                let eta_tot = eta_bare + eta_dress + eta_ext;
                                let c_bch = 1.0 + (2.0 * k1 * (b_buf as f64)).exp() + 0.5 * eta_tot;
                                let (ok, r1, alpha_tot) = check_closed_form_contraction(
                                    gamma_open_weighted,
                                    alpha_cap,
                                    k1,
                                    kinf,
                                    tau,
                                    rho,
                                    eta_tot,
                                    m_s,
                                    b_diag,
                                    c_bch,
                                    e1,
                                    alpha_s1,
                                );
                                (ok, r1, alpha_tot, eta_dress, eta_ext, eta_tot, c_bch)
                            };

                            let (mut lo, mut hi) = (0.0f64, 1e-3f64);
                            for _ in 0..52 {
                                let mid = 0.5 * (lo + hi);
                                if eval_lam(mid).0 {
                                    lo = mid;
                                } else {
                                    hi = mid;
                                }
                            }
                            let (ok_lo, r1_lo, alpha_lo, ed_lo, ee_lo, et_lo, cb_lo) = eval_lam(lo);
                            if ok_lo && best.as_ref().map_or(true, |b| lo > b.lambda_star) {
                                let neg_lam = lo * 1.25 + 1e-8;
                                let (ok_neg, _, _, _, _, _, _) = eval_lam(neg_lam);
                                best = Some(StabilityRadiusWitness {
                                    regime: format!(
                                        "{label_prefix} (b={b_buf}, sigma={sigma}, T={t_cut})"
                                    ),
                                    is_unconditional: true,
                                    gamma_open: gamma_open_weighted,
                                    alpha_cap,
                                    gamma_eff,
                                    delta_pbc,
                                    b_buffer: b_buf,
                                    kappa_0: k1,
                                    kappa_inf: kinf,
                                    tau,
                                    rho,
                                    eta_bare,
                                    eta_dressed_lr: ed_lo,
                                    eta_exterior_straddle: ee_lo,
                                    eta_lin: et_lo,
                                    m_s,
                                    b_diag_factor: b_diag,
                                    c_bch: cb_lo,
                                    lambda_star: lo,
                                    r_1_at_star: r1_lo,
                                    alpha_tot_at_star: alpha_lo,
                                    certified_gap_at_star: (1.0 - alpha_lo) * delta_pbc,
                                    neg_ctrl_lambda: neg_lam,
                                    neg_ctrl_fails_contraction: !ok_neg,
                                });
                            }
                        }
                    }
                }
            }
        }
        best.expect("Unconditional all-scales dressed Gaussian-LR contraction must succeed")
    };

    let unconditional_gaussian_lr_direct =
        solve_unconditional(false, "unconditional_gaussian_lr_direct");
    let unconditional_gaussian_lr_step1 =
        solve_unconditional(true, "unconditional_gaussian_lr_step1");

    // Exact rational Lean 4.35.0 Theorem 6(A) UNCONDITIONAL Gaussian-LR instantiation!
    // Outward-rounded rationals directly verified in Lean:
    //   gamma_open = 2/5 (= 0.40 <= 0.403376), alpha_cap = 1/50 (= 0.02), gamma_eff = 49/125 (= 0.392),
    //   delta_pbc = 69952/100000, sigma = 13/5 (= 2.6), b = 34, T = 26/5 (= 5.2),
    //   k1 = 1/1000, kinf = 1/4000, rho = 17/20 (= 0.85), tau = 37/40 (= 0.925), dk_s1 = 1/4,
    //   s1 <= 1681/10000, delta_ltqo <= 73/10000, d0_q <= 671/1000, d0_full <= 2/3,
    //   leak <= 347/10000, b_full <= 1395/10000, b_qq <= 1392/10000, v_comm_sum <= 74/100.
    let lean_unconditional_gaussian_lr = {
        let g_q = 0.40f64;
        let ac_q = 0.02f64;
        let ge_q = 0.392f64;
        let sig_q = 2.6f64;
        let b_q = 34usize;
        let t_q = 5.2f64;
        let k1_q = 0.001f64;
        let kinf_q = 0.00025f64;
        let rho_q = 0.85f64;
        let tau_q = 0.925f64;
        let dk1_q = (1.0 - tau_q) * (k1_q - kinf_q);
        let (_es, _elr, eta_bare_q) =
            gaussian_lr_linear_contraction(ge_q, sig_q, b_q, 1.0, t_q, k1_q);
        let m_s_q = (2.0 / std::f64::consts::PI).sqrt() * sig_q * (2.0 * k1_q * (b_q as f64)).exp();
        let b_d_q = 2.0 * (2.0 * k1_q * (b_q as f64)).exp();

        let eval_lean_a = |lam: f64| -> (bool, f64, f64, f64, f64, f64, f64) {
            let (e1, alpha_s1, d1_norm, d1_straddle, _) = complete_step1_bch_bounds(
                lam,
                k1_q,
                0.25,
                g_q,
                1681.0 / 10000.0,
                73.0 / 10000.0,
                671.0 / 1000.0,
                2.0 / 3.0,
                347.0 / 10000.0,
                1395.0 / 10000.0,
                1392.0 / 10000.0,
                74.0 / 100.0,
            );
            let d_tot = d1_norm + b_d_q * e1 / (1.0 - rho_q);
            let eta_dress = 2.0
                * (k1_q * ((2 * b_q + 1) as f64)).exp()
                * (-2.0 * kinf_q).exp()
                * d_tot
                * (2.0 * t_q).exp();
            let straddle =
                d1_straddle + (b_d_q * e1) / (std::f64::consts::E * dk1_q * (1.0 - rho_q / tau_q));
            let eta_ext = 4.0 * (-kinf_q).exp() * m_s_q * straddle;
            let eta_tot = eta_bare_q + eta_dress + eta_ext;
            let c_bch = 1.0 + (2.0 * k1_q * (b_q as f64)).exp() + 0.5 * eta_tot;
            let (ok, r1, alpha_tot) = check_closed_form_contraction(
                g_q, ac_q, k1_q, kinf_q, tau_q, rho_q, eta_tot, m_s_q, b_d_q, c_bch, e1, alpha_s1,
            );
            (ok, r1, alpha_tot, eta_dress, eta_ext, eta_tot, c_bch)
        };
        let lam_a = 3.0e-7f64; // exact 3 / 10^7 certified in Lean 4.35.0 Theorem 6(A)
        let (ok_a, r1_a, alpha_a, ed_a, ee_a, et_a, cb_a) = eval_lean_a(lam_a);
        assert!(ok_a, "Lean Theorem 6(A) unconditional Gaussian-LR must pass at 3e-7");
        let neg_a = 4.0e-7f64;
        let (ok_neg_a, _, _, _, _, _, _) = eval_lean_a(neg_a);
        assert!(!ok_neg_a, "Lean Theorem 6(A) negative control at 4e-7 must fail");
        StabilityRadiusWitness {
            regime: "lean_unconditional_gaussian_lr_step1 (b=34, sigma=13/5, T=26/5)".to_string(),
            is_unconditional: true,
            gamma_open: g_q,
            alpha_cap: ac_q,
            gamma_eff: ge_q,
            delta_pbc: 0.69952,
            b_buffer: b_q,
            kappa_0: k1_q,
            kappa_inf: kinf_q,
            tau: tau_q,
            rho: rho_q,
            eta_bare: eta_bare_q,
            eta_dressed_lr: ed_a,
            eta_exterior_straddle: ee_a,
            eta_lin: et_a,
            m_s: m_s_q,
            b_diag_factor: b_d_q,
            c_bch: cb_a,
            lambda_star: lam_a,
            r_1_at_star: r1_a,
            alpha_tot_at_star: alpha_a,
            certified_gap_at_star: (1.0 - alpha_a) * 0.69952,
            neg_ctrl_lambda: neg_a,
            neg_ctrl_fails_contraction: !ok_neg_a,
        }
    };

    // (B) CONDITIONAL buffered benchmark regimes:
    //     Explicitly conditioned on higher-scale buffered contraction hypothesis
    //     (b_eff = 2, eta_lin = 0.10, M_S = exp(2 * k0 * b_eff) / gamma_eff,
    //      B_D = 2 * exp(2 * k0 * b_eff), C_BCH = 1 + exp(2 * k0 * b_eff) + eta_lin / 2),
    //     combining exact AKLT gaps with the COMPLETE all-orders Step-1 BCH remainder!
    let solve_conditional_buffered =
        |name: &str, gamma_open: f64, max_kappa: f64, use_step1: bool| -> StabilityRadiusWitness {
            let mut best: Option<StabilityRadiusWitness> = None;
            let alpha_cap = 0.25f64;
            let gamma_eff = (1.0 - alpha_cap) * gamma_open;
            let eta_lin = 0.10f64;
            let b_eff = 2usize;
            for step_k in 1..=50 {
                let k0 = 0.02 + (0.35f64.min(max_kappa) - 0.02) * (step_k as f64) / 50.0;
                for &k_inf_frac in &[0.20f64, 0.30, 0.45] {
                    let kinf = k_inf_frac * k0;
                    for &(rho, tau) in &[(0.55f64, 0.65f64), (0.65, 0.72), (0.72, 0.78)] {
                        let buf_fac = (2.0 * k0 * (b_eff as f64)).exp();
                        let m_s = buf_fac / gamma_eff;
                        let b_diag = 2.0 * buf_fac;
                        let c_bch = 1.0 + buf_fac + 0.5 * eta_lin;

                        let eval_lam = |lam: f64| -> (bool, f64, f64) {
                            let (e1, alpha_s1) = if use_step1 {
                                let (e, a, _, _, _) = complete_step1_bch_bounds(
                                    lam,
                                    k0,
                                    0.15,
                                    gamma_open,
                                    step1_b2.s_op_norm,
                                    step1_b2.delta_ltqo_norm,
                                    step1_b2.d0_q_block_norm,
                                    step1_b2.d0_full_norm,
                                    step1_b2.boundary_leak_offdiag_norm,
                                    step1_b2.boundary_comm_full_norm,
                                    step1_b2.boundary_comm_qq_norm,
                                    step1_b2.overlap_v_comm_sum,
                                );
                                (e, a)
                            } else {
                                ((2.0 / 3.0) * (2.0 * k0).exp() * lam, 0.0)
                            };
                            if !e1.is_finite() {
                                return (false, f64::INFINITY, f64::INFINITY);
                            }
                            check_closed_form_contraction(
                                gamma_open, alpha_cap, k0, kinf, tau, rho, eta_lin, m_s, b_diag,
                                c_bch, e1, alpha_s1,
                            )
                        };
                        let (mut lo, mut hi) = (0.0f64, 0.05f64);
                        for _ in 0..48 {
                            let mid = 0.5 * (lo + hi);
                            if eval_lam(mid).0 {
                                lo = mid;
                            } else {
                                hi = mid;
                            }
                        }
                        let (ok_lo, r1_lo, alpha_lo) = eval_lam(lo);
                        if ok_lo && best.as_ref().map_or(true, |b| lo > b.lambda_star) {
                            let neg_lam = lo * 1.15 + 1e-5;
                            let (ok_neg, _, _) = eval_lam(neg_lam);
                            best = Some(StabilityRadiusWitness {
                                regime: name.to_string(),
                                is_unconditional: false,
                                gamma_open,
                                alpha_cap,
                                gamma_eff,
                                delta_pbc,
                                b_buffer: b_eff,
                                kappa_0: k0,
                                kappa_inf: kinf,
                                tau,
                                rho,
                                eta_bare: eta_lin,
                                eta_dressed_lr: 0.0,
                                eta_exterior_straddle: 0.0,
                                eta_lin,
                                m_s,
                                b_diag_factor: b_diag,
                                c_bch,
                                lambda_star: lo,
                                r_1_at_star: r1_lo,
                                alpha_tot_at_star: alpha_lo,
                                certified_gap_at_star: (1.0 - alpha_lo) * delta_pbc,
                                neg_ctrl_lambda: neg_lam,
                                neg_ctrl_fails_contraction: !ok_neg,
                            });
                        }
                    }
                }
            }
            best.expect("Conditional buffered contraction must succeed")
        };

    let conditional_buffered_generic_m2 = solve_conditional_buffered(
        "conditional_buffered_generic_m2",
        gamma_open_m2_unweighted,
        0.5 * 3.0f64.ln() * 0.95,
        false,
    );
    let conditional_buffered_aklt_ltqo = solve_conditional_buffered(
        "conditional_buffered_aklt_ltqo",
        gamma_open_weighted,
        3.0f64.ln() * 0.95,
        false,
    );
    let conditional_buffered_aklt_step1 = solve_conditional_buffered(
        "conditional_buffered_aklt_step1_i6",
        gamma_open_weighted,
        3.0f64.ln() * 0.95,
        true,
    );

    // Exact rational Lean 4.35.0 Theorem 6(B) CONDITIONAL buffered Step-1 instantiation!
    //   gamma_open = 2/5, alpha_cap = 1/4, gamma_eff = 3/10, b_eff = 2,
    //   k0 = 2/25 (= 0.08), kinf = 1/50 (= 0.02), rho = 11/20, tau = 13/20, eta_lin = 1/10, dk_s1 = 3/20,
    //   M_S = exp(4 * k0) / (3/10), B_D = 2 * exp(4 * k0), C_BCH = 1 + exp(4 * k0) + 1/20.
    let lean_conditional_buffered_step1 = {
        let g_q = 0.40f64;
        let ac_q = 0.25f64;
        let ge_q = 0.30f64;
        let b_eff = 2usize;
        let k0_q = 0.08f64;
        let kinf_q = 0.02f64;
        let rho_q = 0.55f64;
        let tau_q = 0.65f64;
        let eta_q = 0.10f64;
        let buf_fac = (4.0 * k0_q).exp();
        let m_s_q = buf_fac / ge_q;
        let b_d_q = 2.0 * buf_fac;
        let c_bch_q = 1.0 + buf_fac + 0.5 * eta_q;

        let eval_lean_b = |lam: f64| -> (bool, f64, f64) {
            let (e1, alpha_s1, _, _, _) = complete_step1_bch_bounds(
                lam,
                k0_q,
                0.15,
                g_q,
                1681.0 / 10000.0,
                73.0 / 10000.0,
                671.0 / 1000.0,
                2.0 / 3.0,
                347.0 / 10000.0,
                1395.0 / 10000.0,
                1392.0 / 10000.0,
                74.0 / 100.0,
            );
            check_closed_form_contraction(
                g_q, ac_q, k0_q, kinf_q, tau_q, rho_q, eta_q, m_s_q, b_d_q, c_bch_q, e1, alpha_s1,
            )
        };
        let lam_b = 0.0023f64; // exact 23 / 10000 certified in Lean 4.35.0 Theorem 6(B)
        let (ok_b, r1_b, alpha_b) = eval_lean_b(lam_b);
        assert!(ok_b, "Lean Theorem 6(B) conditional buffered Step-1 must pass at 0.0023");
        let neg_b = 0.0026f64;
        let (ok_neg_b, _, _) = eval_lean_b(neg_b);
        assert!(!ok_neg_b, "Lean Theorem 6(B) negative control at 0.0026 must fail");
        StabilityRadiusWitness {
            regime: "lean_conditional_buffered_step1_i6 (b_eff=2, eta_lin=1/10)".to_string(),
            is_unconditional: false,
            gamma_open: g_q,
            alpha_cap: ac_q,
            gamma_eff: ge_q,
            delta_pbc: 0.69952,
            b_buffer: b_eff,
            kappa_0: k0_q,
            kappa_inf: kinf_q,
            tau: tau_q,
            rho: rho_q,
            eta_bare: eta_q,
            eta_dressed_lr: 0.0,
            eta_exterior_straddle: 0.0,
            eta_lin: eta_q,
            m_s: m_s_q,
            b_diag_factor: b_d_q,
            c_bch: c_bch_q,
            lambda_star: lam_b,
            r_1_at_star: r1_b,
            alpha_tot_at_star: alpha_b,
            certified_gap_at_star: (1.0 - alpha_b) * 0.69952,
            neg_ctrl_lambda: neg_b,
            neg_ctrl_fails_contraction: !ok_neg_b,
        }
    };

    StabilityAuditReport {
        unconditional_gaussian_lr_direct,
        unconditional_gaussian_lr_step1,
        lean_unconditional_gaussian_lr,
        conditional_buffered_generic_m2,
        conditional_buffered_aklt_ltqo,
        conditional_buffered_aklt_step1,
        lean_conditional_buffered_step1,
    }
}
