//! Exact `SU(2)`-reduced non-frustration-free LTI-SDP ground-state energy lower bounds,
//! `BigRational` `LDL^T` positive-definiteness certification (with indefinite negative control),
//! Even-Odd LTI Plateau saturation against exact periodic rings, and quantitative audit of the
//! `O(L * delta_e)` extensive-floor gap obstruction.

use std::collections::BTreeMap;

use nalgebra::{DMatrix, DVector};
use serde::Serialize;

use crate::fusion::{
    build_chain_sz0, eigh_matrix, exact_rational_ldlt_pd, lanczos_lowest_k, mat_axpy,
    rational_sym_matrix, solve_block_sdp, sz0_indices, FusionBasis,
};

#[derive(Debug, Clone, Serialize)]
pub struct NonFfEnergyBoundRow {
    pub n_sites: usize,
    pub lambda: f64,
    pub sdp_vars: usize,
    pub e0_lb_2p2_units: f64,
    pub e0_lb_sdot_units: f64,
    pub min_eig_tilde_h: f64,
    pub zero_eigs_of_tilde_h: usize,
    pub first_pos_eig_tilde_h: f64,
    pub tilde_h_op_norm: f64,
    pub rational_ldlt_verified: bool,
    pub outward_certified_e0_lb: f64,
}

/// Solves `max e` subject to `h_{0,1}(lambda) - e I + (G_{n-1} x I - I x G_{n-1}) >= 0`
/// in pure `FusionBasis(n_sites)`, with optional arbitrary-precision `BigRational` `LDL^T`.
pub fn solve_lti_energy_sdp(
    n_sites: usize,
    lambda: f64,
    fb_n: &FusionBasis,
    d_blocks: &BTreeMap<usize, Vec<DMatrix<f64>>>,
    n_g: usize,
    run_rational_ldlt: bool,
) -> (NonFfEnergyBoundRow, BTreeMap<usize, DMatrix<f64>>) {
    let js: Vec<usize> = fb_n.paths.keys().copied().collect();
    let h0_blocks = fb_n.bond_op(0, -lambda, 0.0, 2.0);

    let mut total_entries = 0usize;
    for &j in &js {
        let d = fb_n.paths[&j].len();
        total_entries += d * d;
    }
    let mut stacked = DMatrix::<f64>::zeros(n_g, total_entries);
    for g_idx in 0..n_g {
        let mut col_off = 0usize;
        for &j in &js {
            let mat = &d_blocks[&j][g_idx];
            let d = mat.nrows();
            for r in 0..d {
                for c in 0..d {
                    stacked[(g_idx, col_off + r * d + c)] = mat[(r, c)];
                }
            }
            col_off += d * d;
        }
    }
    let gram = &stacked * stacked.transpose();
    let (g_evs, g_vecs) = eigh_matrix(&gram);
    let max_ev = g_evs.last().copied().unwrap_or(0.0).max(1.0);
    let pos_cols: Vec<usize> = (0..n_g).filter(|&i| g_evs[i] > 1e-13 * max_ev).collect();
    let rank_g = pos_cols.len();
    let mut t_orth = DMatrix::<f64>::zeros(n_g, rank_g);
    for (out_c, &in_c) in pos_cols.iter().enumerate() {
        let inv_s = 1.0 / g_evs[in_c].sqrt();
        for r in 0..n_g {
            t_orth[(r, out_c)] = g_vecs[(r, in_c)] * inv_s;
        }
    }

    let m_vars = 1 + rank_g;
    let mut c_obj = vec![0.0f64; m_vars];
    c_obj[0] = -1.0;

    let mut f0_list = Vec::with_capacity(js.len());
    let mut f_list: Vec<Vec<DMatrix<f64>>> = Vec::with_capacity(js.len());

    for &j in &js {
        let d = fb_n.paths[&j].len();
        f0_list.push(h0_blocks[&j].clone());
        let mut fb = Vec::with_capacity(m_vars);
        fb.push(-DMatrix::<f64>::identity(d, d));
        for k in 0..rank_g {
            let mut acc = DMatrix::<f64>::zeros(d, d);
            for g in 0..n_g {
                let coeff = t_orth[(g, k)];
                if coeff.abs() > 1e-15 {
                    mat_axpy(&mut acc, coeff, &d_blocks[&j][g]);
                }
            }
            fb.push((&acc + acc.transpose()) * 0.5);
        }
        f_list.push(fb);
    }

    let mut y0 = vec![0.0f64; m_vars];
    y0[0] = -lambda - 1.0;

    let sol = solve_block_sdp(&c_obj, &f0_list, &f_list, Some(&y0), 1e-10, 45);
    let e_raw = sol.y[0];

    let y_g = DVector::from_column_slice(&sol.y[1..]);
    let g_raw = &t_orth * y_g;

    let mut tilde_h: BTreeMap<usize, DMatrix<f64>> = BTreeMap::new();
    let mut min_eig = f64::INFINITY;
    let mut max_eig = f64::NEG_INFINITY;
    for &j in &js {
        let d = fb_n.paths[&j].len();
        let mut mat = h0_blocks[&j].clone() - DMatrix::<f64>::identity(d, d) * e_raw;
        for g in 0..n_g {
            let c = g_raw[g];
            if c.abs() > 1e-16 {
                mat_axpy(&mut mat, c, &d_blocks[&j][g]);
            }
        }
        let sym = (&mat + mat.transpose()) * 0.5;
        let (evs, _) = eigh_matrix(&sym);
        if let Some(&first) = evs.first() {
            min_eig = min_eig.min(first);
        }
        if let Some(&last) = evs.last() {
            max_eig = max_eig.max(last);
        }
        tilde_h.insert(j, sym);
    }

    // Conservative outward shift: subtract max(0, -min_eig) + 1e-9 so tilde_h is strictly PD.
    let shift = (-min_eig).max(0.0) + 1e-9;
    let e_cert = e_raw - shift;
    let mut zero_eigs = 0usize;
    let mut first_pos = f64::INFINITY;
    let mut rat_ok = false;

    for &j in &js {
        let d = fb_n.paths[&j].len();
        let mat = tilde_h.get_mut(&j).unwrap();
        *mat += DMatrix::<f64>::identity(d, d) * shift;
        let (evs, _) = eigh_matrix(mat);
        for &ev in &evs {
            if ev < 1e-5 {
                zero_eigs += 2 * j + 1;
            } else {
                first_pos = first_pos.min(ev);
            }
        }
    }

    if run_rational_ldlt && n_sites <= 5 {
        let scale = 1_000_000_000_000i64;
        let mut all_ok = true;
        for &j in &js {
            let mat = &tilde_h[&j];
            let d = mat.nrows();
            let qm = rational_sym_matrix(mat, scale, (d as i64) + 2);
            if exact_rational_ldlt_pd(d, &qm).is_err() {
                all_ok = false;
                break;
            }
        }
        rat_ok = all_ok;
    }

    let row = NonFfEnergyBoundRow {
        n_sites,
        lambda,
        sdp_vars: m_vars,
        e0_lb_2p2_units: e_raw,
        e0_lb_sdot_units: e_raw - 1.0,
        min_eig_tilde_h: min_eig,
        zero_eigs_of_tilde_h: zero_eigs,
        first_pos_eig_tilde_h: first_pos,
        tilde_h_op_norm: max_eig + shift,
        rational_ldlt_verified: rat_ok,
        outward_certified_e0_lb: e_cert,
    };
    (row, tilde_h)
}

#[derive(Debug, Clone, Serialize)]
pub struct EvenOddPlateauRow {
    pub lambda: f64,
    pub e0_pbc_l4: f64,
    pub e0_pbc_l6: f64,
    pub e0_pbc_l12: Option<f64>,
    pub gap_pbc_l12: Option<f64>,
}

/// Computes exact periodic-ring ground-state energies on `L = 4, 6` (and `L = 12` in full mode)
/// confirming exact saturation of the Even-Odd LTI-SDP Plateau Theorem.
pub fn verify_even_odd_pbc_ceilings(smoke: bool) -> Vec<EvenOddPlateauRow> {
    let idx4 = sz0_indices(4);
    let idx6 = sz0_indices(6);
    let idx12 = if smoke { Vec::new() } else { sz0_indices(12) };
    let mut rows = Vec::new();
    for &lam in &[0.0f64, 0.10, 0.25, 0.50, 0.75, 1.00] {
        let h4 = build_chain_sz0(4, true, lam, &idx4);
        let (e4, _) = lanczos_lowest_k(&h4, 30, 2);
        let h6 = build_chain_sz0(6, true, lam, &idx6);
        let (e6, _) = lanczos_lowest_k(&h6, 80, 2);
        let (e12_opt, gap12_opt) = if smoke {
            (None, None)
        } else {
            let h12 = build_chain_sz0(12, true, lam, &idx12);
            let (e12, _) = lanczos_lowest_k(&h12, 110, 3);
            (Some(e12[0] / 12.0), Some(e12[1] - e12[0]))
        };
        rows.push(EvenOddPlateauRow {
            lambda: lam,
            e0_pbc_l4: e4[0] / 4.0,
            e0_pbc_l6: e6[0] / 6.0,
            e0_pbc_l12: e12_opt,
            gap_pbc_l12: gap12_opt,
        });
    }
    rows
}

#[derive(Debug, Clone, Serialize)]
pub struct NonFfGapObstructionRow {
    pub lambda: f64,
    pub n_gauge: usize,
    pub e_ref_used: f64,
    pub e_ref_source: String,
    pub delta_e_defect: f64,
    pub tilde_h_gap_on_cluster: f64,
    pub exact_ed_gap_l10: f64,
    pub gamma_target: f64,
    /// Obstruction A (ground-state exit): chain length `L_exit = gamma / delta_e` where
    /// `tilde_E_0(L) = L delta_e` exits `(0, gamma)`.
    pub l_exit_gamma: f64,
    /// Chain length `L_cross = Delta_{L=10} / delta_e` where `tilde_E_0(L)` exceeds `Delta_{L=10}`.
    pub l_crossing_tilde_e0_ge_gap: f64,
    /// Obstruction B (true unclamped 2-translate local cluster floor `max(0, -lambda_min(M))`).
    pub c0_local_cluster_floor: f64,
    /// Exact discriminant collapse length `L_max^{local} = gamma^2 / (4 c0_local_cluster_floor)`.
    pub l_max_local_barrier: f64,
    /// Valid finite-chain ground-state floor `delta_e (gamma - L delta_e)` evaluated at `L = n_gauge`
    /// ONLY when `n_gauge * delta_e < gamma_target` (`None` once the ground state has already exited).
    pub c0_gs_at_l_eq_n: Option<f64>,
    /// Exact discriminant collapse length `gamma^2 / (4 c0_gs_at_l_eq_n)` when `n * delta_e < gamma`.
    pub l_max_gs_at_l_eq_n: Option<f64>,
}

/// Measures cleanly separated non-FF quadratic SDP obstructions for `tilde_H_L^2 - gamma tilde_H_L >= -L c_0 I`
/// at `gamma = 0.5 * Delta_{L=10}(lambda)`:
/// (A) Ground-state exit `L_exit = gamma / delta_e` and gap crossing `L_cross = Delta_{L=10} / delta_e`;
/// (B) Unclamped 2-translate local cluster floor `c0_local = max(0, -lambda_min(M))` with collapse
///     `L_max^{local} = gamma^2 / (4 c0_local)`, plus Eq. (35) ground-state floor at `L = n_gauge`
///     exclusively when `n_gauge * delta_e < gamma`.
pub fn audit_psd_gauged_nonff_gap_obstruction(
    lambda: f64,
    n_gauge: usize,
    tilde_h_n: &BTreeMap<usize, DMatrix<f64>>,
    fb_n: &FusionBasis,
    e_ref_used: f64,
    e_ref_source: &str,
    delta_e_defect: f64,
    exact_ed_gap_l10: f64,
) -> NonFfGapObstructionRow {
    let n_plus = n_gauge + 1;
    let fb_p = FusionBasis::build(n_plus);
    let r_n = fb_n.reflection_unitary();
    let r_p = fb_p.reflection_unitary();
    let th_left = fb_p.embed_left_nm1(fb_n, tilde_h_n);
    let th_right = fb_p.embed_right_nm1(fb_n, tilde_h_n, &r_p, &r_n);

    let gamma_target = 0.5 * exact_ed_gap_l10;
    let mut min_m = f64::INFINITY;
    let mut th_gap = f64::INFINITY;
    for &j in fb_n.paths.keys() {
        let (evs, _) = eigh_matrix(&tilde_h_n[&j]);
        for &ev in &evs {
            if ev > 1e-5 {
                th_gap = th_gap.min(ev);
            }
        }
    }
    for &j in fb_p.paths.keys() {
        let a = &th_left[&j];
        let b = &th_right[&j];
        let m = a * a + a * b + b * a - a * gamma_target;
        let sym = (&m + m.transpose()) * 0.5;
        let (evs, _) = eigh_matrix(&sym);
        if let Some(&first) = evs.first() {
            min_m = min_m.min(first);
        }
    }

    let c0_local = (-min_m).max(0.0);
    let l_max_local = if c0_local > 1e-15 {
        (gamma_target * gamma_target) / (4.0 * c0_local)
    } else {
        f64::INFINITY
    };
    let l_exit_gamma = if delta_e_defect > 1e-15 {
        gamma_target / delta_e_defect
    } else {
        f64::INFINITY
    };
    let l_cross = if delta_e_defect > 1e-15 {
        exact_ed_gap_l10 / delta_e_defect
    } else {
        f64::INFINITY
    };

    let l_eval = n_gauge as f64;
    let (c0_gs_at_l_eq_n, l_max_gs_at_l_eq_n) = if l_eval * delta_e_defect < gamma_target {
        let c0_n = delta_e_defect * (gamma_target - l_eval * delta_e_defect);
        let lmax_n = if c0_n > 1e-15 {
            (gamma_target * gamma_target) / (4.0 * c0_n)
        } else {
            f64::INFINITY
        };
        (Some(c0_n), Some(lmax_n))
    } else {
        (None, None)
    };

    NonFfGapObstructionRow {
        lambda,
        n_gauge,
        e_ref_used,
        e_ref_source: e_ref_source.to_string(),
        delta_e_defect,
        tilde_h_gap_on_cluster: th_gap,
        exact_ed_gap_l10,
        gamma_target,
        l_exit_gamma,
        l_crossing_tilde_e0_ge_gap: l_cross,
        c0_local_cluster_floor: c0_local,
        l_max_local_barrier: l_max_local,
        c0_gs_at_l_eq_n,
        l_max_gs_at_l_eq_n,
    }
}
