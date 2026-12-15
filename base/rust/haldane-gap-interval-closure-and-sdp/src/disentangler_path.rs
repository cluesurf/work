//! `SU(2)`-invariant finite-range local unitary disentangler homotopy (`L = 8` PBC singlet
//! sector) and exact Lanczos Haldane path map (`L = 6, 8, 10` PBC and `L = 8` open).

use nalgebra::{DMatrix, DVector};
use serde::Serialize;

use crate::fusion::{build_chain_sz0, eigh_matrix, lanczos_lowest_k, operator_norm, sz0_indices, FusionBasis};

fn exp_skew(a: &DMatrix<f64>) -> DMatrix<f64> {
    let n = a.nrows();
    let nrm = operator_norm(a);
    let s = if nrm > 0.25 {
        ((nrm / 0.25).log2().ceil() as u32).max(1)
    } else {
        0
    };
    let scale = 2.0f64.powi(-(s as i32));
    let a_s = a * scale;
    let mut res = DMatrix::<f64>::identity(n, n);
    let mut term = DMatrix::<f64>::identity(n, n);
    for k in 1..=14 {
        term = (&term * &a_s) / (k as f64);
        res += &term;
    }
    for _ in 0..s {
        res = &res * &res;
    }
    res
}

#[derive(Debug, Clone, Serialize)]
pub struct DisentanglerPathRow {
    pub lambda: f64,
    pub chain_l: usize,
    pub raw_aklt_energy_density: f64,
    pub exact_gs_energy_density: f64,
    pub raw_energy_excess: f64,
    pub raw_aklt_variance_per_site: f64,
    pub raw_overlap_sq: f64,
    pub param1_range3_energy_excess: f64,
    pub param1_range3_variance_per_site: f64,
    pub param1_range3_overlap_sq: f64,
    pub param4_range4_energy_excess: f64,
    pub param4_range4_variance_per_site: f64,
    pub param4_range4_overlap_sq: f64,
    pub variance_reduction_factor: f64,
    pub energy_reduction_factor: f64,
    pub optimal_angles_param4: Vec<f64>,
}

/// Optimizes a translation-invariant, reflection-symmetric, `SU(2)`-invariant finite-range
/// local unitary `U(theta) = exp(sum_{a=1}^4 theta_a G_a)` (range `<= 4`) on `L = 8` PBC.
pub fn run_disentangler_homotopy_map(smoke: bool) -> Vec<DisentanglerPathRow> {
    let l = 8usize;
    let fb = FusionBasis::build(l);
    let j0 = 0usize;
    let d0 = fb.paths[&j0].len();

    let mut swaps = Vec::new();
    for b in 0..(l - 1) {
        swaps.push(fb.bond_op(b, 1.0, -1.0, 1.0)[&j0].clone());
    }
    let mut t_shift = DMatrix::<f64>::identity(d0, d0);
    for b in 0..(l - 1) {
        t_shift = &swaps[b] * t_shift;
    }

    let p2_0 = fb.bond_op(0, 0.0, 0.0, 1.0)[&j0].clone();
    let p0_0 = fb.bond_op(0, 1.0, 0.0, 0.0)[&j0].clone();

    let mut p2_ring = vec![p2_0];
    let mut p0_ring = vec![p0_0];
    for _ in 1..l {
        let next2 = &t_shift * p2_ring.last().unwrap() * t_shift.transpose();
        let next0 = &t_shift * p0_ring.last().unwrap() * t_shift.transpose();
        p2_ring.push((&next2 + next2.transpose()) * 0.5);
        p0_ring.push((&next0 + next0.transpose()) * 0.5);
    }

    let mut h_aklt = DMatrix::<f64>::zeros(d0, d0);
    let mut v_sing = DMatrix::<f64>::zeros(d0, d0);
    for r in 0..l {
        h_aklt += &p2_ring[r] * 2.0;
        v_sing -= &p0_ring[r];
    }

    let (aklt_evs, aklt_vecs) = eigh_matrix(&h_aklt);
    assert!(aklt_evs[0].abs() < 1e-11 && aklt_evs[1] > 0.5);
    let psi_aklt = aklt_vecs.column(0).into_owned();

    let sym_comm = |a: &DMatrix<f64>, b: &DMatrix<f64>| -> DMatrix<f64> {
        let c = a * b - b * a;
        (&c - c.transpose()) * 0.5
    };
    let anticomm = |a: &DMatrix<f64>, b: &DMatrix<f64>| -> DMatrix<f64> {
        let c = a * b + b * a;
        (&c + c.transpose()) * 0.5
    };

    let mut g1 = DMatrix::<f64>::zeros(d0, d0);
    let mut g2 = DMatrix::<f64>::zeros(d0, d0);
    let mut g3 = DMatrix::<f64>::zeros(d0, d0);
    let mut g4 = DMatrix::<f64>::zeros(d0, d0);
    for r in 0..l {
        let r1 = (r + 1) % l;
        let r2 = (r + 2) % l;
        let p2a = &p2_ring[r];
        let p2b = &p2_ring[r1];
        let p2c = &p2_ring[r2];
        let p0a = &p0_ring[r];
        let p0b = &p0_ring[r1];
        let p0c = &p0_ring[r2];

        g1 += sym_comm(p2a, p0b) + sym_comm(p2b, p0a);
        g2 += sym_comm(&anticomm(p2a, p0b), p2b) + sym_comm(&anticomm(p2b, p0a), p2a);
        g3 += sym_comm(p2a, &anticomm(p0b, p2c)) + sym_comm(p2c, &anticomm(p0b, p2a));
        g4 += sym_comm(p2a, &anticomm(p2b, p0c)) + sym_comm(p2c, &anticomm(p2b, p0a));
    }
    g1 /= l as f64;
    g2 /= l as f64;
    g3 /= l as f64;
    g4 /= l as f64;
    let gens = [g1, g2, g3, g4];

    let lambdas: &[f64] = if smoke {
        &[0.10, 0.50, 1.00]
    } else {
        &[0.01, 0.05, 0.10, 0.25, 0.50, 0.75, 1.00]
    };

    let mut rows = Vec::new();
    for &lam in lambdas {
        let h_lam = &h_aklt + &v_sing * lam;
        let (evs, vecs) = eigh_matrix(&h_lam);
        let e0_exact = evs[0];
        let psi0 = vecs.column(0).into_owned();

        let eval_state = |psi: &DVector<f64>| -> (f64, f64, f64) {
            let hpsi = &h_lam * psi;
            let e = psi.dot(&hpsi);
            let e2 = hpsi.dot(&hpsi);
            let var = (e2 - e * e).max(0.0) / (l as f64);
            let ov2 = psi.dot(&psi0).powi(2);
            ((e - e0_exact) / (l as f64), var, ov2)
        };

        let raw_e = psi_aklt.dot(&(&h_lam * &psi_aklt)) / (l as f64);
        let (raw_ex, raw_var, raw_ov2) = eval_state(&psi_aklt);

        let mut best_th0 = 0.0f64;
        let mut best_e1 = f64::INFINITY;
        let mut step = 0.5f64;
        for _ in 0..30 {
            let mut improved = false;
            for &dir in &[-1.0f64, 1.0] {
                let cand = best_th0 + dir * step;
                let u = exp_skew(&(&gens[0] * cand));
                let psi = &u * &psi_aklt;
                let e = psi.dot(&(&h_lam * &psi));
                if e < best_e1 {
                    best_e1 = e;
                    best_th0 = cand;
                    improved = true;
                }
            }
            if !improved {
                step *= 0.5;
            }
        }
        let psi_d1 = exp_skew(&(&gens[0] * best_th0)) * &psi_aklt;
        let (d1_ex, d1_var, d1_ov2) = eval_state(&psi_d1);

        let mut th = vec![best_th0, 0.0, 0.0, 0.0];
        let eval_th = |t: &[f64]| -> (f64, DVector<f64>) {
            let mut gen = DMatrix::<f64>::zeros(d0, d0);
            for k in 0..4 {
                if t[k] != 0.0 {
                    gen += &gens[k] * t[k];
                }
            }
            let u = exp_skew(&gen);
            let psi = &u * &psi_aklt;
            let e = psi.dot(&(&h_lam * &psi));
            (e, psi)
        };
        let (mut cur_e, _) = eval_th(&th);
        let mut delta = 0.25f64;
        for _round in 0..35 {
            let mut improved = false;
            for k in 0..4 {
                for &dir in &[-1.0f64, 1.0] {
                    let mut cand = th.clone();
                    cand[k] += dir * delta;
                    let (ec, _) = eval_th(&cand);
                    if ec < cur_e - 1e-13 {
                        cur_e = ec;
                        th = cand;
                        improved = true;
                    }
                }
            }
            if !improved {
                delta *= 0.5;
                if delta < 1e-7 {
                    break;
                }
            }
        }
        let (_, psi_d2) = eval_th(&th);
        let (d2_ex, d2_var, d2_ov2) = eval_state(&psi_d2);

        rows.push(DisentanglerPathRow {
            lambda: lam,
            chain_l: l,
            raw_aklt_energy_density: raw_e,
            exact_gs_energy_density: e0_exact / (l as f64),
            raw_energy_excess: raw_ex,
            raw_aklt_variance_per_site: raw_var,
            raw_overlap_sq: raw_ov2,
            param1_range3_energy_excess: d1_ex,
            param1_range3_variance_per_site: d1_var,
            param1_range3_overlap_sq: d1_ov2,
            param4_range4_energy_excess: d2_ex,
            param4_range4_variance_per_site: d2_var,
            param4_range4_overlap_sq: d2_ov2,
            variance_reduction_factor: if d2_var > 0.0 { raw_var / d2_var } else { 0.0 },
            energy_reduction_factor: if d2_ex > 0.0 { raw_ex / d2_ex } else { 0.0 },
            optimal_angles_param4: th,
        });
    }
    rows
}

#[derive(Debug, Clone, Serialize)]
pub struct HaldanePathRow {
    pub lambda: f64,
    pub e0_l6_pbc: f64,
    pub gap_l6_pbc: f64,
    pub e0_l8_pbc: f64,
    pub gap_l8_pbc: f64,
    pub e0_l10_pbc: f64,
    pub gap_l10_pbc: f64,
    pub open_l8_edge_split: f64,
    pub open_l8_bulk_gap: f64,
    pub corr_r1_l10: f64,
    pub corr_r2_l10: f64,
    pub corr_r3_l10: f64,
    pub corr_r4_l10: f64,
    pub corr_r5_l10: f64,
    pub xi_est_l10: f64,
}

fn sz_sz_corr(l: usize, r: usize, idx: &[usize], psi: &[f64]) -> f64 {
    let mut pow3 = vec![1usize; l + 1];
    for k in 1..=l {
        pow3[k] = pow3[k - 1] * 3;
    }
    let mut acc = 0.0f64;
    for (pos, &st) in idx.iter().enumerate() {
        let p2 = psi[pos] * psi[pos];
        if p2 == 0.0 {
            continue;
        }
        let s0 = 1i32 - ((st / pow3[l - 1]) % 3) as i32;
        let sr = 1i32 - ((st / pow3[l - 1 - r]) % 3) as i32;
        acc += p2 * ((s0 * sr) as f64);
    }
    acc
}

/// Exact Lanczos `S_z = 0` spectral map along the AKLT-to-Heisenberg path `lambda in [0, 1]`.
pub fn map_haldane_path(lambdas: &[f64]) -> Vec<HaldanePathRow> {
    let idx6 = sz0_indices(6);
    let idx8 = sz0_indices(8);
    let idx10 = sz0_indices(10);

    let mut rows = Vec::new();
    for &lam in lambdas {
        let h6 = build_chain_sz0(6, true, lam, &idx6);
        let (e6, _) = lanczos_lowest_k(&h6, 90, 4);

        let h8 = build_chain_sz0(8, true, lam, &idx8);
        let (e8, _) = lanczos_lowest_k(&h8, 100, 4);

        let h8_open = build_chain_sz0(8, false, lam, &idx8);
        let (e8_o, _) = lanczos_lowest_k(&h8_open, 100, 5);

        let h10 = build_chain_sz0(10, true, lam, &idx10);
        let (e10, v10) = lanczos_lowest_k(&h10, 120, 4);

        let c1 = sz_sz_corr(10, 1, &idx10, &v10[0]);
        let c2 = sz_sz_corr(10, 2, &idx10, &v10[0]);
        let c3 = sz_sz_corr(10, 3, &idx10, &v10[0]);
        let c4 = sz_sz_corr(10, 4, &idx10, &v10[0]);
        let c5 = sz_sz_corr(10, 5, &idx10, &v10[0]);
        let xi_est = if c2.abs() > 1e-12 && c4.abs() > 1e-12 && c2.abs() > c4.abs() {
            2.0 / (c2.abs() / c4.abs()).ln()
        } else {
            0.0
        };

        rows.push(HaldanePathRow {
            lambda: lam,
            e0_l6_pbc: e6[0] / 6.0,
            gap_l6_pbc: e6[1] - e6[0],
            e0_l8_pbc: e8[0] / 8.0,
            gap_l8_pbc: e8[1] - e8[0],
            e0_l10_pbc: e10[0] / 10.0,
            gap_l10_pbc: e10[1] - e10[0],
            open_l8_edge_split: e8_o[1] - e8_o[0],
            open_l8_bulk_gap: e8_o[2] - e8_o[0],
            corr_r1_l10: c1,
            corr_r2_l10: c2,
            corr_r3_l10: c3,
            corr_r4_l10: c4,
            corr_r5_l10: c5,
            xi_est_l10: xi_est,
        });
    }
    rows
}
