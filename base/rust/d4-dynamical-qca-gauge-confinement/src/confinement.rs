#![forbid(unsafe_code)]
#![deny(warnings)]

//! `U(1)` spin-1 `D_4` triangular-strip multi-plaquette spectral gaps (`N_p = 1..4`),
//! static-quark potential `V(L)` and Euclidean Wilson-loop area law `W(L, T)` vs
//! weak-coupling negative control, and `L = 3` full 162-state Gauss-law check plus
//! exact 5-state equilibrium and real-time quench string-breaking crossover.

use serde::Serialize;

use crate::algebra::{inner_prod, Mat, C};

#[derive(Debug, Clone, Serialize)]
pub struct TriangularStripGapRow {
    pub g2: f64,
    pub kappa: f64,
    pub n_plaquettes: usize,
    pub gauge_invariant_dim: usize,
    pub spectral_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct WilsonLoopLengthRow {
    pub length: usize,
    pub static_potential_v: f64,
    pub v_over_l: f64,
    pub wilson_t2: f64,
    pub eff_sigma_t2: f64,
    pub wilson_t4: f64,
    pub eff_sigma_t4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct WilsonRegimeAudit {
    pub label: String,
    pub g2: f64,
    pub kappa: f64,
    pub vacuum_gap: f64,
    pub linear_slope_sigma_fit: f64,
    pub lengths: Vec<WilsonLoopLengthRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StringBreakingRow {
    pub mass: f64,
    pub ratio_2m_over_sigma_l: f64,
    pub gs_e_mid: f64,
    pub gs_n_pair: f64,
    pub spectral_gap: f64,
    pub quench_min_e_mid: f64,
    pub quench_max_n_pair: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ConfinementAudit {
    pub triangular_strip_gaps: Vec<TriangularStripGapRow>,
    pub wilson_regimes: Vec<WilsonRegimeAudit>,
    pub string_breaking_full_dim: usize,
    pub string_breaking_gi_dim: usize,
    pub string_breaking_full_unitarity_err: f64,
    pub string_breaking_full_max_gauss_comm_frob: f64,
    pub string_breaking_crossover: Vec<StringBreakingRow>,
}

pub fn run_confinement_audit() -> ConfinementAudit {
    let triangular_strip_gaps = run_triangular_strip_gaps();
    let wilson_regimes = run_wilson_loop_area_law();
    let (full_unitarity_err, full_max_gauss_comm_frob) = verify_l3_full_162_gauss_law();
    let (gi_dim, crossover) = run_l3_string_breaking_crossover();

    ConfinementAudit {
        triangular_strip_gaps,
        wilson_regimes,
        string_breaking_full_dim: 162,
        string_breaking_gi_dim: gi_dim,
        string_breaking_full_unitarity_err: full_unitarity_err,
        string_breaking_full_max_gauss_comm_frob: full_max_gauss_comm_frob,
        string_breaking_crossover: crossover,
    }
}

fn run_triangular_strip_gaps() -> Vec<TriangularStripGapRow> {
    let mut rows = Vec::new();
    let kappa = 0.5f64;
    for &g2 in &[4.0, 2.0, 0.2] {
        for np in 1..=4 {
            let mut states: Vec<Vec<i32>> = Vec::new();
            let total = 3usize.pow(np as u32);
            for code in 0..total {
                let mut m = vec![0i32; np];
                let mut x = code;
                for mp in &mut m {
                    *mp = (x % 3) as i32 - 1;
                    x /= 3;
                }
                let mut ok = true;
                for p in 1..np {
                    if (m[p] - m[p - 1]).abs() > 1 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    states.push(m);
                }
            }
            let ns = states.len();
            let mut h = Mat::zeros(ns);
            let tri_amp = -0.5 * kappa * 2.0f64.sqrt().powi(3);
            for i in 0..ns {
                let m = &states[i];
                let mut e2_sum = (m[0] * m[0] + m[np - 1] * m[np - 1]) as f64;
                for &mp in m {
                    e2_sum += (mp * mp) as f64;
                }
                for p in 1..np {
                    let d = m[p] - m[p - 1];
                    e2_sum += (d * d) as f64;
                }
                h.set(i, i, C::new(0.5 * g2 * e2_sum, 0.0));
                for p in 0..np {
                    for &delta in &[-1, 1] {
                        let mut m2 = m.clone();
                        m2[p] += delta;
                        if let Some(j) = states.iter().position(|s| s == &m2) {
                            h.add_at(i, j, C::new(tri_amp, 0.0));
                        }
                    }
                }
            }
            let evals = h.hermitian_eigenvalues();
            rows.push(TriangularStripGapRow {
                g2,
                kappa,
                n_plaquettes: np,
                gauge_invariant_dim: ns,
                spectral_gap: evals[1] - evals[0],
            });
        }
    }
    rows
}

fn run_wilson_loop_area_law() -> Vec<WilsonRegimeAudit> {
    let configs = [
        ("confined_strong", 4.0, 0.4),
        ("intermediate", 2.0, 0.5),
        ("weak_coupling_neg_control", 0.1, 1.0),
    ];
    let mut regimes = Vec::with_capacity(configs.len());

    for &(label, g2, kappa) in &configs {
        let sq_amp = -2.0 * kappa;
        let build_sector = |l_sep: usize| -> (Vec<[i32; 4]>, Mat) {
            let mut states = Vec::new();
            for code in 0..81 {
                let mut m = [0i32; 4];
                let mut x = code;
                for mp in &mut m {
                    *mp = (x % 3) - 1;
                    x /= 3;
                }
                let mut ok = true;
                for (p, &mp) in m.iter().enumerate() {
                    if ((if p < l_sep { 1 } else { 0 }) + mp).abs() > 1 {
                        ok = false;
                    }
                }
                for r in 1..4 {
                    if (m[r - 1] - m[r]).abs() > 1 {
                        ok = false;
                    }
                }
                if ok {
                    states.push(m);
                }
            }
            let ns = states.len();
            let mut h = Mat::zeros(ns);
            for (i, &m) in states.iter().enumerate() {
                let mut e2 = (m[0] * m[0] + m[3] * m[3]) as f64;
                for (p, &mp) in m.iter().enumerate() {
                    let et = (if p < l_sep { 1 } else { 0 }) + mp;
                    e2 += (et * et + mp * mp) as f64;
                }
                for r in 1..4 {
                    let d = m[r - 1] - m[r];
                    e2 += (d * d) as f64;
                }
                h.set(i, i, C::new(0.5 * g2 * e2, 0.0));
                for p in 0..4 {
                    for &delta in &[-1, 1] {
                        let mut m2 = m;
                        m2[p] += delta;
                        if let Some(j) = states.iter().position(|&s| s == m2) {
                            h.add_at(i, j, C::new(sq_amp, 0.0));
                        }
                    }
                }
            }
            (states, h)
        };

        let (st0, h0) = build_sector(0);
        let (ev0, vec0) = h0.real_sym_eig();
        let e_vac = ev0[0];
        let vacuum_gap = ev0[1] - ev0[0];
        let gs0 = &vec0[0];

        let mut lengths = Vec::with_capacity(4);
        for l in 1..=4 {
            let (stl, hl) = build_sector(l);
            let (evl, vecl) = hl.real_sym_eig();
            let mut phi_l = vec![0.0f64; stl.len()];
            for (i0, &m) in st0.iter().enumerate() {
                if let Some(il) = stl.iter().position(|&s| s == m) {
                    phi_l[il] = gs0[i0];
                }
            }
            let w_of_t = |t: f64| -> f64 {
                let mut sum = 0.0;
                for k in 0..stl.len() {
                    let ov: f64 = phi_l.iter().zip(vecl[k].iter()).map(|(a, b)| a * b).sum();
                    sum += ov * ov * (-t * (evl[k] - e_vac)).exp();
                }
                sum
            };
            let wilson_t2 = w_of_t(2.0);
            let wilson_t4 = w_of_t(4.0);
            let static_potential_v = evl[0] - e_vac;
            lengths.push(WilsonLoopLengthRow {
                length: l,
                static_potential_v,
                v_over_l: static_potential_v / (l as f64),
                wilson_t2,
                eff_sigma_t2: -wilson_t2.ln() / (l as f64 * 2.0),
                wilson_t4,
                eff_sigma_t4: -wilson_t4.ln() / (l as f64 * 4.0),
            });
        }

        let linear_slope_sigma_fit =
            (lengths[3].static_potential_v - lengths[0].static_potential_v) / 3.0;
        regimes.push(WilsonRegimeAudit {
            label: label.to_string(),
            g2,
            kappa,
            vacuum_gap,
            linear_slope_sigma_fit,
            lengths,
        });
    }

    regimes
}

fn verify_l3_full_162_gauss_law() -> (f64, f64) {
    let nf2_states: [usize; 6] = [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100];
    let dim_sb = 162usize;
    let sb_idx = |fi: usize, e0: usize, e1: usize, e2: usize| fi * 27 + e0 * 9 + e1 * 3 + e2;
    let q_ext = [1i32, 0, 0, -1];
    let mut g_sb: Vec<Mat> = (0..4).map(|_| Mat::zeros(dim_sb)).collect();
    let mut h_el_sb = Mat::zeros(dim_sb);
    let mut h_mass_sb = Mat::zeros(dim_sb);

    for (fi, &mask) in nf2_states.iter().enumerate() {
        let n = [
            mask & 1,
            (mask >> 1) & 1,
            (mask >> 2) & 1,
            (mask >> 3) & 1,
        ];
        let q_dyn = [n[0] as i32 - 1, n[1] as i32, n[2] as i32 - 1, n[3] as i32];
        let q_tot = [
            q_ext[0] + q_dyn[0],
            q_ext[1] + q_dyn[1],
            q_ext[2] + q_dyn[2],
            q_ext[3] + q_dyn[3],
        ];
        let n_exc = ((1 - n[0]) + n[1] + (1 - n[2]) + n[3]) as f64;
        for e0 in 0..3 {
            for e1 in 0..3 {
                for e2 in 0..3 {
                    let s = sb_idx(fi, e0, e1, e2);
                    let ev = [e0 as i32 - 1, e1 as i32 - 1, e2 as i32 - 1];
                    g_sb[0].set(s, s, C::new((ev[0] - q_tot[0]) as f64, 0.0));
                    g_sb[1].set(s, s, C::new((ev[1] - ev[0] - q_tot[1]) as f64, 0.0));
                    g_sb[2].set(s, s, C::new((ev[2] - ev[1] - q_tot[2]) as f64, 0.0));
                    g_sb[3].set(s, s, C::new((-ev[2] - q_tot[3]) as f64, 0.0));
                    h_el_sb.set(
                        s,
                        s,
                        C::new((ev[0] * ev[0] + ev[1] * ev[1] + ev[2] * ev[2]) as f64, 0.0),
                    );
                    h_mass_sb.set(s, s, C::new(n_exc, 0.0));
                }
            }
        }
    }

    let build_edge_hop = |edge: usize| -> Mat {
        let mut h = Mat::zeros(dim_sb);
        let amp = 2.0f64.sqrt();
        for (fi, &mask) in nf2_states.iter().enumerate() {
            let nv = (mask >> edge) & 1;
            let nv1 = (mask >> (edge + 1)) & 1;
            if nv == 0 && nv1 == 1 {
                let mask2 = mask ^ (1 << edge) ^ (1 << (edge + 1));
                let fi2 = nf2_states
                    .iter()
                    .position(|&m| m == mask2)
                    .expect("fermion number conserved");
                for e0 in 0..3 {
                    for e1 in 0..3 {
                        for e2 in 0..3 {
                            let mut es = [e0, e1, e2];
                            if es[edge] + 1 < 3 {
                                let s_from = sb_idx(fi, es[0], es[1], es[2]);
                                es[edge] += 1;
                                let s_to = sb_idx(fi2, es[0], es[1], es[2]);
                                h.set(s_to, s_from, C::new(amp, 0.0));
                                h.set(s_from, s_to, C::new(amp, 0.0));
                            }
                        }
                    }
                }
            }
        }
        h
    };

    let h_hop_even = build_edge_hop(0).add(&build_edge_hop(2));
    let h_hop_odd = build_edge_hop(1);
    let dt = 0.25f64;
    let g2 = 2.0f64;
    let j_hop = 0.6f64;
    let m = 1.5f64;

    let u_dyn = h_hop_odd
        .scale(C::new(0.0, -dt * j_hop))
        .expm()
        .mul(&h_hop_even.scale(C::new(0.0, -dt * j_hop)).expm())
        .mul(&h_mass_sb.scale(C::new(0.0, -dt * m)).expm())
        .mul(&h_el_sb.scale(C::new(0.0, -dt * 0.5 * g2)).expm());

    let unitarity_err = u_dyn.dag().mul(&u_dyn).sub(&Mat::eye(dim_sb)).frob_norm();
    let mut max_g = 0.0f64;
    for g in &g_sb {
        max_g = max_g.max(u_dyn.comm(g).frob_norm());
    }
    (unitarity_err, max_g)
}

fn run_l3_string_breaking_crossover() -> (usize, Vec<StringBreakingRow>) {
    let nf2_states: [usize; 6] = [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100];
    let q_ext = [1i32, 0, 0, -1];
    let mut basis: Vec<(usize, usize, usize, usize)> = Vec::new();
    for (fi, &mask) in nf2_states.iter().enumerate() {
        let n = [
            mask & 1,
            (mask >> 1) & 1,
            (mask >> 2) & 1,
            (mask >> 3) & 1,
        ];
        let q = [
            q_ext[0] + n[0] as i32 - 1,
            q_ext[1] + n[1] as i32,
            q_ext[2] + n[2] as i32 - 1,
            q_ext[3] + n[3] as i32,
        ];
        let e0 = q[0];
        let e1 = e0 + q[1];
        let e2 = e1 + q[2];
        assert_eq!(e2 + q[3], 0);
        if e0.abs() <= 1 && e1.abs() <= 1 && e2.abs() <= 1 {
            basis.push((fi, (e0 + 1) as usize, (e1 + 1) as usize, (e2 + 1) as usize));
        }
    }
    let ns = basis.len();
    let mut h_el = Mat::zeros(ns);
    let mut h_mass = Mat::zeros(ns);
    let mut h_hop_even = Mat::zeros(ns);
    let mut h_hop_odd = Mat::zeros(ns);
    let mut e_mid_op = Mat::zeros(ns);
    let mut n_pair_op = Mat::zeros(ns);
    let amp = 2.0f64.sqrt();

    for (i, &(fi, e0, e1, e2)) in basis.iter().enumerate() {
        let mask = nf2_states[fi];
        let n = [
            mask & 1,
            (mask >> 1) & 1,
            (mask >> 2) & 1,
            (mask >> 3) & 1,
        ];
        let ev = [e0 as i32 - 1, e1 as i32 - 1, e2 as i32 - 1];
        let n_exc = ((1 - n[0]) + n[1] + (1 - n[2]) + n[3]) as f64;
        h_el.set(
            i,
            i,
            C::new((ev[0] * ev[0] + ev[1] * ev[1] + ev[2] * ev[2]) as f64, 0.0),
        );
        h_mass.set(i, i, C::new(n_exc, 0.0));
        e_mid_op.set(i, i, C::new(ev[1] as f64, 0.0));
        n_pair_op.set(i, i, C::new(0.5 * n_exc, 0.0));

        for edge in 0..3 {
            let nv = (mask >> edge) & 1;
            let nv1 = (mask >> (edge + 1)) & 1;
            if nv == 0 && nv1 == 1 {
                let mask2 = mask ^ (1 << edge) ^ (1 << (edge + 1));
                let fi2 = nf2_states.iter().position(|&m| m == mask2).unwrap();
                let mut es = [e0, e1, e2];
                if es[edge] + 1 < 3 {
                    es[edge] += 1;
                    if let Some(j) = basis
                        .iter()
                        .position(|&b| b == (fi2, es[0], es[1], es[2]))
                    {
                        if edge % 2 == 0 {
                            h_hop_even.add_at(j, i, C::new(amp, 0.0));
                            h_hop_even.add_at(i, j, C::new(amp, 0.0));
                        } else {
                            h_hop_odd.add_at(j, i, C::new(amp, 0.0));
                            h_hop_odd.add_at(i, j, C::new(amp, 0.0));
                        }
                    }
                }
            }
        }
    }

    let idx_string = basis
        .iter()
        .position(|&b| b == (1, 2, 2, 2))
        .expect("unbroken string state present");
    let g2 = 2.0f64;
    let sigma_l = 3.0f64;
    let j_hop = 0.5f64;
    let dt = 0.2f64;
    let masses = [3.0, 2.0, 1.6, 1.5, 1.4, 1.0, 0.3];
    let mut rows = Vec::with_capacity(masses.len());

    for &mass in &masses {
        let h_tot = h_el
            .scale(C::new(0.5 * g2, 0.0))
            .add(&h_mass.scale(C::new(mass, 0.0)))
            .add(&h_hop_even.scale(C::new(j_hop, 0.0)))
            .add(&h_hop_odd.scale(C::new(j_hop, 0.0)));
        let (evals, evecs) = h_tot.real_sym_eig();
        let gs: Vec<C> = evecs[0].iter().map(|&x| C::new(x, 0.0)).collect();
        let gs_e_mid = inner_prod(&gs, &e_mid_op.mul_vec(&gs)).re;
        let gs_n_pair = inner_prod(&gs, &n_pair_op.mul_vec(&gs)).re;

        let u_dyn = h_hop_odd
            .scale(C::new(0.0, -dt * j_hop))
            .expm()
            .mul(&h_hop_even.scale(C::new(0.0, -dt * j_hop)).expm())
            .mul(&h_mass.scale(C::new(0.0, -dt * mass)).expm())
            .mul(&h_el.scale(C::new(0.0, -dt * 0.5 * g2)).expm());
        let mut psi = vec![C::ZERO; ns];
        psi[idx_string] = C::ONE;
        let mut quench_min_e_mid = f64::INFINITY;
        let mut quench_max_n_pair = 0.0f64;
        for _ in 0..80 {
            psi = u_dyn.mul_vec(&psi);
            quench_min_e_mid = quench_min_e_mid.min(inner_prod(&psi, &e_mid_op.mul_vec(&psi)).re);
            quench_max_n_pair =
                quench_max_n_pair.max(inner_prod(&psi, &n_pair_op.mul_vec(&psi)).re);
        }

        rows.push(StringBreakingRow {
            mass,
            ratio_2m_over_sigma_l: (2.0 * mass) / sigma_l,
            gs_e_mid,
            gs_n_pair,
            spectral_gap: evals[1] - evals[0],
            quench_min_e_mid,
            quench_max_n_pair,
        });
    }

    (ns, rows)
}
