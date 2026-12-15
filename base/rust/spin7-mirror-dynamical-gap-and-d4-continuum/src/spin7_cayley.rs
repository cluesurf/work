//! Exact `Spin(7)` Cayley 4-fermion interaction on the 16-dimensional Fock space of 4 complex
//! (8 Majorana) mirror zero modes, `'t Hooft` 4-fermion saturation, `SU(4)` and `spin(7)` symmetry
//! audit, `Q = 2` tensor lifting, and `N_d = 1, 2, 3, 4` antiunitary / parity obstruction verification.

use serde::Serialize;

use crate::linalg::{hermitian_eig_jacobi, mat_comm_norm, mat_mul_sq, vec_dot, vec_norm, C64};

#[inline]
pub fn apply_majorana(a: usize, state: usize) -> (usize, C64) {
    let q = a >> 1;
    let mask = (1usize << q) - 1;
    let parity = (state & mask).count_ones() & 1;
    let sign = if parity == 0 { 1.0 } else { -1.0 };
    let next_state = state ^ (1usize << q);
    if (a & 1) == 0 {
        (next_state, C64::new(sign, 0.0))
    } else if ((state >> q) & 1) == 0 {
        (next_state, C64::new(0.0, sign))
    } else {
        (next_state, C64::new(0.0, -sign))
    }
}

#[inline]
pub fn apply_majorana_product(ops: &[usize], state: usize) -> (usize, C64) {
    let mut cur = state;
    let mut coeff = C64::ONE;
    for &a in ops.iter().rev() {
        let (ns, c) = apply_majorana(a, cur);
        cur = ns;
        coeff = c.mul(coeff);
    }
    (cur, coeff)
}

pub fn build_majorana_operator_dense(n_modes: usize, terms: &[(C64, Vec<usize>)]) -> Vec<C64> {
    let dim = 1usize << n_modes;
    let mut mat = vec![C64::ZERO; dim * dim];
    for (c0, ops) in terms {
        for st in 0..dim {
            let (ns, c) = apply_majorana_product(ops, st);
            mat[ns * dim + st] = mat[ns * dim + st].add(c0.mul(c));
        }
    }
    mat
}

/// The 14 signed weight-4 codewords of the extended Hamming `[8, 4, 4]` code generating the
/// `Spin(7)`-invariant Cayley 4-form stabilizer group fixing `(|0000> + |1111>) / sqrt(2)`.
pub fn cayley_hamming_quads() -> Vec<([usize; 4], f64)> {
    vec![
        ([0, 1, 2, 3], -1.0),
        ([0, 1, 4, 5], -1.0),
        ([0, 1, 6, 7], -1.0),
        ([2, 3, 4, 5], -1.0),
        ([2, 3, 6, 7], -1.0),
        ([4, 5, 6, 7], -1.0),
        ([0, 2, 4, 6], 1.0),
        ([1, 3, 5, 7], 1.0),
        ([0, 2, 5, 7], -1.0),
        ([0, 3, 4, 7], -1.0),
        ([0, 3, 5, 6], -1.0),
        ([1, 2, 4, 7], -1.0),
        ([1, 2, 5, 6], -1.0),
        ([1, 3, 4, 6], -1.0),
    ]
}

#[derive(Debug, Clone, Serialize)]
pub struct DoubletObstructionRow {
    pub doublet_count: usize,
    pub majorana_count: usize,
    pub hilbert_dimension: usize,
    pub time_reversal_squared: f64,
    pub parity_conjugation_sign: f64,
    pub max_majorana_conjugation_error: f64,
    pub generic_quartic_ground_degeneracy: usize,
    pub symmetry_obstructed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7CayleyReport {
    pub single_site_eigenvalues: Vec<f64>,
    pub ground_energy: f64,
    pub fermionic_gap_delta1: f64,
    pub bosonic_gap_delta2: f64,
    pub multiplicity_ground: usize,
    pub multiplicity_8s: usize,
    pub multiplicity_7: usize,
    pub ground_amplitude_0000: f64,
    pub ground_amplitude_1111: f64,
    pub max_bilinear_expectation_28: f64,
    pub t_hooft_condensate_real: f64,
    pub t_hooft_condensate_imag: f64,
    pub max_su4_commutator_norm_15: f64,
    pub max_su4_singlet_norm_15: f64,
    pub hypercharge_commutator_norm: f64,
    pub hypercharge_singlet_norm: f64,
    pub spin7_symmetry_lie_dimension: usize,
    pub q2_tensor_ground_energy: f64,
    pub q2_tensor_gap_delta1: f64,
    pub q2_tensor_ground_degeneracy: usize,
    pub doublet_obstruction_rows: Vec<DoubletObstructionRow>,
}

pub fn run_spin7_cayley_audit() -> Spin7CayleyReport {
    let quads = cayley_hamming_quads();
    let v_terms: Vec<(C64, Vec<usize>)> = quads
        .iter()
        .map(|&(q, s)| (C64::new(-s, 0.0), q.to_vec()))
        .collect();
    let h_cayley = build_majorana_operator_dense(4, &v_terms);
    let (evals1, evecs1) = hermitian_eig_jacobi(16, &h_cayley);

    let mut gs = evecs1[0].clone();
    // Fix global phase so |0000> amplitude is real positive.
    if gs[0].norm() > 1e-12 {
        let phase = C64::new(gs[0].re / gs[0].norm(), -gs[0].im / gs[0].norm());
        for z in &mut gs {
            *z = z.mul(phase);
        }
    }

    let mult_gs = evals1.iter().filter(|&&e| (e + 14.0).abs() < 1e-10).count();
    let mult_8s = evals1.iter().filter(|&&e| e.abs() < 1e-10).count();
    let mult_7 = evals1.iter().filter(|&&e| (e - 2.0).abs() < 1e-10).count();

    let mut max_bilin = 0.0f64;
    let mut bilins = Vec::with_capacity(28);
    for a in 0..8 {
        for b in (a + 1)..8 {
            let op = build_majorana_operator_dense(4, &[(C64::I, vec![a, b])]);
            let mut w = vec![C64::ZERO; 16];
            for r in 0..16 {
                for c in 0..16 {
                    w[r] = w[r].add(op[r * 16 + c].mul(gs[c]));
                }
            }
            let ev = vec_dot(&gs, &w).norm();
            if ev > max_bilin {
                max_bilin = ev;
            }
            bilins.push(op);
        }
    }

    let build_c = |q: usize| -> Vec<C64> {
        build_majorana_operator_dense(
            4,
            &[
                (C64::new(0.5, 0.0), vec![2 * q]),
                (C64::new(0.0, 0.5), vec![2 * q + 1]),
            ],
        )
    };
    let build_cdag = |q: usize| -> Vec<C64> {
        build_majorana_operator_dense(
            4,
            &[
                (C64::new(0.5, 0.0), vec![2 * q]),
                (C64::new(0.0, -0.5), vec![2 * q + 1]),
            ],
        )
    };
    let cs = [build_c(0), build_c(1), build_c(2), build_c(3)];
    let cdags = [build_cdag(0), build_cdag(1), build_cdag(2), build_cdag(3)];

    let thooft = mat_mul_sq(16, &mat_mul_sq(16, &cs[0], &cs[1]), &mat_mul_sq(16, &cs[2], &cs[3]));
    let mut th_gs = vec![C64::ZERO; 16];
    for r in 0..16 {
        for c in 0..16 {
            th_gs[r] = th_gs[r].add(thooft[r * 16 + c].mul(gs[c]));
        }
    }
    let th_exp = vec_dot(&gs, &th_gs);

    let mut su4_gens_4x4: Vec<[[C64; 4]; 4]> = Vec::new();
    for j in 0..4 {
        for k in (j + 1)..4 {
            let mut g_re = [[C64::ZERO; 4]; 4];
            g_re[j][k] = C64::ONE;
            g_re[k][j] = C64::ONE;
            su4_gens_4x4.push(g_re);
            let mut g_im = [[C64::ZERO; 4]; 4];
            g_im[j][k] = C64::new(0.0, -1.0);
            g_im[k][j] = C64::I;
            su4_gens_4x4.push(g_im);
        }
    }
    let mut y_mat = [[C64::ZERO; 4]; 4];
    y_mat[0][0] = C64::new(-1.0, 0.0);
    y_mat[1][1] = C64::new(-1.0, 0.0);
    y_mat[2][2] = C64::new(-1.0, 0.0);
    y_mat[3][3] = C64::new(3.0, 0.0);
    su4_gens_4x4.push(y_mat);
    let mut t3_mat = [[C64::ZERO; 4]; 4];
    t3_mat[0][0] = C64::ONE;
    t3_mat[1][1] = C64::new(-1.0, 0.0);
    su4_gens_4x4.push(t3_mat);
    let mut t8_mat = [[C64::ZERO; 4]; 4];
    t8_mat[0][0] = C64::ONE;
    t8_mat[1][1] = C64::ONE;
    t8_mat[2][2] = C64::new(-2.0, 0.0);
    su4_gens_4x4.push(t8_mat);

    let mut max_su4_comm = 0.0f64;
    let mut max_su4_gs = 0.0f64;
    let mut y_comm = 0.0f64;
    let mut y_gs = 0.0f64;
    for (idx, gm) in su4_gens_4x4.iter().enumerate() {
        let mut op = vec![C64::ZERO; 256];
        for j in 0..4 {
            for k in 0..4 {
                if gm[j][k].norm_sqr() > 0.0 {
                    let prod = mat_mul_sq(16, &cdags[j], &cs[k]);
                    for p in 0..256 {
                        op[p] = op[p].add(prod[p].mul(gm[j][k]));
                    }
                }
            }
        }
        let cn = mat_comm_norm(16, &h_cayley, &op);
        if cn > max_su4_comm {
            max_su4_comm = cn;
        }
        let mut w = vec![C64::ZERO; 16];
        for r in 0..16 {
            for c in 0..16 {
                w[r] = w[r].add(op[r * 16 + c].mul(gs[c]));
            }
        }
        let gsn = vec_norm(&w);
        if gsn > max_su4_gs {
            max_su4_gs = gsn;
        }
        if idx == 12 {
            y_comm = cn;
            y_gs = gsn;
        }
    }

    // Nullity of ad_{V_Cayley} on the 28-dimensional so(8) algebra.
    let comms: Vec<Vec<C64>> = bilins
        .iter()
        .map(|b| {
            let ab = mat_mul_sq(16, &h_cayley, b);
            let ba = mat_mul_sq(16, b, &h_cayley);
            ab.iter().zip(ba.iter()).map(|(x, y)| x.sub(*y)).collect()
        })
        .collect();
    let mut gram = vec![C64::ZERO; 28 * 28];
    for i in 0..28 {
        for j in 0..28 {
            gram[i * 28 + j] = vec_dot(&comms[i], &comms[j]);
        }
    }
    let (gevs, _) = hermitian_eig_jacobi(28, &gram);
    let spin7_dim = gevs.iter().filter(|&&x| x.abs() < 1e-10).count();

    // Q = 2 tensor-product verification (dim = 256: two decoupled 8-Majorana zero-mode sets).
    let mut q2_terms = Vec::with_capacity(28);
    for site in 0..2 {
        for &(q, s) in &quads {
            q2_terms.push((
                C64::new(-s, 0.0),
                vec![8 * site + q[0], 8 * site + q[1], 8 * site + q[2], 8 * site + q[3]],
            ));
        }
    }
    let h_q2 = build_majorana_operator_dense(8, &q2_terms);
    let (ev_q2, _) = hermitian_eig_jacobi(256, &h_q2);
    let q2_deg = ev_q2.iter().filter(|&&e| (e - ev_q2[0]).abs() < 1e-10).count();

    // Exact N_d = 1, 2, 3, 4 antiunitary T and parity P_F obstruction audit.
    let mut doublet_rows = Vec::with_capacity(4);
    for n_d in 1usize..=4 {
        let dim = 1usize << n_d;
        let n_m = 2 * n_d;
        let mut pf_coeff = C64::ONE;
        for _ in 0..n_d {
            pf_coeff = pf_coeff.mul(C64::new(0.0, -1.0));
        }
        let pf = build_majorana_operator_dense(n_d, &[(pf_coeff, (0..n_m).collect())]);
        let u_ops: Vec<usize> = if n_d % 2 == 0 {
            (0..n_d).map(|j| 2 * j + 1).collect()
        } else {
            (0..n_d).map(|j| 2 * j).collect()
        };
        let u_mat = build_majorana_operator_dense(n_d, &[(C64::ONE, u_ops)]);
        let u_conj: Vec<C64> = u_mat.iter().map(|z| z.conj()).collect();
        let t_sq = mat_mul_sq(dim, &u_mat, &u_conj);
        let t_sq_sign = t_sq[0].re;
        let pf_conj: Vec<C64> = pf.iter().map(|z| z.conj()).collect();
        let mut u_adj = vec![C64::ZERO; dim * dim];
        for r in 0..dim {
            for c in 0..dim {
                u_adj[c * dim + r] = u_mat[r * dim + c].conj();
            }
        }
        let t_pf_tinv = mat_mul_sq(dim, &mat_mul_sq(dim, &u_mat, &pf_conj), &u_adj);
        let pf_sign = if t_pf_tinv[0].sub(pf[0]).norm() < 1e-12 {
            1.0
        } else if t_pf_tinv[0].add(pf[0]).norm() < 1e-12 {
            -1.0
        } else {
            0.0
        };
        let mut max_tchi_err = 0.0f64;
        for a in 0..n_m {
            let ca = build_majorana_operator_dense(n_d, &[(C64::ONE, vec![a])]);
            let ca_conj: Vec<C64> = ca.iter().map(|z| z.conj()).collect();
            let rhs = mat_mul_sq(dim, &mat_mul_sq(dim, &u_mat, &ca_conj), &u_adj);
            let err: f64 = rhs
                .iter()
                .zip(ca.iter())
                .map(|(x, y)| x.sub(*y).norm_sqr())
                .sum::<f64>()
                .sqrt();
            if err > max_tchi_err {
                max_tchi_err = err;
            }
        }
        let mut h_gen = vec![C64::ZERO; dim * dim];
        if n_m >= 4 {
            let mut idx = 0usize;
            for a in 0..n_m {
                for b in (a + 1)..n_m {
                    for c in (b + 1)..n_m {
                        for d in (c + 1)..n_m {
                            idx += 1;
                            let w = ((idx as f64) * 1.137).sin()
                                + 0.37 * ((idx as f64) * 2.41).cos();
                            let qop = build_majorana_operator_dense(
                                n_d,
                                &[(C64::new(w, 0.0), vec![a, b, c, d])],
                            );
                            for p in 0..(dim * dim) {
                                h_gen[p] = h_gen[p].add(qop[p]);
                            }
                        }
                    }
                }
            }
        }
        let (evs_g, _) = hermitian_eig_jacobi(dim, &h_gen);
        let gs_deg = evs_g.iter().filter(|&&e| (e - evs_g[0]).abs() < 1e-10).count();
        doublet_rows.push(DoubletObstructionRow {
            doublet_count: n_d,
            majorana_count: n_m,
            hilbert_dimension: dim,
            time_reversal_squared: t_sq_sign,
            parity_conjugation_sign: pf_sign,
            max_majorana_conjugation_error: max_tchi_err,
            generic_quartic_ground_degeneracy: gs_deg,
            symmetry_obstructed: gs_deg >= 2,
        });
    }

    Spin7CayleyReport {
        single_site_eigenvalues: evals1.clone(),
        ground_energy: evals1[0],
        fermionic_gap_delta1: evals1[1] - evals1[0],
        bosonic_gap_delta2: evals1[9] - evals1[0],
        multiplicity_ground: mult_gs,
        multiplicity_8s: mult_8s,
        multiplicity_7: mult_7,
        ground_amplitude_0000: gs[0].re,
        ground_amplitude_1111: gs[15].re,
        max_bilinear_expectation_28: max_bilin,
        t_hooft_condensate_real: th_exp.re,
        t_hooft_condensate_imag: th_exp.im,
        max_su4_commutator_norm_15: max_su4_comm,
        max_su4_singlet_norm_15: max_su4_gs,
        hypercharge_commutator_norm: y_comm,
        hypercharge_singlet_norm: y_gs,
        spin7_symmetry_lie_dimension: spin7_dim,
        q2_tensor_ground_energy: ev_q2[0],
        q2_tensor_gap_delta1: ev_q2[1] - ev_q2[0],
        q2_tensor_ground_degeneracy: q2_deg,
        doublet_obstruction_rows: doublet_rows,
    }
}
