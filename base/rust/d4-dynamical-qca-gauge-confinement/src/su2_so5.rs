#![forbid(unsafe_code)]
#![deny(warnings)]

//! Minimal 5-state `SO(5)` `SU(2)` quantum-link algebra derived from half-filled
//! fermionic rishons, odd-plaquette Hermiticity dichotomy on 3-link `D_4` triangles,
//! 125-state `D_4` triangle QL-QCA (unitarity, Gauss law, glueball oscillation,
//! Floquet quasi-energy gap, zone-folding collapse), 3125-state 2-triangle `D_4`
//! diamond gauge-invariant sector, and 80-state dynamical matter-link backreaction.

use std::f64::consts::PI;
use std::ops::{Add, Mul, Sub};

use serde::Serialize;

use crate::algebra::{inner_prod, jacobi_symmetric_vals, Mat, C};

#[derive(Debug, Clone, Serialize)]
pub struct FloquetStepRow {
    pub dt: f64,
    pub unitarity_frob_err: f64,
    pub max_gauss_comm_frob: f64,
    pub floquet_gap_numeric: f64,
    pub floquet_gap_analytic: f64,
    pub floquet_gap_abs_err: f64,
    pub floquet_gap_kappa0_numeric: f64,
    pub floquet_gap_kappa0_analytic: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GlueballStepRow {
    pub step: usize,
    pub tau: f64,
    pub loop_probability: f64,
    pub electric_casimir_expectation: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiamondGapRow {
    pub g2: f64,
    pub kappa: f64,
    pub two_triangle_gap: f64,
    pub single_triangle_gap: f64,
    pub bare_casimir_gap: f64,
    pub eigenvalues: Vec<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BackreactionStepRow {
    pub step: usize,
    pub tau: f64,
    pub link_casimir_expectation: f64,
    pub target_site_occupation: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Su2So5Audit {
    pub link_dim: usize,
    pub link_cov_err_left: f64,
    pub link_cov_err_right: f64,
    pub link_lie_algebra_err: f64,
    pub link_lr_comm_err: f64,
    pub link_casimir_eigenvalues: Vec<f64>,
    pub unphased_real_tri_hermitian_sum_frob: f64,
    pub unphased_real_tri_antihermitian_diff_frob: f64,
    pub unphased_real_square_hermitian_vac_norm: f64,
    pub phased_tri_hermiticity_err_frob: f64,
    pub phased_tri_hermitian_sum_frob: f64,
    pub tri_hilbert_dim: usize,
    pub tri_gauge_invariant_dim: usize,
    pub tri_plaquette_vac_norm: f64,
    pub tri_plaquette_vac_norm_analytic: f64,
    pub tri_loop_electric_casimir: f64,
    pub tri_hamiltonian_gap_g2_2_k_07: f64,
    pub tri_hamiltonian_gap_analytic: f64,
    pub tri_floquet_steps: Vec<FloquetStepRow>,
    pub tri_zone_folding_dt_star: f64,
    pub tri_zone_folding_kappa0_gap: f64,
    pub tri_glueball_peak_loop_prob: f64,
    pub tri_glueball_trajectory: Vec<GlueballStepRow>,
    pub diamond_hilbert_dim: usize,
    pub diamond_gauge_invariant_dim: usize,
    pub diamond_max_gauss_residual: f64,
    pub diamond_basis_casimirs: Vec<f64>,
    pub diamond_gaps: Vec<DiamondGapRow>,
    pub matter_hilbert_dim: usize,
    pub matter_unitarity_frob_err: f64,
    pub matter_max_gauss_comm_frob: f64,
    pub matter_bare_hopping_neg_control_frob: f64,
    pub matter_init_gauss_residual: f64,
    pub matter_peak_link_casimir: f64,
    pub matter_peak_target_occupation: f64,
    pub matter_trajectory: Vec<BackreactionStepRow>,
}

fn pauli_half() -> [[[C; 2]; 2]; 3] {
    let mut t = [[[C::ZERO; 2]; 2]; 3];
    t[0][0][1] = C::new(0.5, 0.0);
    t[0][1][0] = C::new(0.5, 0.0);
    t[1][0][1] = C::new(0.0, -0.5);
    t[1][1][0] = C::new(0.0, 0.5);
    t[2][0][0] = C::new(0.5, 0.0);
    t[2][1][1] = C::new(-0.5, 0.0);
    t
}

fn fock_annih_4modes(p: usize) -> Mat {
    let mut m = Mat::zeros(16);
    for s in 0..16usize {
        if (s >> p) & 1 == 1 {
            let lower: usize = s & ((1usize << p) - 1);
            let sign = if lower.count_ones().is_multiple_of(2) {
                1.0
            } else {
                -1.0
            };
            m.set(s ^ (1 << p), s, C::new(sign, 0.0));
        }
    }
    m
}

struct So5LinkOps {
    l: [Mat; 3],
    r: [Mat; 3],
    u_phased: [[Mat; 2]; 2],
    u_real: [[Mat; 2]; 2],
    e2: Mat,
}

fn build_so5_link_ops() -> So5LinkOps {
    let masks: [usize; 6] = [0b0011, 0b1100, 0b0101, 0b1001, 0b0110, 0b1010];
    let c = [
        fock_annih_4modes(0),
        fock_annih_4modes(1),
        fock_annih_4modes(2),
        fock_annih_4modes(3),
    ];
    let cd = [c[0].dag(), c[1].dag(), c[2].dag(), c[3].dag()];
    let restrict6 = |full: &Mat| -> Mat {
        let mut out = Mat::zeros(6);
        for i in 0..6 {
            for j in 0..6 {
                out.set(i, j, full.get(masks[i], masks[j]));
            }
        }
        out
    };

    let t = pauli_half();
    let mut l6 = [Mat::zeros(6), Mat::zeros(6), Mat::zeros(6)];
    let mut r6 = [Mat::zeros(6), Mat::zeros(6), Mat::zeros(6)];
    for a in 0..3 {
        let mut lf = Mat::zeros(16);
        let mut rf = Mat::zeros(16);
        for i in 0..2 {
            for j in 0..2 {
                if t[a][i][j].norm2() > 0.0 {
                    lf = lf.add(&cd[i].mul(&c[j]).scale(t[a][i][j]));
                    rf = rf.add(&cd[2 + i].mul(&c[2 + j]).scale(t[a][i][j]));
                }
            }
        }
        l6[a] = restrict6(&lf);
        r6[a] = restrict6(&rf);
    }

    let eps = [[0.0, 1.0], [-1.0, 0.0]];
    let inv_s2 = C::new(1.0 / 2.0f64.sqrt(), 0.0);
    let mut u6_real = [
        [Mat::zeros(6), Mat::zeros(6)],
        [Mat::zeros(6), Mat::zeros(6)],
    ];
    let mut u6_phased = [
        [Mat::zeros(6), Mat::zeros(6)],
        [Mat::zeros(6), Mat::zeros(6)],
    ];
    for i in 0..2 {
        for j in 0..2 {
            let term1 = c[i].mul(&cd[2 + j]);
            let mut term2 = Mat::zeros(16);
            for k in 0..2 {
                for l in 0..2 {
                    let s = eps[i][k] * eps[j][l];
                    if s != 0.0 {
                        term2 = term2.add(&cd[k].mul(&c[2 + l]).scale(C::new(s, 0.0)));
                    }
                }
            }
            let r_op = restrict6(&term1.add(&term2)).scale(inv_s2);
            u6_real[i][j] = r_op.clone();
            u6_phased[i][j] = r_op.scale(C::I);
        }
    }

    let s2 = 1.0 / 2.0f64.sqrt();
    let mut basis = Mat::zeros(6);
    basis.set(0, 0, C::new(s2, 0.0));
    basis.set(1, 0, C::new(-s2, 0.0));
    basis.set(2, 1, C::ONE);
    basis.set(3, 2, C::ONE);
    basis.set(4, 3, C::ONE);
    basis.set(5, 4, C::ONE);
    basis.set(0, 5, C::new(s2, 0.0));
    basis.set(1, 5, C::new(s2, 0.0));
    let bd = basis.dag();

    let project5 = |m6: &Mat| -> Mat {
        let rot = bd.mul(m6).mul(&basis);
        let mut leak = 0.0f64;
        for k in 0..6 {
            leak = leak.max(rot.get(k, 5).abs()).max(rot.get(5, k).abs());
        }
        assert!(leak < 1e-14, "5-state invariant subspace leak = {}", leak);
        let mut out = Mat::zeros(5);
        for i in 0..5 {
            for j in 0..5 {
                out.set(i, j, rot.get(i, j));
            }
        }
        out
    };

    let l5 = [project5(&l6[0]), project5(&l6[1]), project5(&l6[2])];
    let r5 = [project5(&r6[0]), project5(&r6[1]), project5(&r6[2])];
    let u_phased = [
        [project5(&u6_phased[0][0]), project5(&u6_phased[0][1])],
        [project5(&u6_phased[1][0]), project5(&u6_phased[1][1])],
    ];
    let u_real = [
        [project5(&u6_real[0][0]), project5(&u6_real[0][1])],
        [project5(&u6_real[1][0]), project5(&u6_real[1][1])],
    ];
    let mut e2 = Mat::zeros(5);
    for a in 0..3 {
        e2 = e2.add(&l5[a].mul(&l5[a])).add(&r5[a].mul(&r5[a]));
    }
    e2 = e2.scale(C::new(0.5, 0.0));

    So5LinkOps {
        l: l5,
        r: r5,
        u_phased,
        u_real,
        e2,
    }
}

type SparseLinkU = [[(usize, usize, C); 2]; 4];
type SparseLinkLR = [[Vec<(usize, usize, C)>; 3]; 2];

fn sparse_so5_ops() -> (SparseLinkU, SparseLinkLR) {
    let u = [
        [(0, 2, C::new(0.0, 1.0)), (3, 0, C::new(0.0, 1.0))],
        [(0, 1, C::new(0.0, -1.0)), (4, 0, C::new(0.0, 1.0))],
        [(0, 4, C::new(0.0, 1.0)), (1, 0, C::new(0.0, -1.0))],
        [(0, 3, C::new(0.0, -1.0)), (2, 0, C::new(0.0, -1.0))],
    ];
    let lr = [
        [
            vec![
                (1, 3, C::new(0.5, 0.0)),
                (3, 1, C::new(0.5, 0.0)),
                (2, 4, C::new(0.5, 0.0)),
                (4, 2, C::new(0.5, 0.0)),
            ],
            vec![
                (1, 3, C::new(0.0, -0.5)),
                (3, 1, C::new(0.0, 0.5)),
                (2, 4, C::new(0.0, -0.5)),
                (4, 2, C::new(0.0, 0.5)),
            ],
            vec![
                (1, 1, C::new(0.5, 0.0)),
                (2, 2, C::new(0.5, 0.0)),
                (3, 3, C::new(-0.5, 0.0)),
                (4, 4, C::new(-0.5, 0.0)),
            ],
        ],
        [
            vec![
                (1, 2, C::new(0.5, 0.0)),
                (2, 1, C::new(0.5, 0.0)),
                (3, 4, C::new(0.5, 0.0)),
                (4, 3, C::new(0.5, 0.0)),
            ],
            vec![
                (1, 2, C::new(0.0, -0.5)),
                (2, 1, C::new(0.0, 0.5)),
                (3, 4, C::new(0.0, -0.5)),
                (4, 3, C::new(0.0, 0.5)),
            ],
            vec![
                (1, 1, C::new(0.5, 0.0)),
                (3, 3, C::new(0.5, 0.0)),
                (2, 2, C::new(-0.5, 0.0)),
                (4, 4, C::new(-0.5, 0.0)),
            ],
        ],
    ];
    (u, lr)
}

fn sparse_unphased_square_hermitian_vac_norm() -> f64 {
    // Unphased U_real = -i * U_phased on 4 links (dim 625): compute ||(P_sq + P_sq^dag)|0,0,0,0>||_2
    // Notice P_sq^dag = (Tr U0 U1 U2 U3)^dag = Tr(U3^dag U2^dag U1^dag U0^dag).
    let (u_phased, _) = sparse_so5_ops();
    let neg_i = C::new(0.0, -1.0);
    let mut u_real = [[(0usize, 0usize, C::ZERO); 2]; 4];
    for idx in 0..4 {
        for slot in 0..2 {
            let (r, c, v) = u_phased[idx][slot];
            u_real[idx][slot] = (r, c, v.mul(neg_i));
        }
    }
    let dim4 = 625usize;
    let mut p_vec = vec![C::ZERO; dim4];
    let mut pdag_vec = vec![C::ZERO; dim4];
    // Action on |0,0,0,0>
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                for l in 0..2 {
                    for (r0, c0, v0) in u_real[2 * i + j] {
                        if c0 != 0 {
                            continue;
                        }
                        for (r1, c1, v1) in u_real[2 * j + k] {
                            if c1 != 0 {
                                continue;
                            }
                            for (r2, c2, v2) in u_real[2 * k + l] {
                                if c2 != 0 {
                                    continue;
                                }
                                for (r3, c3, v3) in u_real[2 * l + i] {
                                    if c3 != 0 {
                                        continue;
                                    }
                                    let idx = ((r0 * 5 + r1) * 5 + r2) * 5 + r3;
                                    p_vec[idx] = p_vec[idx].add(v0.mul(v1).mul(v2).mul(v3));
                                }
                            }
                        }
                    }
                    // P_sq^dag: U_real^dag has (c, r, v.conj())
                    for (r0, c0, v0) in u_real[2 * i + j] {
                        if r0 != 0 {
                            continue;
                        }
                        for (r1, c1, v1) in u_real[2 * j + k] {
                            if r1 != 0 {
                                continue;
                            }
                            for (r2, c2, v2) in u_real[2 * k + l] {
                                if r2 != 0 {
                                    continue;
                                }
                                for (r3, c3, v3) in u_real[2 * l + i] {
                                    if r3 != 0 {
                                        continue;
                                    }
                                    let idx = ((c0 * 5 + c1) * 5 + c2) * 5 + c3;
                                    pdag_vec[idx] = pdag_vec[idx]
                                        .add(v0.conj().mul(v1.conj()).mul(v2.conj()).mul(v3.conj()));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let sum_vec: Vec<C> = p_vec
        .iter()
        .zip(pdag_vec.iter())
        .map(|(a, b)| a.add(*b))
        .collect();
    inner_prod(&sum_vec, &sum_vec).re.sqrt()
}

pub fn run_su2_so5_audit() -> Su2So5Audit {
    let ops = build_so5_link_ops();
    let t = pauli_half();

    // Verify SU(2) link covariance, Lie algebra, and [L, R] = 0.
    let mut link_cov_err_left = 0.0f64;
    let mut link_cov_err_right = 0.0f64;
    for (a, ta) in t.iter().enumerate() {
        for i in 0..2 {
            for j in 0..2 {
                let lhs_l = ops.l[a].comm(&ops.u_phased[i][j]);
                let mut rhs_l = Mat::zeros(5);
                for (k, &tik) in ta[i].iter().enumerate() {
                    rhs_l = rhs_l.add(&ops.u_phased[k][j].scale(tik.scale(-1.0)));
                }
                link_cov_err_left = link_cov_err_left.max(lhs_l.sub(&rhs_l).frob_norm());

                let lhs_r = ops.r[a].comm(&ops.u_phased[i][j]);
                let mut rhs_r = Mat::zeros(5);
                for (k, row_k) in ta.iter().enumerate() {
                    rhs_r = rhs_r.add(&ops.u_phased[i][k].scale(row_k[j]));
                }
                link_cov_err_right = link_cov_err_right.max(lhs_r.sub(&rhs_r).frob_norm());
            }
        }
    }

    let eps3 = |a: usize, b: usize, c: usize| -> f64 {
        match (a, b, c) {
            (0, 1, 2) | (1, 2, 0) | (2, 0, 1) => 1.0,
            (0, 2, 1) | (2, 1, 0) | (1, 0, 2) => -1.0,
            _ => 0.0,
        }
    };
    let mut link_lie_algebra_err = 0.0f64;
    let mut link_lr_comm_err = 0.0f64;
    for a in 0..3 {
        for b in 0..3 {
            link_lr_comm_err = link_lr_comm_err.max(ops.l[a].comm(&ops.r[b]).frob_norm());
            let mut rhs_l = Mat::zeros(5);
            let mut rhs_r = Mat::zeros(5);
            for c in 0..3 {
                let f = eps3(a, b, c);
                if f != 0.0 {
                    rhs_l = rhs_l.add(&ops.l[c].scale(C::new(0.0, f)));
                    rhs_r = rhs_r.add(&ops.r[c].scale(C::new(0.0, f)));
                }
            }
            link_lie_algebra_err =
                link_lie_algebra_err.max(ops.l[a].comm(&ops.l[b]).sub(&rhs_l).frob_norm());
            link_lie_algebra_err =
                link_lie_algebra_err.max(ops.r[a].comm(&ops.r[b]).sub(&rhs_r).frob_norm());
        }
    }
    let link_casimir_eigenvalues = ops.e2.hermitian_eigenvalues();

    // 125-state D_4 triangular plaquette: odd-plaquette Hermiticity dichotomy.
    let id5 = Mat::eye(5);
    let id125 = Mat::eye(125);
    let mut p_tri_phased = Mat::zeros(125);
    let mut p_tri_real = Mat::zeros(125);
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                p_tri_phased = p_tri_phased.add(&Mat::kron3(
                    &ops.u_phased[i][j],
                    &ops.u_phased[j][k],
                    &ops.u_phased[k][i],
                ));
                p_tri_real = p_tri_real.add(&Mat::kron3(
                    &ops.u_real[i][j],
                    &ops.u_real[j][k],
                    &ops.u_real[k][i],
                ));
            }
        }
    }
    let unphased_real_tri_hermitian_sum_frob =
        p_tri_real.add(&p_tri_real.dag()).frob_norm();
    let unphased_real_tri_antihermitian_diff_frob =
        p_tri_real.sub(&p_tri_real.dag()).frob_norm();
    let unphased_real_square_hermitian_vac_norm = sparse_unphased_square_hermitian_vac_norm();
    let phased_tri_hermiticity_err_frob =
        p_tri_phased.sub(&p_tri_phased.dag()).frob_norm();
    let phased_tri_hermitian_sum_frob =
        p_tri_phased.add(&p_tri_phased.dag()).frob_norm();

    let h_plaq = p_tri_phased
        .add(&p_tri_phased.dag())
        .scale(C::new(-0.5, 0.0));
    let h_elec = Mat::kron3(&ops.e2, &id5, &id5)
        .add(&Mat::kron3(&id5, &ops.e2, &id5))
        .add(&Mat::kron3(&id5, &id5, &ops.e2));

    let mut g_ops: Vec<Vec<Mat>> = vec![Vec::new(); 3];
    for a in 0..3 {
        g_ops[0].push(Mat::kron3(&ops.l[a], &id5, &id5).add(&Mat::kron3(&id5, &id5, &ops.r[a])));
        g_ops[1].push(Mat::kron3(&id5, &ops.l[a], &id5).add(&Mat::kron3(&ops.r[a], &id5, &id5)));
        g_ops[2].push(Mat::kron3(&id5, &id5, &ops.l[a]).add(&Mat::kron3(&id5, &ops.r[a], &id5)));
    }

    // Count exact gauge-invariant states via Casimir C_G = sum_{v,a} (G_v^a)^2.
    let mut cg = Mat::zeros(125);
    for row in &g_ops {
        for g in row {
            cg = cg.add(&g.mul(g));
        }
    }
    let cg_evals = cg.hermitian_eigenvalues();
    let tri_gauge_invariant_dim = cg_evals.iter().filter(|&&x| x.abs() < 1e-10).count();

    let mut v0 = vec![C::ZERO; 125];
    v0[0] = C::ONE;
    let pv0 = p_tri_phased.mul_vec(&v0);
    let tri_plaquette_vac_norm = inner_prod(&pv0, &pv0).re.sqrt();
    let tri_plaquette_vac_norm_analytic = 2.0 * 2.0f64.sqrt();
    let v1: Vec<C> = pv0
        .iter()
        .map(|c| c.scale(1.0 / tri_plaquette_vac_norm))
        .collect();
    let tri_loop_electric_casimir = inner_prod(&v1, &h_elec.mul_vec(&v1)).re;

    let g2 = 2.0f64;
    let kappa = 0.7f64;
    let e_el = 0.5 * g2 * tri_loop_electric_casimir; // 9/8 * g^2 = 2.25
    let hp_01 = inner_prod(&v1, &h_plaq.mul_vec(&v0)).abs();
    let off = kappa * hp_01;
    let tri_hamiltonian_gap_g2_2_k_07 = (e_el * e_el + 4.0 * off * off).sqrt();
    let tri_hamiltonian_gap_analytic =
        ((9.0 / 8.0 * g2).powi(2) + 32.0 * kappa * kappa).sqrt();

    let tri_zone_folding_dt_star = 16.0 * PI / (9.0 * g2);
    let dt_list = [0.10, 0.50, 1.00, 1.50, tri_zone_folding_dt_star];
    let mut tri_floquet_steps = Vec::with_capacity(dt_list.len());
    for &dt in &dt_list {
        let u_e = h_elec.scale(C::new(0.0, -dt * g2 * 0.5)).expm();
        let u_p = h_plaq.scale(C::new(0.0, -dt * kappa)).expm();
        let u_dyn = u_p.mul(&u_e);
        let unitarity_frob_err = u_dyn.dag().mul(&u_dyn).sub(&id125).frob_norm();
        let mut max_gauss_comm_frob = 0.0f64;
        for row in &g_ops {
            for g in row {
                max_gauss_comm_frob = max_gauss_comm_frob.max(u_dyn.comm(g).frob_norm());
            }
        }

        // Exact 2x2 restriction on {|0>, |loop>} and minimal S^1 quasi-energy gap in [0, pi].
        // Using atan2(sin_hd, |cos_hd|) avoids sqrt(eps) cancellation near Delta_phi = 0.
        let extract_s1_gap = |u: &Mat| -> f64 {
            let u00 = inner_prod(&v0, &u.mul_vec(&v0));
            let u01 = inner_prod(&v0, &u.mul_vec(&v1));
            let u10 = inner_prod(&v1, &u.mul_vec(&v0));
            let u11 = inner_prod(&v1, &u.mul_vec(&v1));
            let det = u00.mul(u11).sub(u01.mul(u10));
            let phase = C::exp_i(-0.5 * det.im.atan2(det.re));
            let s00 = u00.mul(phase);
            let s01 = u01.mul(phase);
            let s10 = u10.mul(phase);
            let s11 = u11.mul(phase);
            let half_tr = s00.add(s11).scale(0.5);
            let cos_hd = half_tr.re.abs();
            // Traceless part of SU(2) matrix has Frobenius norm sqrt(2) * |sin(alpha)|.
            let d00 = s00.sub(half_tr);
            let d11 = s11.sub(half_tr);
            let sin_hd = (0.5 * (d00.norm2() + s01.norm2() + s10.norm2() + d11.norm2())).sqrt();
            2.0 * sin_hd.atan2(cos_hd)
        };

        let floquet_gap_numeric = extract_s1_gap(&u_dyn);
        let floquet_gap_analytic = 2.0
            * ((2.0 * 2.0f64.sqrt() * kappa * dt).cos() * (9.0 * g2 * dt / 16.0).cos())
                .abs()
                .clamp(0.0, 1.0)
                .acos();
        let floquet_gap_abs_err = (floquet_gap_numeric - floquet_gap_analytic).abs();

        let floquet_gap_kappa0_numeric = extract_s1_gap(&u_e);
        let floquet_gap_kappa0_analytic = 2.0
            * (9.0 * g2 * dt / 16.0).cos().abs().clamp(0.0, 1.0).acos();

        tri_floquet_steps.push(FloquetStepRow {
            dt,
            unitarity_frob_err,
            max_gauss_comm_frob,
            floquet_gap_numeric,
            floquet_gap_analytic,
            floquet_gap_abs_err,
            floquet_gap_kappa0_numeric,
            floquet_gap_kappa0_analytic,
        });
    }
    let tri_zone_folding_kappa0_gap = tri_floquet_steps
        .last()
        .expect("dt_star present")
        .floquet_gap_kappa0_numeric;

    // Real-time glueball oscillation from vacuum |0,0,0> at dt = 0.15.
    let dt_osc = 0.15f64;
    let u_osc = h_plaq
        .scale(C::new(0.0, -dt_osc * kappa))
        .expm()
        .mul(&h_elec.scale(C::new(0.0, -dt_osc * g2 * 0.5)).expm());
    let mut psi = v0.clone();
    let mut tri_glueball_peak_loop_prob = 0.0f64;
    let mut tri_glueball_trajectory = Vec::with_capacity(13);
    for step in 0..=12 {
        let loop_probability = inner_prod(&v1, &psi).norm2();
        let electric_casimir_expectation = inner_prod(&psi, &h_elec.mul_vec(&psi)).re;
        tri_glueball_peak_loop_prob = tri_glueball_peak_loop_prob.max(loop_probability);
        tri_glueball_trajectory.push(GlueballStepRow {
            step,
            tau: step as f64 * dt_osc,
            loop_probability,
            electric_casimir_expectation,
        });
        psi = u_osc.mul_vec(&psi);
    }

    // 3125-state 2-triangle D_4 diamond exact gauge-invariant sector & gaps.
    let (diamond_gauge_invariant_dim, diamond_max_gauss_residual, diamond_basis_casimirs, diamond_gaps) =
        run_su2_two_triangle_diamond();

    // 80-state dynamical SU(2) matter + link backreaction.
    let (
        matter_unitarity_frob_err,
        matter_max_gauss_comm_frob,
        matter_bare_hopping_neg_control_frob,
        matter_init_gauss_residual,
        matter_peak_link_casimir,
        matter_peak_target_occupation,
        matter_trajectory,
    ) = run_su2_matter_backreaction(&ops);

    Su2So5Audit {
        link_dim: 5,
        link_cov_err_left,
        link_cov_err_right,
        link_lie_algebra_err,
        link_lr_comm_err,
        link_casimir_eigenvalues,
        unphased_real_tri_hermitian_sum_frob,
        unphased_real_tri_antihermitian_diff_frob,
        unphased_real_square_hermitian_vac_norm,
        phased_tri_hermiticity_err_frob,
        phased_tri_hermitian_sum_frob,
        tri_hilbert_dim: 125,
        tri_gauge_invariant_dim,
        tri_plaquette_vac_norm,
        tri_plaquette_vac_norm_analytic,
        tri_loop_electric_casimir,
        tri_hamiltonian_gap_g2_2_k_07,
        tri_hamiltonian_gap_analytic,
        tri_floquet_steps,
        tri_zone_folding_dt_star,
        tri_zone_folding_kappa0_gap,
        tri_glueball_peak_loop_prob,
        tri_glueball_trajectory,
        diamond_hilbert_dim: 3125,
        diamond_gauge_invariant_dim,
        diamond_max_gauss_residual,
        diamond_basis_casimirs,
        diamond_gaps,
        matter_hilbert_dim: 80,
        matter_unitarity_frob_err,
        matter_max_gauss_comm_frob,
        matter_bare_hopping_neg_control_frob,
        matter_init_gauss_residual,
        matter_peak_link_casimir,
        matter_peak_target_occupation,
        matter_trajectory,
    }
}

fn run_su2_two_triangle_diamond() -> (usize, f64, Vec<f64>, Vec<DiamondGapRow>) {
    let (u_ops, lr_ops) = sparse_so5_ops();
    let dim = 3125usize;
    let decode = |mut idx: usize| -> [usize; 5] {
        let mut s = [0; 5];
        for k in (0..5).rev() {
            s[k] = idx % 5;
            idx /= 5;
        }
        s
    };
    let encode = |s: [usize; 5]| -> usize {
        (((s[0] * 5 + s[1]) * 5 + s[2]) * 5 + s[3]) * 5 + s[4]
    };

    let apply_plaq = |v: &[C], links: [usize; 3]| -> Vec<C> {
        let mut out = vec![C::ZERO; dim];
        for (idx, &amp) in v.iter().enumerate() {
            if amp.norm2() < 1e-30 {
                continue;
            }
            let s = decode(idx);
            let sa = s[links[0]];
            let sb = s[links[1]];
            let sc = s[links[2]];
            for i in 0..2 {
                for j in 0..2 {
                    for (ra, ca, va) in u_ops[2 * i + j] {
                        if ca != sa {
                            continue;
                        }
                        for k in 0..2 {
                            for (rb, cb, vb) in u_ops[2 * j + k] {
                                if cb != sb {
                                    continue;
                                }
                                for (rc, cc, vc) in u_ops[2 * k + i] {
                                    if cc != sc {
                                        continue;
                                    }
                                    let mut s2 = s;
                                    s2[links[0]] = ra;
                                    s2[links[1]] = rb;
                                    s2[links[2]] = rc;
                                    let idx2 = encode(s2);
                                    out[idx2] = out[idx2].add(amp.mul(va).mul(vb).mul(vc));
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    };

    let v_inc: [Vec<(usize, usize)>; 4] = [
        vec![(0, 0), (2, 1)],
        vec![(1, 0), (0, 1), (4, 1)],
        vec![(2, 0), (3, 0), (1, 1)],
        vec![(4, 0), (3, 1)],
    ];
    let apply_g = |v: &[C], vert: usize, a: usize| -> Vec<C> {
        let mut out = vec![C::ZERO; dim];
        for (idx, &amp) in v.iter().enumerate() {
            if amp.norm2() < 1e-30 {
                continue;
            }
            let s = decode(idx);
            for &(lk, side) in &v_inc[vert] {
                for &(r, c, val) in &lr_ops[side][a] {
                    if c == s[lk] {
                        let mut s2 = s;
                        s2[lk] = r;
                        let idx2 = encode(s2);
                        out[idx2] = out[idx2].add(amp.mul(val));
                    }
                }
            }
        }
        out
    };

    let apply_e2 = |v: &[C]| -> Vec<C> {
        let mut out = vec![C::ZERO; dim];
        for (idx, &amp) in v.iter().enumerate() {
            if amp.norm2() < 1e-30 {
                continue;
            }
            let s = decode(idx);
            let n_act = s.iter().filter(|&&x| x != 0).count();
            out[idx] = amp.scale(0.75 * n_act as f64);
        }
        out
    };

    let mut basis: Vec<Vec<C>> = Vec::new();
    let mut v0 = vec![C::ZERO; dim];
    v0[0] = C::ONE;
    basis.push(v0);
    let mut cursor = 0usize;
    while cursor < basis.len() {
        let cur = basis[cursor].clone();
        cursor += 1;
        for &links in &[[0, 1, 2], [1, 3, 4]] {
            let mut w = apply_plaq(&cur, links);
            for b in &basis {
                let ov = inner_prod(b, &w);
                for (wi, bi) in w.iter_mut().zip(b.iter()) {
                    *wi = wi.sub(bi.mul(ov));
                }
            }
            let nrm = inner_prod(&w, &w).re.sqrt();
            if nrm > 1e-10 {
                for wi in &mut w {
                    *wi = wi.scale(1.0 / nrm);
                }
                basis.push(w);
            }
        }
    }

    let nb = basis.len();
    let mut max_g_err = 0.0f64;
    for b in &basis {
        for v in 0..4 {
            for a in 0..3 {
                let gb = apply_g(b, v, a);
                max_g_err = max_g_err.max(inner_prod(&gb, &gb).re.sqrt());
            }
        }
    }

    let basis_casimirs: Vec<f64> = basis
        .iter()
        .map(|b| inner_prod(b, &apply_e2(b)).re)
        .collect();

    let mut gaps = Vec::new();
    for &(g2, kappa) in &[(4.0, 0.5), (2.0, 0.5), (2.0, 0.7), (1.0, 0.5)] {
        let mut h = vec![vec![0.0f64; nb]; nb];
        for j in 0..nb {
            let e2b = apply_e2(&basis[j]);
            let pab = apply_plaq(&basis[j], [0, 1, 2]);
            let pbb = apply_plaq(&basis[j], [1, 3, 4]);
            for i in 0..nb {
                h[i][j] = inner_prod(&basis[i], &e2b).re * (0.5 * g2)
                    - kappa * (inner_prod(&basis[i], &pab).re + inner_prod(&basis[i], &pbb).re);
            }
        }
        let mut evals = jacobi_symmetric_vals(h);
        evals.sort_by(f64::total_cmp);
        let two_triangle_gap = evals[1] - evals[0];
        let single_triangle_gap = ((9.0 / 8.0 * g2).powi(2) + 32.0 * kappa * kappa).sqrt();
        let bare_casimir_gap = 9.0 / 8.0 * g2;
        gaps.push(DiamondGapRow {
            g2,
            kappa,
            two_triangle_gap,
            single_triangle_gap,
            bare_casimir_gap,
            eigenvalues: evals,
        });
    }

    (nb, max_g_err, basis_casimirs, gaps)
}

fn run_su2_matter_backreaction(
    ops: &So5LinkOps,
) -> (f64, f64, f64, f64, f64, f64, Vec<BackreactionStepRow>) {
    let dim_m = 80usize;
    let id5 = Mat::eye(5);
    let id16 = Mat::eye(16);
    let id80 = Mat::eye(dim_m);

    let psi = [
        fock_annih_4modes(0),
        fock_annih_4modes(1),
        fock_annih_4modes(2),
        fock_annih_4modes(3),
    ];
    let psid = [psi[0].dag(), psi[1].dag(), psi[2].dag(), psi[3].dag()];
    let t = pauli_half();

    let mut q0 = [Mat::zeros(16), Mat::zeros(16), Mat::zeros(16)];
    let mut q1 = [Mat::zeros(16), Mat::zeros(16), Mat::zeros(16)];
    for a in 0..3 {
        for i in 0..2 {
            for j in 0..2 {
                if t[a][i][j].norm2() > 0.0 {
                    q0[a] = q0[a].add(&psid[i].mul(&psi[j]).scale(t[a][i][j]));
                    q1[a] = q1[a].add(&psid[2 + i].mul(&psi[2 + j]).scale(t[a][i][j]));
                }
            }
        }
    }

    let mut gm0 = Vec::with_capacity(3);
    let mut gm1 = Vec::with_capacity(3);
    for a in 0..3 {
        gm0.push(Mat::kron(&ops.l[a], &id16).add(&Mat::kron(&id5, &q0[a])));
        gm1.push(Mat::kron(&ops.r[a], &id16).add(&Mat::kron(&id5, &q1[a])));
    }

    let mut h_hop_su2 = Mat::zeros(dim_m);
    for (i, psid_i) in psid.iter().enumerate().take(2) {
        for j in 0..2 {
            let term = Mat::kron(&ops.u_phased[i][j], &psid_i.mul(&psi[2 + j]));
            h_hop_su2 = h_hop_su2.add(&term).add(&term.dag());
        }
    }
    let mut h_hop_bad = Mat::zeros(dim_m);
    for (i, psid_i) in psid.iter().enumerate().take(2) {
        let term = Mat::kron(&id5, &psid_i.mul(&psi[2 + i]));
        h_hop_bad = h_hop_bad.add(&term).add(&term.dag());
    }

    let h_el_su2 = Mat::kron(&ops.e2, &id16);
    let n0_op = psid[0].mul(&psi[0]).add(&psid[1].mul(&psi[1]));
    let n1_op = psid[2].mul(&psi[2]).add(&psid[3].mul(&psi[3]));
    let h_mass_su2 = Mat::kron(&id5, &n0_op.sub(&n1_op));

    let dt = 0.2f64;
    let g2_m = 2.0f64;
    let j_hop = 1.0f64;
    let m_val = 0.5f64;
    let u_su2_matter = h_hop_su2
        .scale(C::new(0.0, -dt * j_hop))
        .expm()
        .mul(&h_mass_su2.scale(C::new(0.0, -dt * m_val)).expm())
        .mul(&h_el_su2.scale(C::new(0.0, -dt * g2_m * 0.5)).expm());
    let u_su2_bad = h_hop_bad
        .scale(C::new(0.0, -dt * j_hop))
        .expm()
        .mul(&h_el_su2.scale(C::new(0.0, -dt * g2_m * 0.5)).expm());

    let unitarity_err = u_su2_matter
        .dag()
        .mul(&u_su2_matter)
        .sub(&id80)
        .frob_norm();

    let mut max_g_m = 0.0f64;
    let mut max_g_bad = 0.0f64;
    for a in 0..3 {
        max_g_m = max_g_m
            .max(u_su2_matter.comm(&gm0[a]).frob_norm())
            .max(u_su2_matter.comm(&gm1[a]).frob_norm());
        max_g_bad = max_g_bad
            .max(u_su2_bad.comm(&gm0[a]).frob_norm())
            .max(u_su2_bad.comm(&gm1[a]).frob_norm());
    }

    let mut psi_t = vec![C::ZERO; dim_m];
    psi_t[0b0011] = C::ONE;
    let mut g_init = 0.0f64;
    for a in 0..3 {
        let v0 = gm0[a].mul_vec(&psi_t);
        let v1 = gm1[a].mul_vec(&psi_t);
        g_init = g_init
            .max(inner_prod(&v0, &v0).re.sqrt())
            .max(inner_prod(&v1, &v1).re.sqrt());
    }

    let n1_full = Mat::kron(&id5, &n1_op);
    let mut max_e2 = 0.0f64;
    let mut max_n1 = 0.0f64;
    let mut trajectory = Vec::with_capacity(16);
    for step in 0..=15 {
        let e2_exp = inner_prod(&psi_t, &h_el_su2.mul_vec(&psi_t)).re;
        let n1_exp = inner_prod(&psi_t, &n1_full.mul_vec(&psi_t)).re;
        max_e2 = max_e2.max(e2_exp);
        max_n1 = max_n1.max(n1_exp);
        trajectory.push(BackreactionStepRow {
            step,
            tau: step as f64 * dt,
            link_casimir_expectation: e2_exp,
            target_site_occupation: n1_exp,
        });
        psi_t = u_su2_matter.mul_vec(&psi_t);
    }

    (
        unitarity_err,
        max_g_m,
        max_g_bad,
        g_init,
        max_e2,
        max_n1,
        trajectory,
    )
}
