use crate::donnelly_wall::{bosonic_mode_entropy, Cell24Boundary};
use nalgebra::DMatrix;
use serde::Serialize;
use std::f64::consts::PI;

pub fn gaussian_modular_kernels(
    x_a: &DMatrix<f64>,
    p_a: &DMatrix<f64>,
) -> (DMatrix<f64>, DMatrix<f64>, Vec<f64>, Vec<f64>, f64) {
    let n = x_a.nrows();
    let xs = 0.5 * (x_a + x_a.transpose());
    let ps = 0.5 * (p_a + p_a.transpose());
    let ex = xs.symmetric_eigen();
    let mut x_half = DMatrix::<f64>::zeros(n, n);
    let mut x_mhalf = DMatrix::<f64>::zeros(n, n);
    for k in 0..n {
        let lam = ex.eigenvalues[k].max(1e-15);
        let col = ex.eigenvectors.column(k);
        let out = &col * col.transpose();
        x_half += lam.sqrt() * &out;
        x_mhalf += (1.0 / lam.sqrt()) * &out;
    }
    let m = &x_half * &ps * &x_half;
    let ms = 0.5 * (&m + m.transpose());
    let em = ms.symmetric_eigen();

    let mut nus = Vec::with_capacity(n);
    let mut omegas = Vec::with_capacity(n);
    let mut s_a = 0.0;
    let mut d_pi = DMatrix::<f64>::zeros(n, n);
    let mut d_phi = DMatrix::<f64>::zeros(n, n);

    for k in 0..n {
        let nu = em.eigenvalues[k].max(0.25 + 1e-24).sqrt();
        let diff = (nu - 0.5).max(1e-15);
        let omega = ((nu + 0.5) / diff).ln();
        nus.push(nu);
        omegas.push(omega);
        s_a += bosonic_mode_entropy(nu);
        d_pi[(k, k)] = omega / nu;
        d_phi[(k, k)] = omega * nu;
    }
    let u = &em.eigenvectors;
    let m_pi = &x_half * u * &d_pi * u.transpose() * &x_half;
    let m_phi = &x_mhalf * u * &d_phi * u.transpose() * &x_mhalf;
    (m_pi, m_phi, nus, omegas, s_a)
}

fn offdiag_frob_fraction(m: &DMatrix<f64>) -> f64 {
    let n = m.nrows();
    let mut off_sq = 0.0;
    let mut tot_sq = 0.0;
    for i in 0..n {
        for j in 0..n {
            let v2 = m[(i, j)] * m[(i, j)];
            tot_sq += v2;
            if i != j {
                off_sq += v2;
            }
        }
    }
    if tot_sq > 1e-30 {
        (off_sq / tot_sq).sqrt()
    } else {
        0.0
    }
}

fn beyond_nn_frob_fraction(m: &DMatrix<f64>, adj: &[Vec<bool>]) -> f64 {
    let n = m.nrows();
    let mut far_sq = 0.0;
    let mut tot_sq = 0.0;
    for i in 0..n {
        for j in 0..n {
            let v2 = m[(i, j)] * m[(i, j)];
            tot_sq += v2;
            if i != j && !adj[i][j] {
                far_sq += v2;
            }
        }
    }
    if tot_sq > 1e-30 {
        (far_sq / tot_sq).sqrt()
    } else {
        0.0
    }
}

fn far_frac_1d(m: &DMatrix<f64>) -> f64 {
    let n = m.nrows();
    let mut far = 0.0;
    let mut tot = 0.0;
    for i in 0..n {
        for j in 0..n {
            let v2 = m[(i, j)] * m[(i, j)];
            tot += v2;
            if i.abs_diff(j) >= 2 {
                far += v2;
            }
        }
    }
    if tot > 1e-30 {
        (far / tot).sqrt()
    } else {
        0.0
    }
}

/// Exact unclamped Gaussian modular kernels using the Schur-complement matrix
/// `S = X_A^{-1/2} (-X_AB P_BA) X_A^{1/2}` (eliminating catastrophic `0.25 + delta` cancellation).
fn unclamped_modular_kernels(
    xf: &DMatrix<f64>,
    pf: &DMatrix<f64>,
    half: usize,
) -> (DMatrix<f64>, DMatrix<f64>, f64) {
    let xa = xf.view((0, 0), (half, half)).into_owned();
    let xab = xf.view((0, half), (half, half)).into_owned();
    let pba = pf.view((half, 0), (half, half)).into_owned();
    let ex = xa.symmetric_eigen();
    let mut x_half = DMatrix::<f64>::zeros(half, half);
    let mut x_mhalf = DMatrix::<f64>::zeros(half, half);
    for k in 0..half {
        let lam = ex.eigenvalues[k].max(1e-15);
        let col = ex.eigenvectors.column(k);
        let out = &col * col.transpose();
        x_half += lam.sqrt() * &out;
        x_mhalf += (1.0 / lam.sqrt()) * &out;
    }
    let delta_mat = -(&x_mhalf * &xab * &pba * &x_half);
    let delta_sym = 0.5 * (&delta_mat + delta_mat.transpose());
    let ed = delta_sym.symmetric_eigen();
    let min_delta = ed
        .eigenvalues
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);
    let mut d_pi = DMatrix::<f64>::zeros(half, half);
    let mut d_phi = DMatrix::<f64>::zeros(half, half);
    for k in 0..half {
        let dval = ed.eigenvalues[k].max(1e-300);
        let nu = (0.25 + dval).sqrt();
        let nu_minus_half = dval / (nu + 0.5);
        let omega = ((nu + 0.5) / nu_minus_half).ln();
        d_pi[(k, k)] = omega / nu;
        d_phi[(k, k)] = omega * nu;
    }
    let u = &ed.eigenvectors;
    let m_pi = &x_half * u * &d_pi * u.transpose() * &x_half;
    let m_phi = &x_mhalf * u * &d_phi * u.transpose() * &x_mhalf;
    (m_pi, m_phi, min_delta)
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularMassXiRow {
    pub mass: f64,
    pub xi: f64,
    pub s_a_eps0: f64,
    pub ds_a_darea_linear: f64,
    pub d2s_a_deps2_total: f64,
    pub d2s_a_deps2_minus_area_piece: f64,
    pub first_law_rel_err_eps002: f64,
    pub rel_entropy_d_eps004: f64,
    pub rel_entropy_over_eps_sq: f64,
    pub f_nonloc_pi: f64,
    pub f_nonloc_phi_d_ge_2: f64,
    pub beta_boundary_mean: f64,
    pub beta_interior_mean: f64,
    pub beta_interior_over_boundary: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CftScalingRow {
    pub l_size: usize,
    pub half: usize,
    pub mass: f64,
    pub min_delta_eig: f64,
    pub f_nonloc_pi: f64,
    pub f_nonloc_phi_d_ge_2: f64,
    pub beta0: f64,
    pub beta0_cft_exact: f64,
    pub beta0_rel_err_vs_cft: f64,
    pub max_rel_err_vs_cft_sine: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LargeMassNonlocRow {
    pub mass: f64,
    pub min_delta_eig: f64,
    pub f_nonloc_pi_unclamped: f64,
    pub f_nonloc_pi_times_m2: f64,
    pub f_nonloc_phi_unclamped: f64,
    pub beta0_over_4_ln_m_over_m: Option<f64>,
    pub beta1_over_beta0: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct StateWeightedPhi4Row {
    pub lambda_phi4: f64,
    pub s_a_exact: f64,
    pub var_k_total: f64,
    pub state_weighted_non_gauss_defect: f64,
    pub defect_over_lambda: Option<f64>,
    pub d_rel_eps005: f64,
    pub first_law_err_eps001: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularJacobsonAudit {
    pub cell24_ball_cut_area_eps0: f64,
    pub cell24_ball_da_deps: f64,
    pub cell24_ball_d2a_deps2: f64,
    pub cell24_ball_d2r_deps2: f64,
    pub cell24_ball_mass_xi_sweep: Vec<ModularMassXiRow>,
    pub cell24_hemisphere_mass_xi_sweep: Vec<ModularMassXiRow>,
    pub cft_bw_continuum_scaling: Vec<CftScalingRow>,
    pub large_mass_unclamped_scaling: Vec<LargeMassNonlocRow>,
    pub state_weighted_phi4_audit: Vec<StateWeightedPhi4Row>,
}

fn scalar_cov_cell24(
    c: &Cell24Boundary,
    eps: f64,
    mass: f64,
    xi: f64,
) -> (DMatrix<f64>, DMatrix<f64>, f64, f64) {
    let g = c.build_geometry(eps);
    let mut td0 = DMatrix::<f64>::zeros(96, 24);
    for e in 0..96 {
        let s1 = g.star1[e].sqrt();
        for v in 0..24 {
            let val = c.d0[(e, v)];
            if val != 0.0 {
                td0[(e, v)] = s1 * val / g.star0[v].sqrt();
            }
        }
    }
    let mut k_mat = td0.transpose() * &td0;
    for v in 0..24 {
        k_mat[(v, v)] += mass * mass + xi * g.vertex_r[v];
    }
    let ks = 0.5 * (&k_mat + k_mat.transpose());
    let eig = ks.symmetric_eigen();
    let mut x_full = DMatrix::<f64>::zeros(24, 24);
    let mut p_full = DMatrix::<f64>::zeros(24, 24);
    for m in 0..24 {
        let lam = eig.eigenvalues[m].max(1e-12);
        let col = eig.eigenvectors.column(m);
        let out = &col * col.transpose();
        x_full += (0.5 / lam.sqrt()) * &out;
        p_full += (0.5 * lam.sqrt()) * &out;
    }
    (x_full, p_full, g.mean_r, g.total_int_r)
}

fn cut_area_cell24(c: &Cell24Boundary, eps: f64, in_a: &[bool; 24]) -> f64 {
    let g = c.build_geometry(eps);
    let mut area = 0.0;
    for (ei, &[u, v]) in c.edges.iter().enumerate() {
        if in_a[u] != in_a[v] {
            area += g.dual_e_areas[ei];
        }
    }
    area
}

fn sweep_cell24_cut(
    c: &Cell24Boundary,
    in_a: &[bool; 24],
    masses: &[f64],
    xis: &[f64],
) -> (f64, f64, f64, f64, Vec<ModularMassXiRow>) {
    let verts_a: Vec<usize> = (0..24).filter(|&v| in_a[v]).collect();
    let na = verts_a.len();
    let mut is_bdry = vec![false; na];
    let mut adj_a = vec![vec![false; na]; na];
    for &[u, v] in &c.edges {
        if in_a[u] && in_a[v] {
            let iu = verts_a.iter().position(|&x| x == u).unwrap();
            let iv = verts_a.iter().position(|&x| x == v).unwrap();
            adj_a[iu][iv] = true;
            adj_a[iv][iu] = true;
        } else if in_a[u] != in_a[v] {
            let inside = if in_a[u] { u } else { v };
            let ii = verts_a.iter().position(|&x| x == inside).unwrap();
            is_bdry[ii] = true;
        }
    }

    let h = 0.04;
    let a_m = cut_area_cell24(c, -h, in_a);
    let a_0 = cut_area_cell24(c, 0.0, in_a);
    let a_p = cut_area_cell24(c, h, in_a);
    let da_deps = (a_p - a_m) / (2.0 * h);
    let d2a_deps2 = (a_p - 2.0 * a_0 + a_m) / (h * h);
    let g_m = c.build_geometry(-h);
    let g_0 = c.build_geometry(0.0);
    let g_p = c.build_geometry(h);
    let d2r_deps2 = (g_p.mean_r - 2.0 * g_0.mean_r + g_m.mean_r) / (h * h);

    let restrict = |full: &DMatrix<f64>| -> DMatrix<f64> {
        DMatrix::<f64>::from_fn(na, na, |r, col| full[(verts_a[r], verts_a[col])])
    };

    let mut rows = Vec::new();
    for &mass in masses {
        for &xi in xis {
            let (x0_f, p0_f, _, _) = scalar_cov_cell24(c, 0.0, mass, xi);
            let (xm_f, pm_f, _, _) = scalar_cov_cell24(c, -h, mass, xi);
            let (xp_f, pp_f, _, _) = scalar_cov_cell24(c, h, mass, xi);
            let (xe_f, pe_f, _, _) = scalar_cov_cell24(c, 0.002, mass, xi);

            let x0 = restrict(&x0_f);
            let p0 = restrict(&p0_f);
            let xm = restrict(&xm_f);
            let pm = restrict(&pm_f);
            let xp = restrict(&xp_f);
            let pp = restrict(&pp_f);
            let xe = restrict(&xe_f);
            let pe = restrict(&pe_f);

            let (m_pi0, m_phi0, _, _, s0) = gaussian_modular_kernels(&x0, &p0);
            let (_, _, _, _, sm) = gaussian_modular_kernels(&xm, &pm);
            let (_, _, _, _, sp) = gaussian_modular_kernels(&xp, &pp);
            let (_, _, _, _, se) = gaussian_modular_kernels(&xe, &pe);

            let ds_deps = (sp - sm) / (2.0 * h);
            let d2s_deps2 = (sp - 2.0 * s0 + sm) / (h * h);
            let ds_darea = if da_deps.abs() > 1e-10 {
                ds_deps / da_deps
            } else {
                0.0
            };
            let d2s_curv_only = d2s_deps2 - ds_darea * d2a_deps2;

            let dk_e =
                0.5 * (&m_pi0 * (&pe - &p0)).trace() + 0.5 * (&m_phi0 * (&xe - &x0)).trace();
            let ds_e = se - s0;
            let first_law_err = if ds_e.abs() > 1e-12 {
                (dk_e - ds_e).abs() / ds_e.abs()
            } else {
                (dk_e - ds_e).abs()
            };

            let dk_p =
                0.5 * (&m_pi0 * (&pp - &p0)).trace() + 0.5 * (&m_phi0 * (&xp - &x0)).trace();
            let rel_ent = dk_p - (sp - s0);

            let f_nl_pi = offdiag_frob_fraction(&m_pi0);
            let f_nl_phi = beyond_nn_frob_fraction(&m_phi0, &adj_a);

            let mut b_sum = 0.0;
            let mut b_cnt = 0usize;
            let mut i_sum = 0.0;
            let mut i_cnt = 0usize;
            for k in 0..na {
                if is_bdry[k] {
                    b_sum += m_pi0[(k, k)];
                    b_cnt += 1;
                } else {
                    i_sum += m_pi0[(k, k)];
                    i_cnt += 1;
                }
            }
            let b_mean = if b_cnt > 0 { b_sum / (b_cnt as f64) } else { 0.0 };
            let i_mean = if i_cnt > 0 {
                i_sum / (i_cnt as f64)
            } else {
                b_mean
            };

            rows.push(ModularMassXiRow {
                mass,
                xi,
                s_a_eps0: s0,
                ds_a_darea_linear: ds_darea,
                d2s_a_deps2_total: d2s_deps2,
                d2s_a_deps2_minus_area_piece: d2s_curv_only,
                first_law_rel_err_eps002: first_law_err,
                rel_entropy_d_eps004: rel_ent,
                rel_entropy_over_eps_sq: rel_ent / (h * h),
                f_nonloc_pi: f_nl_pi,
                f_nonloc_phi_d_ge_2: f_nl_phi,
                beta_boundary_mean: b_mean,
                beta_interior_mean: i_mean,
                beta_interior_over_boundary: if b_mean > 1e-12 { i_mean / b_mean } else { 0.0 },
            });
        }
    }
    (a_0, da_deps, d2a_deps2, d2r_deps2, rows)
}

/// Machine-precision-safe unclamped CFT Bisognano-Wichmann scaling (`L = 8, 12, 16`, `m L = 0.16`,
/// where every Schur eigenvalue `delta_k > 1e-11`, avoiding `f64` roundoff rotation in deep pure modes).
fn audit_cft_bw_scaling() -> Vec<CftScalingRow> {
    let mut rows = Vec::new();
    for &l in &[8usize, 12, 16] {
        let half = l / 2;
        let mass = 0.16_f64 / (l as f64);
        let mut lz = DMatrix::<f64>::zeros(l, l);
        for z in 0..l {
            lz[(z, z)] = 2.0 + mass * mass;
            lz[(z, (z + 1) % l)] = -1.0;
            lz[(z, (z + l - 1) % l)] = -1.0;
        }
        let eig = lz.symmetric_eigen();
        let mut xf = DMatrix::<f64>::zeros(l, l);
        let mut pf = DMatrix::<f64>::zeros(l, l);
        for k in 0..l {
            let lam = eig.eigenvalues[k];
            let col = eig.eigenvectors.column(k);
            let out = &col * col.transpose();
            xf += (0.5 / lam.sqrt()) * &out;
            pf += (0.5 * lam.sqrt()) * &out;
        }
        let (m_pi, m_phi, min_delta) = unclamped_modular_kernels(&xf, &pf, half);
        let beta0 = m_pi[(0, 0)];
        let beta0_cft = (l as f64) * (PI / (l as f64)).sin();
        let beta0_rel = (beta0 - beta0_cft).abs() / beta0_cft;
        let mut max_rel = 0.0_f64;
        for r in 0..half {
            let xr = (r as f64) + 0.5;
            let bcft = (l as f64) * (2.0 * PI * xr / (l as f64)).sin();
            let err = (m_pi[(r, r)] - bcft).abs() / bcft;
            if err > max_rel {
                max_rel = err;
            }
        }
        rows.push(CftScalingRow {
            l_size: l,
            half,
            mass,
            min_delta_eig: min_delta,
            f_nonloc_pi: offdiag_frob_fraction(&m_pi),
            f_nonloc_phi_d_ge_2: far_frac_1d(&m_phi),
            beta0,
            beta0_cft_exact: beta0_cft,
            beta0_rel_err_vs_cft: beta0_rel,
            max_rel_err_vs_cft_sine: max_rel,
        });
    }
    rows
}

fn audit_large_mass_unclamped() -> Vec<LargeMassNonlocRow> {
    let l = 8usize;
    let half = 4usize;
    let mut rows = Vec::new();
    for &mass in &[1.0_f64, 2.0, 4.0, 8.0, 16.0, 32.0] {
        let mut lz = DMatrix::<f64>::zeros(l, l);
        for z in 0..l {
            lz[(z, z)] = 2.0 + mass * mass;
            lz[(z, (z + 1) % l)] = -1.0;
            lz[(z, (z + l - 1) % l)] = -1.0;
        }
        let eig = lz.symmetric_eigen();
        let mut xf = DMatrix::<f64>::zeros(l, l);
        let mut pf = DMatrix::<f64>::zeros(l, l);
        for k in 0..l {
            let lam = eig.eigenvalues[k];
            let col = eig.eigenvectors.column(k);
            let out = &col * col.transpose();
            xf += (0.5 / lam.sqrt()) * &out;
            pf += (0.5 * lam.sqrt()) * &out;
        }
        let (m_pi, m_phi, min_delta) = unclamped_modular_kernels(&xf, &pf, half);
        let fnl_pi = offdiag_frob_fraction(&m_pi);
        let fnl_phi = far_frac_1d(&m_phi);
        rows.push(LargeMassNonlocRow {
            mass,
            min_delta_eig: min_delta,
            f_nonloc_pi_unclamped: fnl_pi,
            f_nonloc_pi_times_m2: fnl_pi * mass * mass,
            f_nonloc_phi_unclamped: fnl_phi,
            beta0_over_4_ln_m_over_m: if mass > 1.01 {
                Some(m_pi[(0, 0)] / (4.0 * mass.ln() / mass))
            } else {
                None
            },
            beta1_over_beta0: m_pi[(1, 1)] / m_pi[(0, 0)],
        });
    }
    rows
}

fn audit_state_weighted_phi4(smoke: bool) -> Vec<StateWeightedPhi4Row> {
    let d = 5usize;
    let dim_a = d * d;
    let dim = dim_a * dim_a;

    let omega_loc = (2.0_f64 + 3.0 * 0.20_f64).sqrt();
    let mut q1 = DMatrix::<f64>::zeros(d, d);
    let mut p1 = DMatrix::<f64>::zeros(d, d);
    for n in 0..(d - 1) {
        let s = ((n + 1) as f64 / 2.0).sqrt();
        q1[(n, n + 1)] = s / omega_loc.sqrt();
        q1[(n + 1, n)] = s / omega_loc.sqrt();
        p1[(n, n + 1)] = -s * omega_loc.sqrt();
        p1[(n + 1, n)] = s * omega_loc.sqrt();
    }
    let q2 = &q1 * &q1;
    let q4 = &q2 * &q2;
    let p2_phys = -(&p1 * &p1);
    let id1 = DMatrix::<f64>::identity(d, d);

    let kron2 = |a: &DMatrix<f64>, b: &DMatrix<f64>| -> DMatrix<f64> {
        let mut m = DMatrix::<f64>::zeros(dim_a, dim_a);
        for r0 in 0..d {
            for c0 in 0..d {
                for r1 in 0..d {
                    for c1 in 0..d {
                        m[(r0 + d * r1, c0 + d * c1)] = a[(r0, c0)] * b[(r1, c1)];
                    }
                }
            }
        }
        m
    };

    let quad_ops = vec![
        kron2(&id1, &id1),
        kron2(&q2, &id1),
        kron2(&id1, &q2),
        kron2(&q1, &q1),
        kron2(&p2_phys, &id1),
        kron2(&id1, &p2_phys),
        -kron2(&p1, &p1),
    ];

    let decode = |idx: usize| -> [usize; 4] {
        [
            idx % d,
            (idx / d) % d,
            (idx / (d * d)) % d,
            (idx / (d * d * d)) % d,
        ]
    };
    let encode = |st: [usize; 4]| -> usize { st[0] + d * (st[1] + d * (st[2] + d * st[3])) };

    let solve = |eps: f64, lam: f64| -> (DMatrix<f64>, DMatrix<f64>, f64) {
        let j_cut = 0.20 * eps.exp();
        let j_int = 0.20 * (-2.0 * eps).exp();
        let m2 = 2.0_f64;
        let deg_w = 2.0 * j_cut + j_int;
        let h1 = 0.5 * &p2_phys + (0.5 * (m2 + deg_w)) * &q2 + (lam / 24.0) * &q4;

        let mut h = DMatrix::<f64>::zeros(dim, dim);
        for s in 0..dim {
            let st = decode(s);
            for site in 0..4 {
                for nn in 0..d {
                    let v = h1[(nn, st[site])];
                    if v.abs() > 1e-15 {
                        let mut st2 = st;
                        st2[site] = nn;
                        h[(encode(st2), s)] += v;
                    }
                }
            }
            let pairs = [
                (0, 1, j_int),
                (2, 3, j_int),
                (0, 2, j_cut),
                (0, 3, j_cut),
                (1, 2, j_cut),
                (1, 3, j_cut),
            ];
            for (a, b, jab) in pairs {
                for na in 0..d {
                    let qa = q1[(na, st[a])];
                    if qa.abs() < 1e-15 {
                        continue;
                    }
                    for nb in 0..d {
                        let qb = q1[(nb, st[b])];
                        if qb.abs() < 1e-15 {
                            continue;
                        }
                        let mut st2 = st;
                        st2[a] = na;
                        st2[b] = nb;
                        h[(encode(st2), s)] -= jab * qa * qb;
                    }
                }
            }
        }
        let hs = 0.5 * (&h + h.transpose());
        let eig = hs.symmetric_eigen();
        let mut min_i = 0usize;
        for i in 1..dim {
            if eig.eigenvalues[i] < eig.eigenvalues[min_i] {
                min_i = i;
            }
        }
        let psi = eig.eigenvectors.column(min_i);
        let mut rho_a = DMatrix::<f64>::zeros(dim_a, dim_a);
        for b in 0..dim_a {
            for a1 in 0..dim_a {
                let v1 = psi[a1 + dim_a * b];
                for a2 in 0..dim_a {
                    rho_a[(a1, a2)] += v1 * psi[a2 + dim_a * b];
                }
            }
        }
        let rs = 0.5 * (&rho_a + rho_a.transpose());
        let er = rs.clone().symmetric_eigen();
        let mut s_a = 0.0;
        let mut k_a = DMatrix::<f64>::zeros(dim_a, dim_a);
        for k in 0..dim_a {
            let ev = er.eigenvalues[k].max(1e-15);
            if er.eigenvalues[k] > 1e-14 {
                s_a -= ev * ev.ln();
            }
            let col = er.eigenvectors.column(k);
            k_a += (-ev.ln()) * (&col * col.transpose());
        }
        (rs, k_a, s_a)
    };

    let lambdas: &[f64] = if smoke {
        &[0.0, 0.5, 1.0]
    } else {
        &[0.0, 0.25, 0.50, 1.00, 2.00, 4.00]
    };

    let mut rows = Vec::new();
    for &lam in lambdas {
        let (rho0, k0, s0) = solve(0.0, lam);
        let ip_rho = |a: &DMatrix<f64>, b: &DMatrix<f64>| -> f64 {
            0.5 * ((&rho0 * a * b).trace() + (&rho0 * b * a).trace())
        };

        let mut onb: Vec<DMatrix<f64>> = Vec::new();
        for op in &quad_ops {
            let mut v = op.clone();
            for u in &onb {
                let c = ip_rho(&v, u);
                v -= c * u;
            }
            let nrm = ip_rho(&v, &v).max(0.0).sqrt();
            if nrm > 1e-10 {
                onb.push(v / nrm);
            }
        }
        let mean_k = ip_rho(&k0, &onb[0]);
        let k0_c = &k0 - mean_k * &onb[0];
        let var_k = ip_rho(&k0_c, &k0_c);
        let mut proj_var = 0.0;
        for u in onb.iter().skip(1) {
            let c = ip_rho(&k0_c, u);
            proj_var += c * c;
        }
        let non_gauss_defect = ((var_k - proj_var).max(0.0) / var_k).sqrt();

        let (rho_e1, _, s_e1) = solve(0.01, lam);
        let ds1 = s_e1 - s0;
        let dk1 = (&k0 * (&rho_e1 - &rho0)).trace();
        let err1 = (dk1 - ds1).abs() / ds1.abs();

        let (rho_e5, _, s_e5) = solve(0.05, lam);
        let d_rel = (&k0 * (&rho_e5 - &rho0)).trace() - (s_e5 - s0);

        rows.push(StateWeightedPhi4Row {
            lambda_phi4: lam,
            s_a_exact: s0,
            var_k_total: var_k,
            state_weighted_non_gauss_defect: non_gauss_defect,
            defect_over_lambda: if lam > 1e-12 {
                Some(non_gauss_defect / lam)
            } else {
                None
            },
            d_rel_eps005: d_rel,
            first_law_err_eps001: err1,
        });
    }
    rows
}

pub fn run_modular_jacobson_audit(smoke: bool) -> ModularJacobsonAudit {
    let c = Cell24Boundary::build();

    let mut ball_a = [false; 24];
    let v0 = c.vertices[0];
    for i in 0..24 {
        let dot = c.vertices[i][0] * v0[0]
            + c.vertices[i][1] * v0[1]
            + c.vertices[i][2] * v0[2]
            + c.vertices[i][3] * v0[3];
        if dot >= 1 {
            ball_a[i] = true;
        }
    }

    let mut hemi_a = [false; 24];
    for (i, v) in c.vertices.iter().enumerate() {
        if v[0] > 0 || (v[0] == 0 && v[1] > 0) || (v[0] == 0 && v[1] == 0 && v[2] > 0) {
            hemi_a[i] = true;
        }
    }

    let ball_masses: &[f64] = if smoke {
        &[0.05, 1.0, 5.0]
    } else {
        &[0.05, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0]
    };
    let hemi_masses: &[f64] = if smoke {
        &[0.1, 1.0]
    } else {
        &[0.1, 0.5, 1.0, 2.0, 5.0]
    };
    let xis = [0.0, 1.0 / 6.0, 0.5];

    let (a0, da, d2a, d2r, ball_rows) = sweep_cell24_cut(&c, &ball_a, ball_masses, &xis);
    let (_, _, _, _, hemi_rows) = sweep_cell24_cut(&c, &hemi_a, hemi_masses, &xis);
    let cft_rows = audit_cft_bw_scaling();
    let large_m_rows = audit_large_mass_unclamped();
    let phi4_rows = audit_state_weighted_phi4(smoke);

    ModularJacobsonAudit {
        cell24_ball_cut_area_eps0: a0,
        cell24_ball_da_deps: da,
        cell24_ball_d2a_deps2: d2a,
        cell24_ball_d2r_deps2: d2r,
        cell24_ball_mass_xi_sweep: ball_rows,
        cell24_hemisphere_mass_xi_sweep: hemi_rows,
        cft_bw_continuum_scaling: cft_rows,
        large_mass_unclamped_scaling: large_m_rows,
        state_weighted_phi4_audit: phi4_rows,
    }
}
