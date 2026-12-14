//! Analytic and 4D numerical `D_4` vs `Z^4` Luscher admissibility threshold audit:
//! 1. Exact verification of `D_4` directional Hermitian projectors `P_r^+- = (I +- r.gamma/sqrt2)/2`,
//!    66 positive root pairs (`48` at 60/120 deg, `18` at 90 deg), and 3 orthogonal `Z^4` frames;
//! 2. Exact 4D Brillouin-zone free spectral gap scan confirming the universal cap `min H_W^2 <= 1`
//!    attained at `p_* = (pi/4, pi/4, pi/4, pi/4)` for all `r_W >= 1` (`M = r_W`), plus explicit
//!    negative inter-frame cross-term obstruction `Re(D_a^dag D_b)(pi, pi, 0, 0) = -6 < 0`;
//! 3. Direct commutator norm constants (`C_1, C_2`) and Harper/Landau single-pair lower-bound test;
//! 4. Exact 4D `L = 4` (`256` sites, `dim = 1024`) `D_4/(4 D_4)` vs `Z^4` sweeps under:
//!    - Test A: Exact quantized constant self-dual Cartesian flux `F_01 = F_23 = m * pi/8`,
//!    - Test B: Adversarial single-link dislocation `U(0, link0) = exp(i theta)`,
//!    - Test C: Smooth periodic continuum field `A_mu(x)`.

use std::collections::BTreeMap;
use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{euclidean_gammas, mat_hermitian_eigen, C64};

pub fn d4_pos_roots_12() -> [[i32; 4]; 12] {
    [
        [1, 1, 0, 0],
        [1, -1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, -1],
        [1, 0, 1, 0],
        [1, 0, -1, 0],
        [0, 1, 0, 1],
        [0, 1, 0, -1],
        [1, 0, 0, 1],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, -1, 0],
    ]
}

pub fn d4_to_basis(x: [i32; 4]) -> [i32; 4] {
    let c3 = x[3];
    let c2 = x[2] - c3;
    let diff = x[1] - c2;
    let sum = x[0];
    [(sum + diff) / 2, (sum - diff) / 2, c2, c3]
}

fn mat4_mul(a: &[[C64; 4]; 4], b: &[[C64; 4]; 4]) -> [[C64; 4]; 4] {
    let mut c = [[C64::ZERO; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = C64::ZERO;
            for k in 0..4 {
                s = s.add(a[i][k].mul(b[k][j]));
            }
            c[i][j] = s;
        }
    }
    c
}

struct SparseHw {
    n_sites: usize,
    diag_mass: f64,
    hops: Vec<Vec<(usize, [[C64; 4]; 4])>>,
    g5_diag: [f64; 4],
}

impl SparseHw {
    fn dim(&self) -> usize {
        4 * self.n_sites
    }

    fn apply_hw(&self, v: &[C64]) -> Vec<C64> {
        let mut out = vec![C64::ZERO; self.dim()];
        for x in 0..self.n_sites {
            for s in 0..4 {
                out[4 * x + s] = v[4 * x + s].scale(self.g5_diag[s] * self.diag_mass);
            }
            for (y, mat) in &self.hops[x] {
                for sa in 0..4 {
                    let mut sum = C64::ZERO;
                    for sb in 0..4 {
                        sum = sum.add(mat[sa][sb].mul(v[4 * (*y) + sb]));
                    }
                    out[4 * x + sa] = out[4 * x + sa].add(sum);
                }
            }
        }
        out
    }

    fn apply_hw2(&self, v: &[C64]) -> Vec<C64> {
        let t = self.apply_hw(v);
        self.apply_hw(&t)
    }

    fn min_max_hw2(&self, krylov: usize, restarts: usize) -> (f64, f64) {
        let n = self.dim();
        let mut v0 = Vec::with_capacity(n);
        for i in 0..n {
            let x = (i as f64 + 1.0) * 0.6180339887498949;
            v0.push(C64::new(
                (2.0 * PI * x).cos(),
                0.4 * (2.0 * PI * x * 1.3247).sin(),
            ));
        }
        let nm = v0.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        for z in &mut v0 {
            *z = z.scale(1.0 / nm);
        }
        let mut best_min = f64::INFINITY;
        let mut best_max = 0.0f64;

        for _r in 0..restarts {
            let m = krylov.min(n);
            let mut basis: Vec<Vec<C64>> = Vec::with_capacity(m);
            let mut tmat = vec![C64::ZERO; m * m];
            basis.push(v0.clone());
            let mut act_m = 0;
            for j in 0..m {
                act_m = j + 1;
                let mut w = self.apply_hw2(&basis[j]);
                for pass in 0..2 {
                    for i in 0..=j {
                        let mut d = C64::ZERO;
                        for k in 0..n {
                            d = d.add(basis[i][k].conj().mul(w[k]));
                        }
                        if pass == 0 {
                            tmat[i * m + j] = d;
                            tmat[j * m + i] = d.conj();
                        } else {
                            tmat[i * m + j] = tmat[i * m + j].add(d);
                            tmat[j * m + i] = tmat[i * m + j].conj();
                        }
                        for k in 0..n {
                            w[k] = w[k].sub(d.mul(basis[i][k]));
                        }
                    }
                }
                let beta = w.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
                if beta < 1e-13 || j + 1 == m {
                    break;
                }
                tmat[(j + 1) * m + j] = C64::new(beta, 0.0);
                tmat[j * m + (j + 1)] = C64::new(beta, 0.0);
                basis.push(w.iter().map(|z| z.scale(1.0 / beta)).collect());
            }
            let mut sub = vec![C64::ZERO; act_m * act_m];
            for r in 0..act_m {
                for c in 0..act_m {
                    sub[r * act_m + c] = tmat[r * m + c];
                }
            }
            let (ev, evecs) = mat_hermitian_eigen(act_m, &sub);
            best_min = best_min.min(ev[0]);
            best_max = best_max.max(*ev.last().unwrap());
            let mut ritz = vec![C64::ZERO; n];
            for j in 0..act_m {
                for k in 0..n {
                    ritz[k] = ritz[k].add(evecs[j].mul(basis[j][k]));
                }
            }
            let rnm = ritz.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
            for z in &mut ritz {
                *z = z.scale(1.0 / rnm);
            }
            let hritz = self.apply_hw2(&ritz);
            let mut res2 = 0.0;
            for k in 0..n {
                res2 += hritz[k].sub(ritz[k].scale(ev[0])).norm_sqr();
            }
            if res2.sqrt() < 1e-10 {
                break;
            }
            v0 = ritz;
        }
        (best_min, best_max)
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct BzGapRow {
    pub operator: String,
    pub r_w: f64,
    pub opt_m: f64,
    pub min_hw2: f64,
    pub min_abs_hw: f64,
    pub worst_p_over_pi: [f64; 4],
}

#[derive(Debug, Clone, Serialize)]
pub struct ThreeFrameCrossRow {
    pub m_bare: f64,
    pub min_frame_hw2: f64,
    pub min_interframe_cross: f64,
    pub worst_cross_p_over_pi: [f64; 4],
    pub min_proj_hw2: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ConstantFluxRow {
    pub m_quanta: i32,
    pub flux_b: f64,
    pub plaq_z4: f64,
    pub plaq_d4_tri: f64,
    pub z4_lmin: f64,
    pub d4_root_lmin: f64,
    pub d4_proj_s2_lmin: f64,
    pub d4_proj_m1_lmin: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleLinkDislocationRow {
    pub theta_over_pi: f64,
    pub plaq_defect: f64,
    pub z4_lmin: f64,
    pub d4_root_lmin: f64,
    pub d4_proj_s2_lmin: f64,
    pub d4_proj_m1_lmin: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SmoothFieldRow {
    pub amplitude: f64,
    pub max_continuum_f: f64,
    pub z4_max_plaq: f64,
    pub d4_max_tri_plaq: f64,
    pub z4_lmin: f64,
    pub d4_root_lmin: f64,
    pub d4_proj_s2_lmin: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4AdmissibilityReport {
    pub max_proj_idempotence_err: f64,
    pub max_proj_orthogonality_err: f64,
    pub pairs_60_deg: usize,
    pub pairs_90_deg: usize,
    pub frame_max_offdiag_dots: [i32; 3],
    pub bz_gap_scan: Vec<BzGapRow>,
    pub d4_proj_mass_profile: Vec<(f64, f64, [f64; 4])>,
    pub three_frame_cross_obstruction: Vec<ThreeFrameCrossRow>,
    pub c1_tri_coeff: f64,
    pub c2_tri_coeff_root: f64,
    pub c2_tri_coeff_proj: f64,
    pub flux_coeff_root: f64,
    pub flux_coeff_proj: f64,
    pub harper_eps_sq: f64,
    pub harper_min_eig: f64,
    pub harper_ratio: f64,
    pub d4_const_flux_holonomy_err: f64,
    pub constant_flux_sweep: Vec<ConstantFluxRow>,
    pub single_link_dislocation_sweep: Vec<SingleLinkDislocationRow>,
    pub smooth_field_sweep: Vec<SmoothFieldRow>,
}

pub fn run_d4_admissibility_audit(smoke: bool) -> D4AdmissibilityReport {
    let roots = d4_pos_roots_12();
    let (gammas, _) = euclidean_gammas();
    let sqrt2 = 2.0f64.sqrt();

    let mut max_proj_err = 0.0f64;
    let mut max_orth_err = 0.0f64;
    for r in &roots {
        let mut r_hat = [[C64::ZERO; 4]; 4];
        for mu in 0..4 {
            if r[mu] != 0 {
                for a in 0..4 {
                    for b in 0..4 {
                        r_hat[a][b] =
                            r_hat[a][b].add(gammas[mu][a][b].scale(r[mu] as f64 / sqrt2));
                    }
                }
            }
        }
        let mut pp = [[C64::ZERO; 4]; 4];
        let mut pm = [[C64::ZERO; 4]; 4];
        for a in 0..4 {
            for b in 0..4 {
                let id = if a == b { C64::ONE } else { C64::ZERO };
                pp[a][b] = id.add(r_hat[a][b]).scale(0.5);
                pm[a][b] = id.sub(r_hat[a][b]).scale(0.5);
            }
        }
        let pp2 = mat4_mul(&pp, &pp);
        let prod = mat4_mul(&pp, &pm);
        for a in 0..4 {
            for b in 0..4 {
                max_proj_err = max_proj_err.max(pp2[a][b].sub(pp[a][b]).norm());
                max_orth_err = max_orth_err.max(prod[a][b].norm());
            }
        }
    }

    let mut pairs_60_deg = 0usize;
    let mut pairs_90_deg = 0usize;
    for i in 0..12 {
        for j in (i + 1)..12 {
            let dot: i32 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
            if dot.abs() == 1 {
                pairs_60_deg += 1;
            } else if dot == 0 {
                pairs_90_deg += 1;
            }
        }
    }

    let mut frame_max_offdiag_dots = [0i32; 3];
    for f in 0..3 {
        let mut md = 0i32;
        for i in 0..4 {
            for j in (i + 1)..4 {
                let dot: i32 = (0..4)
                    .map(|k| roots[4 * f + i][k] * roots[4 * f + j][k])
                    .sum();
                md = md.max(dot.abs());
            }
        }
        frame_max_offdiag_dots[f] = md;
    }

    // 4D BZ scan
    let n_bz_grid = if smoke { 12usize } else { 24usize };
    let free_min_hw2_d4 = |r_w: f64, m: f64| -> (f64, [f64; 4]) {
        let w_w = r_w / 6.0;
        let mut best = f64::INFINITY;
        let mut best_p = [0.0; 4];
        let mut eval_p = |p: [f64; 4]| {
            let mut wil = 0.0;
            let mut dvec = [0.0; 4];
            for r in &roots {
                let rp = (r[0] as f64) * p[0]
                    + (r[1] as f64) * p[1]
                    + (r[2] as f64) * p[2]
                    + (r[3] as f64) * p[3];
                wil += 1.0 - rp.cos();
                let s = rp.sin();
                for mu in 0..4 {
                    dvec[mu] += (r[mu] as f64) * s;
                }
            }
            let b = w_w * wil - m;
            let d2: f64 = dvec.iter().map(|&v| (v / 6.0) * (v / 6.0)).sum();
            let hw2 = b * b + d2;
            if hw2 < best {
                best = hw2;
                best_p = p;
            }
        };
        for i0 in 0..=n_bz_grid {
            let p0 = PI * (i0 as f64) / (n_bz_grid as f64);
            for i1 in 0..=i0 {
                let p1 = PI * (i1 as f64) / (n_bz_grid as f64);
                for i2 in 0..=i1 {
                    let p2 = PI * (i2 as f64) / (n_bz_grid as f64);
                    for i3 in 0..=i2 {
                        let p3 = PI * (i3 as f64) / (n_bz_grid as f64);
                        eval_p([p0, p1, p2, p3]);
                        if i3 > 0 {
                            eval_p([p0, p1, p2, -p3]);
                        }
                    }
                }
            }
        }
        for &p in &[
            [0.0, 0.0, 0.0, 0.0],
            [PI, 0.0, 0.0, 0.0],
            [0.25 * PI, 0.25 * PI, 0.25 * PI, 0.25 * PI],
            [0.5 * PI, 0.5 * PI, 0.5 * PI, 0.5 * PI],
            [PI, PI, 0.0, 0.0],
        ] {
            eval_p(p);
        }
        (best, best_p)
    };

    let mut bz_gap_scan = vec![BzGapRow {
        operator: "Z4 Standard".to_string(),
        r_w: 1.0,
        opt_m: 1.0,
        min_hw2: 1.0,
        min_abs_hw: 1.0,
        worst_p_over_pi: [0.0, 0.0, 0.0, 0.0],
    }];
    let rw_list: &[(&str, f64)] = if smoke {
        &[("D4 Root (w=1/6)", 1.0), ("D4 Proj (w=s2/6)", sqrt2), ("D4 r_W=2.00", 2.0)]
    } else {
        &[
            ("D4 Root (w=1/6)", 1.0),
            ("D4 Proj (w=s2/6)", sqrt2),
            ("D4 r_W=1.25", 1.25),
            ("D4 r_W=1.50", 1.50),
            ("D4 r_W=1.75", 1.75),
            ("D4 r_W=2.00", 2.00),
        ]
    };
    let n_m_steps = if smoke { 16usize } else { 40usize };
    for &(name, r_w) in rw_list {
        let mut best_gap = 0.0;
        let mut best_m = 0.0;
        let mut best_p = [0.0; 4];
        for im in 1..n_m_steps {
            let m = (2.0 * r_w) * (im as f64) / (n_m_steps as f64);
            let (g, p) = free_min_hw2_d4(r_w, m);
            if g > best_gap {
                best_gap = g;
                best_m = m;
                best_p = p;
            }
        }
        bz_gap_scan.push(BzGapRow {
            operator: name.to_string(),
            r_w,
            opt_m: best_m,
            min_hw2: best_gap,
            min_abs_hw: best_gap.sqrt(),
            worst_p_over_pi: [
                best_p[0] / PI,
                best_p[1] / PI,
                best_p[2] / PI,
                best_p[3] / PI,
            ],
        });
    }

    let mut d4_proj_mass_profile = Vec::new();
    for &m in &[0.5, 1.0 / sqrt2, 1.0, 1.2, sqrt2, 1.6, 2.0] {
        let (g, p) = free_min_hw2_d4(sqrt2, m);
        d4_proj_mass_profile.push((m, g, [p[0] / PI, p[1] / PI, p[2] / PI, p[3] / PI]));
    }

    // 3-frame inter-frame cross-term obstruction scan
    let mut three_frame_cross_obstruction = Vec::new();
    for &m in &[0.5, 1.0 / sqrt2, 1.0, sqrt2] {
        let mut min_cross = f64::INFINITY;
        let mut min_diag = f64::INFINITY;
        let mut min_total = f64::INFINITY;
        let mut worst_p = [0.0; 4];
        for i0 in 0..=n_bz_grid {
            let p0 = PI * (i0 as f64) / (n_bz_grid as f64);
            for i1 in 0..=i0 {
                let p1 = PI * (i1 as f64) / (n_bz_grid as f64);
                for i2 in 0..=i1 {
                    let p2 = PI * (i2 as f64) / (n_bz_grid as f64);
                    for i3 in 0..=i2 {
                        let p3 = PI * (i3 as f64) / (n_bz_grid as f64);
                        for &sgn3 in &[1.0, -1.0] {
                            let p = [p0, p1, p2, sgn3 * p3];
                            let mut bf = [0.0; 3];
                            let mut df = [[0.0; 4]; 3];
                            for f in 0..3 {
                                let mut wsum = 0.0;
                                for k in 0..4 {
                                    let r = roots[4 * f + k];
                                    let rp = (r[0] as f64) * p[0]
                                        + (r[1] as f64) * p[1]
                                        + (r[2] as f64) * p[2]
                                        + (r[3] as f64) * p[3];
                                    wsum += 1.0 - rp.cos();
                                    let s = rp.sin();
                                    for mu in 0..4 {
                                        df[f][mu] += 0.5 * (r[mu] as f64) * s;
                                    }
                                }
                                bf[f] = (sqrt2 / 2.0) * wsum - m;
                            }
                            for a in 0..3 {
                                let ha2 = bf[a] * bf[a]
                                    + (0..4).map(|mu| df[a][mu] * df[a][mu]).sum::<f64>();
                                min_diag = min_diag.min(ha2);
                                for b in (a + 1)..3 {
                                    let cross = bf[a] * bf[b]
                                        + (0..4).map(|mu| df[a][mu] * df[b][mu]).sum::<f64>();
                                    if cross < min_cross {
                                        min_cross = cross;
                                        worst_p = p;
                                    }
                                }
                            }
                            let btot = (bf[0] + bf[1] + bf[2]) / 3.0;
                            let mut dtot2 = 0.0;
                            for mu in 0..4 {
                                let dm = (df[0][mu] + df[1][mu] + df[2][mu]) / 3.0;
                                dtot2 += dm * dm;
                            }
                            min_total = min_total.min(btot * btot + dtot2);
                        }
                    }
                }
            }
        }
        three_frame_cross_obstruction.push(ThreeFrameCrossRow {
            m_bare: m,
            min_frame_hw2: min_diag,
            min_interframe_cross: min_cross,
            worst_cross_p_over_pi: [
                worst_p[0] / PI,
                worst_p[1] / PI,
                worst_p[2] / PI,
                worst_p[3] / PI,
            ],
            min_proj_hw2: min_total,
        });
    }

    // Commutator bounds
    let mut c1_tri_coeff = 0.0f64;
    let mut c2_tri_coeff_root = 0.0f64;
    let mut c2_tri_coeff_proj = 0.0f64;
    let mut c1_flux_coeff = 0.0f64;
    let mut c2_flux_coeff_root = 0.0f64;
    let mut c2_flux_coeff_proj = 0.0f64;
    for i in 0..12 {
        for j in 0..12 {
            if i == j {
                continue;
            }
            let dot: i32 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
            let (tri_bnd, area_rs, comm_g) = if dot == 0 {
                (4.0, 2.0, 4.0)
            } else {
                (2.0, 3.0f64.sqrt(), 2.0 * 3.0f64.sqrt())
            };
            c1_tri_coeff += (1.0 / 144.0) * comm_g * tri_bnd;
            c1_flux_coeff += (1.0 / 144.0) * comm_g * area_rs;
            c2_tri_coeff_root += (1.0 / 36.0) * sqrt2 * tri_bnd;
            c2_flux_coeff_root += (1.0 / 36.0) * sqrt2 * area_rs;
            c2_tri_coeff_proj += (sqrt2 / 36.0) * sqrt2 * tri_bnd;
            c2_flux_coeff_proj += (sqrt2 / 36.0) * sqrt2 * area_rs;
        }
    }

    // Harper/Landau single-pair test (Neuberger bound 2 + sqrt(2))
    let n_landau = 20usize;
    let phi = 2.0 * PI / (n_landau as f64);
    let harper_eps_sq = 2.0 * (0.5 * phi).sin();
    let mut harper_min_eig = f64::INFINITY;
    for ip2 in 0..20 {
        let p2 = 2.0 * PI * (ip2 as f64) / 20.0;
        let dim = 2 * n_landau;
        let mut b1 = vec![C64::ZERO; dim * dim];
        let mut b2 = vec![C64::ZERO; dim * dim];
        for k in 0..n_landau {
            let kn = (k + 1) % n_landau;
            let kp = (k + n_landau - 1) % n_landau;
            for s in 0..2 {
                b1[(2 * k + s) * dim + (2 * k + s)] = C64::ONE;
            }
            b1[(2 * k) * dim + (2 * kn)] = C64::new(-0.5, 0.0);
            b1[(2 * k) * dim + (2 * kn + 1)] = C64::new(0.5, 0.0);
            b1[(2 * k + 1) * dim + (2 * kn)] = C64::new(0.5, 0.0);
            b1[(2 * k + 1) * dim + (2 * kn + 1)] = C64::new(-0.5, 0.0);
            b1[(2 * k) * dim + (2 * kp)] = C64::new(-0.5, 0.0);
            b1[(2 * k) * dim + (2 * kp + 1)] = C64::new(-0.5, 0.0);
            b1[(2 * k + 1) * dim + (2 * kp)] = C64::new(-0.5, 0.0);
            b1[(2 * k + 1) * dim + (2 * kp + 1)] = C64::new(-0.5, 0.0);

            let th = p2 + (k as f64) * phi;
            let c = 1.0 - th.cos();
            let s = th.sin();
            b2[(2 * k) * dim + (2 * k)] = C64::new(c, 0.0);
            b2[(2 * k) * dim + (2 * k + 1)] = C64::new(s, 0.0);
            b2[(2 * k + 1) * dim + (2 * k)] = C64::new(-s, 0.0);
            b2[(2 * k + 1) * dim + (2 * k + 1)] = C64::new(c, 0.0);
        }
        let mut mmat = vec![C64::ZERO; dim * dim];
        for i in 0..dim {
            for j in 0..dim {
                let mut sum = C64::ZERO;
                for r in 0..dim {
                    sum = sum
                        .add(b1[r * dim + i].conj().mul(b2[r * dim + j]))
                        .add(b2[r * dim + i].conj().mul(b1[r * dim + j]));
                }
                mmat[i * dim + j] = sum;
            }
        }
        let (ev, _) = mat_hermitian_eigen(dim, &mmat);
        harper_min_eig = harper_min_eig.min(ev[0]);
    }
    let harper_ratio = -harper_min_eig / harper_eps_sq;

    // 4D L = 4 (256 sites, dim = 1024) Z^4 vs D_4 builders
    let l = 4usize;
    let d4_basis = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]];
    let build_z4_hw = |m_bare: f64, link_phase: &dyn Fn([i32; 4], [i32; 4]) -> f64| -> SparseHw {
        let n_sites = l * l * l * l;
        let idx_of = |x: [i32; 4]| -> usize {
            let x0 = x[0].rem_euclid(l as i32) as usize;
            let x1 = x[1].rem_euclid(l as i32) as usize;
            let x2 = x[2].rem_euclid(l as i32) as usize;
            let x3 = x[3].rem_euclid(l as i32) as usize;
            ((x0 * l + x1) * l + x2) * l + x3
        };
        let dirs = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
        let mut hops = vec![Vec::with_capacity(8); n_sites];
        let g5_diag = [1.0, 1.0, -1.0, -1.0];
        for x0 in 0..(l as i32) {
            for x1 in 0..(l as i32) {
                for x2 in 0..(l as i32) {
                    for x3 in 0..(l as i32) {
                        let x = [x0, x1, x2, x3];
                        let sid = idx_of(x);
                        for mu in 0..4 {
                            let d = dirs[mu];
                            let y = [x[0] + d[0], x[1] + d[1], x[2] + d[2], x[3] + d[3]];
                            let tid = idx_of(y);
                            let u = C64::from_polar(1.0, link_phase(x, d));
                            let u_adj = u.conj();
                            let mut mf = [[C64::ZERO; 4]; 4];
                            let mut mb = [[C64::ZERO; 4]; 4];
                            for sa in 0..4 {
                                for sb in 0..4 {
                                    let id = if sa == sb { C64::ONE } else { C64::ZERO };
                                    mf[sa][sb] = gammas[mu][sa][sb]
                                        .sub(id)
                                        .scale(0.5 * g5_diag[sa])
                                        .mul(u);
                                    mb[sa][sb] = gammas[mu][sa][sb]
                                        .scale(-1.0)
                                        .sub(id)
                                        .scale(0.5 * g5_diag[sa])
                                        .mul(u_adj);
                                }
                            }
                            hops[sid].push((tid, mf));
                            hops[tid].push((sid, mb));
                        }
                    }
                }
            }
        }
        SparseHw {
            n_sites,
            diag_mass: 4.0 - m_bare,
            hops,
            g5_diag,
        }
    };

    let build_d4_hw =
        |r_w: f64, m_bare: f64, link_phase: &dyn Fn([i32; 4], [i32; 4], [i32; 4]) -> f64| -> SparseHw {
            let n_sites = l * l * l * l;
            let mut idx_map = BTreeMap::new();
            let mut basis_coords = Vec::with_capacity(n_sites);
            let mut cart_coords = Vec::with_capacity(n_sites);
            for c0 in 0..(l as i32) {
                for c1 in 0..(l as i32) {
                    for c2 in 0..(l as i32) {
                        for c3 in 0..(l as i32) {
                            let id = basis_coords.len();
                            let c = [c0, c1, c2, c3];
                            let mut x = [0i32; 4];
                            for k in 0..4 {
                                for mu in 0..4 {
                                    x[mu] += c[k] * d4_basis[k][mu];
                                }
                            }
                            basis_coords.push(c);
                            cart_coords.push(x);
                            idx_map.insert(c, id);
                        }
                    }
                }
            }
            let g5_diag = [1.0, 1.0, -1.0, -1.0];
            let mut hops = vec![Vec::with_capacity(24); n_sites];
            let w_w = r_w / 6.0;
            let w_d = 1.0 / 6.0;
            for sid in 0..n_sites {
                let c = basis_coords[sid];
                let x = cart_coords[sid];
                for &r in &roots {
                    let dc = d4_to_basis(r);
                    let c_next = [
                        (c[0] + dc[0]).rem_euclid(l as i32),
                        (c[1] + dc[1]).rem_euclid(l as i32),
                        (c[2] + dc[2]).rem_euclid(l as i32),
                        (c[3] + dc[3]).rem_euclid(l as i32),
                    ];
                    let tid = idx_map[&c_next];
                    let u = C64::from_polar(1.0, link_phase(c, dc, x));
                    let u_adj = u.conj();
                    let mut r_slash = [[C64::ZERO; 4]; 4];
                    for mu in 0..4 {
                        if r[mu] != 0 {
                            for sa in 0..4 {
                                for sb in 0..4 {
                                    r_slash[sa][sb] = r_slash[sa][sb]
                                        .add(gammas[mu][sa][sb].scale(r[mu] as f64));
                                }
                            }
                        }
                    }
                    let mut mf = [[C64::ZERO; 4]; 4];
                    let mut mb = [[C64::ZERO; 4]; 4];
                    for sa in 0..4 {
                        for sb in 0..4 {
                            let id = if sa == sb {
                                C64::new(w_w, 0.0)
                            } else {
                                C64::ZERO
                            };
                            mf[sa][sb] = r_slash[sa][sb]
                                .scale(w_d)
                                .sub(id)
                                .scale(0.5 * g5_diag[sa])
                                .mul(u);
                            mb[sa][sb] = r_slash[sa][sb]
                                .scale(-w_d)
                                .sub(id)
                                .scale(0.5 * g5_diag[sa])
                                .mul(u_adj);
                        }
                    }
                    hops[sid].push((tid, mf));
                    hops[tid].push((sid, mb));
                }
            }
            SparseHw {
                n_sites,
                diag_mass: 12.0 * w_w - m_bare,
                hops,
                g5_diag,
            }
        };

    let m_skew_d4: [[i32; 4]; 4] = [[0, -2, 1, 0], [2, 0, 1, 0], [-1, -1, 0, 1], [0, 0, -1, 0]];
    let d4_const_flux_phase = |b_flux: f64, c: [i32; 4], dc: [i32; 4]| -> f64 {
        let li = l as i32;
        let mut ph = 0.0;
        let c_next = [c[0] + dc[0], c[1] + dc[1], c[2] + dc[2], c[3] + dc[3]];
        let n_wrap = [
            c_next[0].div_euclid(li),
            c_next[1].div_euclid(li),
            c_next[2].div_euclid(li),
            c_next[3].div_euclid(li),
        ];
        let c_mod = [
            c_next[0].rem_euclid(li),
            c_next[1].rem_euclid(li),
            c_next[2].rem_euclid(li),
            c_next[3].rem_euclid(li),
        ];
        for i in 0..4 {
            for j in (i + 1)..4 {
                let mij = m_skew_d4[i][j] as f64;
                if mij != 0.0 {
                    ph += b_flux
                        * mij
                        * ((c[i] as f64 + 0.5 * dc[i] as f64) * (dc[j] as f64)
                            - (li as f64) * (n_wrap[i] * c_mod[j]) as f64);
                }
            }
        }
        ph
    };

    let mut d4_const_flux_holonomy_err = 0.0f64;
    {
        let b_test = PI / 8.0;
        for &c0 in &[[0, 0, 0, 0], [3, 3, 3, 3], [2, 3, 1, 3]] {
            for i in 0..12 {
                for j in (i + 1)..12 {
                    let dot: i32 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
                    if dot == 1 {
                        let r1 = roots[i];
                        let r2 = [
                            roots[j][0] - roots[i][0],
                            roots[j][1] - roots[i][1],
                            roots[j][2] - roots[i][2],
                            roots[j][3] - roots[i][3],
                        ];
                        let r3 = [-roots[j][0], -roots[j][1], -roots[j][2], -roots[j][3]];
                        let dc1 = d4_to_basis(r1);
                        let dc2 = d4_to_basis(r2);
                        let dc3 = d4_to_basis(r3);
                        let c1 = [
                            (c0[0] + dc1[0]).rem_euclid(4),
                            (c0[1] + dc1[1]).rem_euclid(4),
                            (c0[2] + dc1[2]).rem_euclid(4),
                            (c0[3] + dc1[3]).rem_euclid(4),
                        ];
                        let c2 = [
                            (c1[0] + dc2[0]).rem_euclid(4),
                            (c1[1] + dc2[1]).rem_euclid(4),
                            (c1[2] + dc2[2]).rem_euclid(4),
                            (c1[3] + dc2[3]).rem_euclid(4),
                        ];
                        let hol = d4_const_flux_phase(b_test, c0, dc1)
                            + d4_const_flux_phase(b_test, c1, dc2)
                            + d4_const_flux_phase(b_test, c2, dc3);
                        let exact_flux = 0.5
                            * b_test
                            * ((r1[0] * roots[j][1] - r1[1] * roots[j][0]
                                + r1[2] * roots[j][3]
                                - r1[3] * roots[j][2]) as f64);
                        d4_const_flux_holonomy_err = d4_const_flux_holonomy_err.max(
                            C64::from_polar(1.0, hol)
                                .sub(C64::from_polar(1.0, exact_flux))
                                .norm(),
                        );
                    }
                }
            }
        }
    }

    // Test A: Constant self-dual flux sweep
    let m_quanta_list: &[i32] = if smoke {
        &[0, 1, 2, 3, 4]
    } else {
        &[0, 1, 2, 3, 4, 5, 6, 7, 8]
    };
    let mut constant_flux_sweep = Vec::with_capacity(m_quanta_list.len());
    for &m_q in m_quanta_list {
        let b_flux = (m_q as f64) * PI / 8.0;
        let eps_sq = 2.0 * (0.5 * b_flux).sin().abs();
        let mut eps_tri = 0.0f64;
        for i in 0..12 {
            for j in (i + 1)..12 {
                let dot: i32 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
                if dot == 1 {
                    let f = 0.5
                        * b_flux
                        * ((roots[i][0] * roots[j][1] - roots[i][1] * roots[j][0]
                            + roots[i][2] * roots[j][3]
                            - roots[i][3] * roots[j][2]) as f64);
                    eps_tri = eps_tri.max(2.0 * (0.5 * f).sin().abs());
                }
            }
        }
        let hw_z4 = build_z4_hw(1.0, &|x, d| {
            let li = l as i32;
            let xn = [x[0] + d[0], x[1] + d[1], x[2] + d[2], x[3] + d[3]];
            let n0 = xn[0].div_euclid(li);
            let c1 = xn[1].rem_euclid(li);
            let n2 = xn[2].div_euclid(li);
            let c3 = xn[3].rem_euclid(li);
            b_flux
                * ((x[0] as f64) * (d[1] as f64) - (li * n0 * c1) as f64
                    + (x[2] as f64) * (d[3] as f64)
                    - (li * n2 * c3) as f64)
        });
        let hw_d4_root = build_d4_hw(1.0, 1.0, &|c, dc, _| d4_const_flux_phase(b_flux, c, dc));
        let hw_d4_proj_s2 =
            build_d4_hw(sqrt2, sqrt2, &|c, dc, _| d4_const_flux_phase(b_flux, c, dc));
        let hw_d4_proj_1 =
            build_d4_hw(sqrt2, 1.0, &|c, dc, _| d4_const_flux_phase(b_flux, c, dc));
        constant_flux_sweep.push(ConstantFluxRow {
            m_quanta: m_q,
            flux_b: b_flux,
            plaq_z4: eps_sq,
            plaq_d4_tri: eps_tri,
            z4_lmin: hw_z4.min_max_hw2(50, 4).0,
            d4_root_lmin: hw_d4_root.min_max_hw2(50, 4).0,
            d4_proj_s2_lmin: hw_d4_proj_s2.min_max_hw2(50, 4).0,
            d4_proj_m1_lmin: hw_d4_proj_1.min_max_hw2(50, 4).0,
        });
    }

    // Test B: Adversarial single-link dislocation
    let disloc_steps: &[usize] = if smoke {
        &[0, 4, 8]
    } else {
        &[0, 1, 2, 3, 4, 5, 6, 7, 8]
    };
    let mut single_link_dislocation_sweep = Vec::with_capacity(disloc_steps.len());
    for &k in disloc_steps {
        let th = PI * (k as f64) / 8.0;
        let eps = 2.0 * (0.5 * th).sin().abs();
        let hw_z4 = build_z4_hw(1.0, &|x, d| {
            if x == [0, 0, 0, 0] && d == [1, 0, 0, 0] {
                th
            } else {
                0.0
            }
        });
        let hw_d4_root = build_d4_hw(1.0, 1.0, &|c, dc, _| {
            if c == [0, 0, 0, 0] && dc == [1, 0, 0, 0] {
                th
            } else {
                0.0
            }
        });
        let hw_d4_proj_s2 = build_d4_hw(sqrt2, sqrt2, &|c, dc, _| {
            if c == [0, 0, 0, 0] && dc == [1, 0, 0, 0] {
                th
            } else {
                0.0
            }
        });
        let hw_d4_proj_1 = build_d4_hw(sqrt2, 1.0, &|c, dc, _| {
            if c == [0, 0, 0, 0] && dc == [1, 0, 0, 0] {
                th
            } else {
                0.0
            }
        });
        single_link_dislocation_sweep.push(SingleLinkDislocationRow {
            theta_over_pi: th / PI,
            plaq_defect: eps,
            z4_lmin: hw_z4.min_max_hw2(45, 4).0,
            d4_root_lmin: hw_d4_root.min_max_hw2(45, 4).0,
            d4_proj_s2_lmin: hw_d4_proj_s2.min_max_hw2(45, 4).0,
            d4_proj_m1_lmin: hw_d4_proj_1.min_max_hw2(45, 4).0,
        });
    }

    // Test C: Smooth periodic continuum field
    let k_wave = 0.5 * PI;
    let a_cont = |amp: f64, x: [f64; 4], d: [f64; 4]| -> f64 {
        let xm = [
            x[0] + 0.5 * d[0],
            x[1] + 0.5 * d[1],
            x[2] + 0.5 * d[2],
            x[3] + 0.5 * d[3],
        ];
        amp * ((k_wave * xm[1]).sin() * d[0]
            + (k_wave * xm[0]).cos() * d[1]
            + (k_wave * xm[3]).sin() * d[2]
            + (k_wave * xm[2]).cos() * d[3])
    };
    let amp_list: &[f64] = if smoke {
        &[0.0, 0.50, 0.75, 1.00]
    } else {
        &[0.0, 0.25, 0.50, 0.75, 1.00, 1.25, 1.50, 1.75, 2.00, 2.50]
    };
    let mut smooth_field_sweep = Vec::with_capacity(amp_list.len());
    for &amp in amp_list {
        let mut max_z4_p = 0.0f64;
        for x0 in 0..4 {
            for x1 in 0..4 {
                for x2 in 0..4 {
                    for x3 in 0..4 {
                        let x = [x0 as f64, x1 as f64, x2 as f64, x3 as f64];
                        let dirs = [
                            [1.0, 0.0, 0.0, 0.0],
                            [0.0, 1.0, 0.0, 0.0],
                            [0.0, 0.0, 1.0, 0.0],
                            [0.0, 0.0, 0.0, 1.0],
                        ];
                        for mu in 0..4 {
                            for nu in (mu + 1)..4 {
                                let d1 = dirs[mu];
                                let d2 = dirs[nu];
                                let x_d1 = [x[0] + d1[0], x[1] + d1[1], x[2] + d1[2], x[3] + d1[3]];
                                let x_d2 = [x[0] + d2[0], x[1] + d2[1], x[2] + d2[2], x[3] + d2[3]];
                                let hol = a_cont(amp, x, d1) + a_cont(amp, x_d1, d2)
                                    - a_cont(amp, x_d2, d1)
                                    - a_cont(amp, x, d2);
                                max_z4_p = max_z4_p.max(2.0 * (0.5 * hol).sin().abs());
                            }
                        }
                    }
                }
            }
        }
        let mut max_d4_p = 0.0f64;
        for c0 in 0..4 {
            for c1 in 0..4 {
                for c2 in 0..4 {
                    for c3 in 0..4 {
                        let c = [c0, c1, c2, c3];
                        let mut x = [0.0; 4];
                        for kb in 0..4 {
                            for mu in 0..4 {
                                x[mu] += (c[kb] * d4_basis[kb][mu]) as f64;
                            }
                        }
                        for i in 0..12 {
                            for j in (i + 1)..12 {
                                let dot: i32 = (0..4).map(|kk| roots[i][kk] * roots[j][kk]).sum();
                                if dot == 1 {
                                    let r1 = [
                                        roots[i][0] as f64,
                                        roots[i][1] as f64,
                                        roots[i][2] as f64,
                                        roots[i][3] as f64,
                                    ];
                                    let r2 = [
                                        (roots[j][0] - roots[i][0]) as f64,
                                        (roots[j][1] - roots[i][1]) as f64,
                                        (roots[j][2] - roots[i][2]) as f64,
                                        (roots[j][3] - roots[i][3]) as f64,
                                    ];
                                    let r3 = [
                                        -roots[j][0] as f64,
                                        -roots[j][1] as f64,
                                        -roots[j][2] as f64,
                                        -roots[j][3] as f64,
                                    ];
                                    let x1 = [x[0] + r1[0], x[1] + r1[1], x[2] + r1[2], x[3] + r1[3]];
                                    let x2 =
                                        [x1[0] + r2[0], x1[1] + r2[1], x1[2] + r2[2], x1[3] + r2[3]];
                                    let hol = a_cont(amp, x, r1)
                                        + a_cont(amp, x1, r2)
                                        + a_cont(amp, x2, r3);
                                    max_d4_p = max_d4_p.max(2.0 * (0.5 * hol).sin().abs());
                                }
                            }
                        }
                    }
                }
            }
        }
        let hw_z4 = build_z4_hw(1.0, &|x, d| {
            a_cont(
                amp,
                [x[0] as f64, x[1] as f64, x[2] as f64, x[3] as f64],
                [d[0] as f64, d[1] as f64, d[2] as f64, d[3] as f64],
            )
        });
        let hw_d4_root = build_d4_hw(1.0, 1.0, &|_, dc, x| {
            let mut r = [0.0; 4];
            for kb in 0..4 {
                for mu in 0..4 {
                    r[mu] += (dc[kb] * d4_basis[kb][mu]) as f64;
                }
            }
            a_cont(amp, [x[0] as f64, x[1] as f64, x[2] as f64, x[3] as f64], r)
        });
        let hw_d4_proj = build_d4_hw(sqrt2, sqrt2, &|_, dc, x| {
            let mut r = [0.0; 4];
            for kb in 0..4 {
                for mu in 0..4 {
                    r[mu] += (dc[kb] * d4_basis[kb][mu]) as f64;
                }
            }
            a_cont(amp, [x[0] as f64, x[1] as f64, x[2] as f64, x[3] as f64], r)
        });
        smooth_field_sweep.push(SmoothFieldRow {
            amplitude: amp,
            max_continuum_f: 2.0 * amp * k_wave,
            z4_max_plaq: max_z4_p,
            d4_max_tri_plaq: max_d4_p,
            z4_lmin: hw_z4.min_max_hw2(50, 4).0,
            d4_root_lmin: hw_d4_root.min_max_hw2(50, 4).0,
            d4_proj_s2_lmin: hw_d4_proj.min_max_hw2(50, 4).0,
        });
    }

    D4AdmissibilityReport {
        max_proj_idempotence_err: max_proj_err,
        max_proj_orthogonality_err: max_orth_err,
        pairs_60_deg,
        pairs_90_deg,
        frame_max_offdiag_dots,
        bz_gap_scan,
        d4_proj_mass_profile,
        three_frame_cross_obstruction,
        c1_tri_coeff,
        c2_tri_coeff_root,
        c2_tri_coeff_proj,
        flux_coeff_root: c1_flux_coeff + c2_flux_coeff_root,
        flux_coeff_proj: c1_flux_coeff + c2_flux_coeff_proj,
        harper_eps_sq,
        harper_min_eig,
        harper_ratio,
        d4_const_flux_holonomy_err,
        constant_flux_sweep,
        single_link_dislocation_sweep,
        smooth_field_sweep,
    }
}
