//! Multi-site `Q != 0` curved `D_4 / (2 D_4)` (`16` sites, `dim_5bar = 320`, `dim_10 = 640`)
//! `SU(5)` `10 + 5bar` chiral overlap cohomology audit:
//! 1. Topological sectors `q_mode = 0, 1, 2` verifying `Ind(10) = 3 Ind(5bar)` in `q_mode = 1`
//!    (`Ind_5bar = 2, Ind_10 = 6`) and the exact `pi/2 -> pi` representation-halving flux-aliasing
//!    witness in `q_mode = 2` (`Ind_5bar = 4, Ind_10 = 4 != 12`);
//! 2. Physical-physical `L^2` projector Berry curvature scaling across `q_mode = 0, 1, 2`
//!    showing `-1:1` cancellation in `Q = 0` vs non-anomalous additive same-sign curvature in `Q != 0`
//!    contrasted with `-1:1` cancelling Luscher local gauge anomalies;
//! 3. Step-halving convergence, exact local `SU(5)` gauge invariance, Cauchy-Schwarz safety, and
//!    closed-loop Pancharatnam-Berry holonomy + Stokes integrability in `Q != 0`;
//! 4. Exact machine-precision mixed `U(1)_Y x SU(2)_01^2` zero-mode anomaly cancellation
//!    (`Tr(gamma_5_hat * Y)_10 = +12`, `Tr(gamma_5_hat * Y)_5bar = -12`, sum `< 1e-14`);
//! 5. Luscher local gauge anomaly `A_R(eta) = -i Tr(P_+ X_eta)` and mixed gauge-physical identity
//!    `Omega(delta_eta, delta_phys) = -i Tr(X_eta d_phys P_+)` cancellation in `Q = 0` and `Q != 0`.

use std::collections::BTreeMap;
use std::f64::consts::PI;

use serde::Serialize;

use crate::d4_admissibility::{d4_pos_roots_12, d4_to_basis};
use crate::linalg::{
    closed_loop_berry_holonomy, euclidean_gammas, mat_adj, mat_exp_small, mat_frob, mat_mul_par,
    mat_trace, overlap_projector_ns, C64,
};

fn su5_generators() -> Vec<Vec<C64>> {
    let mut gens = Vec::with_capacity(24);
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut g_sym = vec![C64::ZERO; 25];
            g_sym[a * 5 + b] = C64::I;
            g_sym[b * 5 + a] = C64::I;
            gens.push(g_sym);

            let mut g_anti = vec![C64::ZERO; 25];
            g_anti[a * 5 + b] = C64::ONE;
            g_anti[b * 5 + a] = C64::new(-1.0, 0.0);
            gens.push(g_anti);
        }
    }
    for k in 1..5usize {
        let mut g_cart = vec![C64::ZERO; 25];
        let norm = (2.0 / ((k * (k + 1)) as f64)).sqrt();
        for j in 0..k {
            g_cart[j * 5 + j] = C64::new(0.0, norm);
        }
        g_cart[k * 5 + k] = C64::new(0.0, -(k as f64) * norm);
        gens.push(g_cart);
    }
    gens
}

fn su5_rep_fivebar_grp(u5: &[C64]) -> Vec<C64> {
    u5.iter().map(|z| z.conj()).collect()
}

fn su5_rep_ten_grp(u5: &[C64]) -> Vec<C64> {
    let mut pairs = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            pairs.push((i, j));
        }
    }
    let mut out = vec![C64::ZERO; 100];
    for (r, &(i, j)) in pairs.iter().enumerate() {
        for (c, &(k, l)) in pairs.iter().enumerate() {
            out[r * 10 + c] = u5[i * 5 + k]
                .mul(u5[j * 5 + l])
                .sub(u5[i * 5 + l].mul(u5[j * 5 + k]));
        }
    }
    out
}

fn su5_rep_fivebar_alg(x5: &[C64]) -> Vec<C64> {
    x5.iter().map(|z| z.conj()).collect()
}

fn su5_rep_ten_alg(x5: &[C64]) -> Vec<C64> {
    let mut pairs = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            pairs.push((i, j));
        }
    }
    let mut out = vec![C64::ZERO; 100];
    for (r, &(i, j)) in pairs.iter().enumerate() {
        for (c, &(k, l)) in pairs.iter().enumerate() {
            let mut v = C64::ZERO;
            if j == l {
                v = v.add(x5[i * 5 + k]);
            }
            if i == k {
                v = v.add(x5[j * 5 + l]);
            }
            if j == k {
                v = v.sub(x5[i * 5 + l]);
            }
            if i == l {
                v = v.sub(x5[j * 5 + k]);
            }
            out[r * 10 + c] = v;
        }
    }
    out
}

struct D4Torus16 {
    basis_coords: Vec<[i32; 4]>,
    cart_coords: Vec<[f64; 4]>,
    hops: Vec<Vec<(usize, [i32; 4], [i32; 4])>>,
}

fn build_d4_torus_16() -> D4Torus16 {
    let d4_basis = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]];
    let mut basis_coords = Vec::with_capacity(16);
    let mut cart_coords = Vec::with_capacity(16);
    let mut idx = BTreeMap::new();
    for c0 in 0..2i32 {
        for c1 in 0..2i32 {
            for c2 in 0..2i32 {
                for c3 in 0..2i32 {
                    let id = basis_coords.len();
                    let c = [c0, c1, c2, c3];
                    let mut x = [0.0; 4];
                    for k in 0..4 {
                        for mu in 0..4 {
                            x[mu] += (c[k] * d4_basis[k][mu]) as f64;
                        }
                    }
                    basis_coords.push(c);
                    cart_coords.push(x);
                    idx.insert(c, id);
                }
            }
        }
    }
    let roots = d4_pos_roots_12();
    let mut hops = vec![Vec::with_capacity(12); 16];
    for sid in 0..16 {
        let c = basis_coords[sid];
        for &r in &roots {
            let dc = d4_to_basis(r);
            let cn = [
                (c[0] + dc[0]).rem_euclid(2),
                (c[1] + dc[1]).rem_euclid(2),
                (c[2] + dc[2]).rem_euclid(2),
                (c[3] + dc[3]).rem_euclid(2),
            ];
            hops[sid].push((idx[&cn], r, dc));
        }
    }
    D4Torus16 {
        basis_coords,
        cart_coords,
        hops,
    }
}

fn d4_16_flux_phase(c: [i32; 4], dc: [i32; 4], m01: i32, m23: i32) -> f64 {
    let cn = [c[0] + dc[0], c[1] + dc[1], c[2] + dc[2], c[3] + dc[3]];
    let nw = [
        cn[0].div_euclid(2),
        cn[1].div_euclid(2),
        cn[2].div_euclid(2),
        cn[3].div_euclid(2),
    ];
    let cm = [
        cn[0].rem_euclid(2),
        cn[1].rem_euclid(2),
        cn[2].rem_euclid(2),
        cn[3].rem_euclid(2),
    ];
    let phi01 = 0.5 * PI * (m01 as f64);
    let phi23 = 0.5 * PI * (m23 as f64);
    let th01 = -(phi01 * (c[0] as f64 + 0.5 * dc[0] as f64) * (dc[1] as f64)
        - PI * (m01 * nw[0] * cm[1]) as f64);
    let th23 = phi23 * (c[2] as f64 + 0.5 * dc[2] as f64) * (dc[3] as f64)
        - PI * (m23 * nw[2] * cm[3]) as f64;
    th01 + th23
}

fn build_d4_su5_hw<F>(
    torus: &D4Torus16,
    is_ten: bool,
    r_w: f64,
    m_bare: f64,
    link_u5: F,
) -> Vec<C64>
where
    F: Fn(usize, usize, [i32; 4], [i32; 4]) -> Vec<C64>,
{
    let nc = if is_ten { 10 } else { 5 };
    let dim = 16 * 4 * nc;
    let (gammas, g5) = euclidean_gammas();
    let ww = r_w / 6.0;
    let wd = 1.0 / 6.0;
    let dm = 12.0 * ww - m_bare;
    let mut dw = vec![C64::ZERO; dim * dim];
    for x in 0..16 {
        for s in 0..4 {
            for c in 0..nc {
                let i = (x * 4 + s) * nc + c;
                dw[i * dim + i] = C64::new(dm, 0.0);
            }
        }
        for &(y, r, dc) in &torus.hops[x] {
            let u5 = link_u5(x, y, r, dc);
            let ur = if is_ten {
                su5_rep_ten_grp(&u5)
            } else {
                su5_rep_fivebar_grp(&u5)
            };
            let ua = mat_adj(nc, nc, &ur);
            let mut rs = [[C64::ZERO; 4]; 4];
            for mu in 0..4 {
                if r[mu] != 0 {
                    for sa in 0..4 {
                        for sb in 0..4 {
                            rs[sa][sb] = rs[sa][sb].add(gammas[mu][sa][sb].scale(r[mu] as f64));
                        }
                    }
                }
            }
            for sa in 0..4 {
                for sb in 0..4 {
                    let id = if sa == sb {
                        C64::new(ww, 0.0)
                    } else {
                        C64::ZERO
                    };
                    let sf = rs[sa][sb].scale(wd).sub(id).scale(0.5);
                    let sbw = rs[sa][sb].scale(-wd).sub(id).scale(0.5);
                    if sf.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (x * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (y * 4 + sb) * nc + cb;
                                dw[row * dim + col] =
                                    dw[row * dim + col].add(sf.mul(ur[ca * nc + cb]));
                            }
                        }
                    }
                    if sbw.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (y * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (x * 4 + sb) * nc + cb;
                                dw[row * dim + col] =
                                    dw[row * dim + col].add(sbw.mul(ua[ca * nc + cb]));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut hw = vec![C64::ZERO; dim * dim];
    for x in 0..16 {
        for s in 0..4 {
            let sg = g5[s];
            for c in 0..nc {
                let row = (x * 4 + s) * nc + c;
                for col in 0..dim {
                    hw[row * dim + col] = dw[row * dim + col].scale(sg);
                }
            }
        }
    }
    hw
}

#[allow(clippy::too_many_arguments)]
fn make_su5_link(
    torus: &D4Torus16,
    gens: &[Vec<C64>],
    q_mode: usize,
    lambda: f64,
    s1: f64,
    s2: f64,
    x: usize,
    r: [i32; 4],
    dc: [i32; 4],
) -> Vec<C64> {
    let c = torus.basis_coords[x];
    let p = torus.cart_coords[x];
    let rf = [r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64];
    let mut u_topo = vec![C64::ZERO; 25];
    if q_mode == 0 {
        for i in 0..5 {
            u_topo[i * 5 + i] = C64::ONE;
        }
    } else if q_mode == 1 {
        let th = d4_16_flux_phase(c, dc, 1, 1);
        let ep = C64::new(th.cos(), th.sin());
        let em = ep.conj();
        u_topo[0] = ep;
        u_topo[6] = em;
        u_topo[12] = C64::ONE;
        u_topo[18] = C64::ONE;
        u_topo[24] = C64::ONE;
    } else {
        let th = d4_16_flux_phase(c, dc, 1, 1);
        let ep = C64::new(th.cos(), th.sin());
        let em = ep.conj();
        u_topo[0] = ep;
        u_topo[6] = em;
        u_topo[12] = ep;
        u_topo[18] = em;
        u_topo[24] = C64::ONE;
    }
    if lambda == 0.0 && s1 == 0.0 && s2 == 0.0 {
        return u_topo;
    }
    let mut x_alg = vec![C64::ZERO; 25];
    let add_gen = |dst: &mut [C64], g_idx: usize, coeff: f64| {
        for k in 0..25 {
            dst[k] = dst[k].add(gens[g_idx][k].scale(coeff));
        }
    };
    let px = 0.5 * PI * p[0];
    let py = 0.5 * PI * p[1];
    let pz = 0.5 * PI * p[2];
    let pw = 0.5 * PI * p[3];

    add_gen(&mut x_alg, 0, lambda * (0.14 * rf[0] * py.cos() + 0.25 * s1 * rf[0]));
    add_gen(&mut x_alg, 1, lambda * (0.12 * rf[1] * pz.sin() + 0.22 * s2 * rf[1]));
    add_gen(&mut x_alg, 3, lambda * (0.13 * rf[2] * pw.cos() - 0.20 * s1 * rf[2]));
    add_gen(
        &mut x_alg,
        6,
        lambda * (0.15 * (rf[0] + rf[3]) * px.sin() + 0.24 * s2 * rf[3]),
    );
    add_gen(&mut x_alg, 7, lambda * (0.11 * (rf[1] - rf[2]) * (px + pw).cos()));
    add_gen(
        &mut x_alg,
        10,
        lambda * (0.13 * rf[3] * (py + pz).sin() + 0.18 * s1 * rf[1]),
    );
    add_gen(
        &mut x_alg,
        14,
        lambda * (0.14 * (rf[2] - rf[0]) * pz.cos() + 0.21 * s2 * rf[0]),
    );
    add_gen(&mut x_alg, 15, lambda * (0.12 * (rf[1] + rf[3]) * py.sin()));
    add_gen(
        &mut x_alg,
        18,
        lambda * (0.13 * rf[2] * (px - pz).cos() - 0.19 * s2 * rf[2]),
    );
    add_gen(
        &mut x_alg,
        19,
        lambda * (0.11 * rf[0] * (py - pw).sin() + 0.17 * s1 * rf[3]),
    );
    add_gen(
        &mut x_alg,
        23,
        lambda
            * (0.16 * (rf[0] + rf[1] + rf[2] - rf[3]) * (0.5 + 0.5 * px.cos())
                + 0.20 * (s1 * rf[2] + s2 * rf[3])),
    );

    let u_def = mat_exp_small(5, &x_alg);
    mat_mul_par(5, 5, 5, &u_topo, &u_def)
}

#[allow(clippy::too_many_arguments)]
fn eval_berry_curv(
    torus: &D4Torus16,
    gens: &[Vec<C64>],
    q_mode: usize,
    lambda: f64,
    is_ten: bool,
    r_w: f64,
    m_bare: f64,
    h: f64,
    gauge_g: Option<&[Vec<C64>]>,
) -> (C64, f64, i32, f64, f64, Vec<C64>, Vec<C64>) {
    let nc = if is_ten { 10 } else { 5 };
    let dim = 16 * 4 * nc;
    let get_p = |s1: f64, s2: f64| -> (Vec<C64>, i32, f64, f64) {
        let hw = build_d4_su5_hw(torus, is_ten, r_w, m_bare, |x, y, r, dc| {
            let u = make_su5_link(torus, gens, q_mode, lambda, s1, s2, x, r, dc);
            if let Some(gs) = gauge_g {
                let gx = &gs[x];
                let gy_adj = mat_adj(5, 5, &gs[y]);
                let tmp = mat_mul_par(5, 5, 5, gx, &u);
                mat_mul_par(5, 5, 5, &tmp, &gy_adj)
            } else {
                u
            }
        });
        let (p, s2_err, _cerr, idx, lmin) = overlap_projector_ns(dim, &hw);
        (p, idx, lmin, s2_err)
    };
    let (p0, idx0, lmin0, s2_err0) = get_p(0.0, 0.0);
    let (ps_p, _, _, _) = get_p(h, 0.0);
    let (ps_m, _, _, _) = get_p(-h, 0.0);
    let (pt_p, _, _, _) = get_p(0.0, h);
    let (pt_m, _, _, _) = get_p(0.0, -h);

    let inv_2h = 0.5 / h;
    let d1p: Vec<C64> = (0..(dim * dim))
        .map(|i| ps_p[i].sub(ps_m[i]).scale(inv_2h))
        .collect();
    let d2p: Vec<C64> = (0..(dim * dim))
        .map(|i| pt_p[i].sub(pt_m[i]).scale(inv_2h))
        .collect();

    let a12 = mat_mul_par(dim, dim, dim, &d1p, &d2p);
    let a21 = mat_mul_par(dim, dim, dim, &d2p, &d1p);
    let comm: Vec<C64> = (0..(dim * dim)).map(|i| a12[i].sub(a21[i])).collect();
    let p_comm = mat_mul_par(dim, dim, dim, &p0, &comm);
    let om = C64::I.mul(mat_trace(dim, &p_comm));
    let cs_bnd = 2.0 * mat_frob(&d1p) * mat_frob(&d2p);
    (om, om.norm() / cs_bnd.max(1e-30), idx0, lmin0, s2_err0, p0, d1p)
}

#[derive(Debug, Clone, Serialize)]
pub struct SectorVerificationRow {
    pub q_mode: usize,
    pub ind_5bar: i32,
    pub ind_10: i32,
    pub lmin_5bar: f64,
    pub lmin_10: f64,
    pub s2_err_5bar: f64,
    pub s2_err_10: f64,
    pub comm_err_5bar: f64,
    pub comm_err_10: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PhysicalBerryRow {
    pub q_mode: usize,
    pub lambda: f64,
    pub ind_5bar: i32,
    pub ind_10: i32,
    pub omega_10: f64,
    pub omega_5bar: f64,
    pub omega_sum: f64,
    pub ratio_10_over_5bar: f64,
    pub cancellation_pct: f64,
    pub cs_max: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QNonzeroPrecisionAudit {
    pub omega_10: f64,
    pub omega_10_imag_abs: f64,
    pub omega_10_step_halving_rel_err: f64,
    pub omega_10_gauge_inv_err: f64,
    pub omega_10_cs_ratio: f64,
    pub omega_5bar: f64,
    pub omega_5bar_imag_abs: f64,
    pub omega_5bar_step_halving_rel_err: f64,
    pub omega_5bar_gauge_inv_err: f64,
    pub omega_5bar_cs_ratio: f64,
    pub mixed_identity_10_err: f64,
    pub mixed_identity_5bar_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ClosedLoopStokesAudit {
    pub small_square_area: f64,
    pub phi_10_over_area: f64,
    pub stokes_rel_err_10: f64,
    pub phi_5bar_over_area: f64,
    pub stokes_rel_err_5bar: f64,
    pub macro_circle_radius: f64,
    pub macro_phi_10: f64,
    pub macro_phi_5bar: f64,
    pub macro_phi_sum: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MixedZeroModeAnomalyAudit {
    pub ind_5bar: i32,
    pub ind_10: i32,
    pub tr_gamma5_hat_y_5bar: f64,
    pub tr_gamma5_hat_y_10: f64,
    pub exact_sum_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LuscherLocalAnomalyRow {
    pub q_mode: usize,
    pub gauge_param_label: String,
    pub lambda: f64,
    pub ind_5bar: i32,
    pub ind_10: i32,
    pub a_10: f64,
    pub a_5bar: f64,
    pub a_sum: f64,
    pub cancellation_pct: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4Su5QNonzeroReport {
    pub sectors: Vec<SectorVerificationRow>,
    pub physical_berry_scaling: Vec<PhysicalBerryRow>,
    pub q1_precision_audit: QNonzeroPrecisionAudit,
    pub closed_loop_stokes: Option<ClosedLoopStokesAudit>,
    pub mixed_zero_mode_anomaly: MixedZeroModeAnomalyAudit,
    pub luscher_local_anomalies: Vec<LuscherLocalAnomalyRow>,
}

pub fn run_d4_su5_qnonzero_audit(smoke: bool) -> D4Su5QNonzeroReport {
    let torus = build_d4_torus_16();
    let gens = su5_generators();
    let r_w = 2.0f64.sqrt();
    let m_bare = 1.75;

    // [3.0] Sectors Q = 0, 1, 2
    let mut sectors = Vec::new();
    for q_mode in 0..=2usize {
        let hw5 = build_d4_su5_hw(&torus, false, r_w, m_bare, |x, _, r, dc| {
            make_su5_link(&torus, &gens, q_mode, 0.5, 0.0, 0.0, x, r, dc)
        });
        let hw10 = build_d4_su5_hw(&torus, true, r_w, m_bare, |x, _, r, dc| {
            make_su5_link(&torus, &gens, q_mode, 0.5, 0.0, 0.0, x, r, dc)
        });
        let (_, s5, c5, i5, l5) = overlap_projector_ns(320, &hw5);
        let (_, s10, c10, i10, l10) = overlap_projector_ns(640, &hw10);
        sectors.push(SectorVerificationRow {
            q_mode,
            ind_5bar: i5,
            ind_10: i10,
            lmin_5bar: l5,
            lmin_10: l10,
            s2_err_5bar: s5,
            s2_err_10: s10,
            comm_err_5bar: c5,
            comm_err_10: c10,
        });
    }

    // [3.1] Physical-physical Berry curvature scaling
    let mut physical_berry_scaling = Vec::new();
    let q_modes_berry: &[usize] = if smoke { &[0, 1] } else { &[0, 1, 2] };
    let lambdas_berry: &[f64] = if smoke {
        &[0.125]
    } else {
        &[1.0, 0.5, 0.25, 0.125]
    };
    for &q_mode in q_modes_berry {
        for &lam in lambdas_berry {
            let (om10, cs10, i10, _, _, _, _) =
                eval_berry_curv(&torus, &gens, q_mode, lam, true, r_w, m_bare, 1e-3, None);
            let (om5, cs5, i5, _, _, _, _) =
                eval_berry_curv(&torus, &gens, q_mode, lam, false, r_w, m_bare, 1e-3, None);
            let sum = om10.re + om5.re;
            let cancel = 100.0 * (1.0 - sum.abs() / om10.re.abs().max(om5.re.abs()).max(1e-30));
            physical_berry_scaling.push(PhysicalBerryRow {
                q_mode,
                lambda: lam,
                ind_5bar: i5,
                ind_10: i10,
                omega_10: om10.re,
                omega_5bar: om5.re,
                omega_sum: sum,
                ratio_10_over_5bar: om10.re / om5.re,
                cancellation_pct: cancel,
                cs_max: cs10.max(cs5),
            });
        }
    }

    // Build deterministic local SU(5) gauge transformation on all 16 sites
    let gauge_g: Vec<Vec<C64>> = (0..16)
        .map(|x| {
            let f = (x as f64) + 0.37;
            let mut xg = vec![C64::ZERO; 25];
            for k in 0..25 {
                xg[k] = gens[0][k]
                    .scale(0.45 * f.sin())
                    .add(gens[5][k].scale(0.38 * (1.3 * f).cos()))
                    .add(gens[15][k].scale(0.42 * (0.7 * f).sin()))
                    .add(gens[22][k].scale(0.35 * (1.7 * f).cos()));
            }
            mat_exp_small(5, &xg)
        })
        .collect();

    // Helper for site Lie algebra gauge parameters (modes 0, 1, 2)
    let make_site_alg = |mode: usize, x: usize| -> Vec<C64> {
        let p = torus.cart_coords[x];
        let mut alg = vec![C64::ZERO; 25];
        if mode == 0 {
            let fx = 0.6 + 0.4 * (0.5 * PI * p[0]).cos() * (0.5 * PI * p[2]).cos();
            let y = [3.0, 3.0, -2.0, -2.0, -2.0];
            for c in 0..5 {
                alg[c * 5 + c] = C64::new(0.0, fx * y[c] / 5.0);
            }
        } else if mode == 1 {
            let fx = (0.5 * PI * (p[0] + p[1])).cos() + 0.5 * (0.5 * PI * p[2]).sin();
            let y = [3.0, 3.0, -2.0, -2.0, -2.0];
            for c in 0..5 {
                alg[c * 5 + c] = C64::new(0.0, fx * y[c] / 5.0);
            }
        } else {
            let mut xa = vec![C64::ZERO; 25];
            let mut xb = vec![C64::ZERO; 25];
            let s0 = (0.5 * PI * p[0]).cos();
            let s1 = (0.5 * PI * p[1]).sin();
            let s2 = (0.5 * PI * p[2]).cos();
            let s3 = (0.5 * PI * p[3]).sin();
            for k in 0..25 {
                xa[k] = gens[0][k]
                    .scale(0.5 + 0.4 * s0)
                    .add(gens[6][k].scale(0.6 * s2 + 0.3))
                    .add(gens[14][k].scale(0.5 * s1 + 0.2));
                xb[k] = gens[3][k]
                    .scale(0.5 + 0.4 * s1)
                    .add(gens[19][k].scale(0.6 * s3 + 0.3))
                    .add(gens[23][k].scale(0.5 * s2 + 0.2));
            }
            let ab = mat_mul_par(5, 5, 5, &xa, &xb);
            let ba = mat_mul_par(5, 5, 5, &xb, &xa);
            for k in 0..25 {
                alg[k] = ab[k].sub(ba[k]);
            }
        }
        alg
    };

    let build_full_x_mat = |is_ten: bool, mode: usize| -> Vec<C64> {
        let nc = if is_ten { 10 } else { 5 };
        let dim = 16 * 4 * nc;
        let mut xmat = vec![C64::ZERO; dim * dim];
        for x in 0..16 {
            let x5 = make_site_alg(mode, x);
            let xr = if is_ten {
                su5_rep_ten_alg(&x5)
            } else {
                su5_rep_fivebar_alg(&x5)
            };
            for s in 0..4 {
                for a in 0..nc {
                    let row = (x * 4 + s) * nc + a;
                    for b in 0..nc {
                        let col = (x * 4 + s) * nc + b;
                        xmat[row * dim + col] = xr[a * nc + b];
                    }
                }
            }
        }
        xmat
    };

    // [3.2] Step-halving, gauge invariance, AND direct mixed gauge-physical identity check in Q != 0
    let (om10_h, cs10, _, _, _, p10_0, d1p10) =
        eval_berry_curv(&torus, &gens, 1, 0.5, true, r_w, m_bare, 1e-3, None);
    let (om10_h2, _, _, _, _, _, _) =
        eval_berry_curv(&torus, &gens, 1, 0.5, true, r_w, m_bare, 5e-4, None);
    let (om10_g, _, _, _, _, _, _) =
        eval_berry_curv(&torus, &gens, 1, 0.5, true, r_w, m_bare, 1e-3, Some(&gauge_g));
    let (om5_h, cs5, _, _, _, p5_0, d1p5) =
        eval_berry_curv(&torus, &gens, 1, 0.5, false, r_w, m_bare, 1e-3, None);
    let (om5_h2, _, _, _, _, _, _) =
        eval_berry_curv(&torus, &gens, 1, 0.5, false, r_w, m_bare, 5e-4, None);
    let (om5_g, _, _, _, _, _, _) =
        eval_berry_curv(&torus, &gens, 1, 0.5, false, r_w, m_bare, 1e-3, Some(&gauge_g));

    // Verify exact mixed gauge-physical identity: i Tr(P [[X, P], dP]) == -i Tr(X dP)
    let verify_mixed_id = |dim: usize, p: &[C64], dp: &[C64], is_ten: bool| -> f64 {
        let xmat = build_full_x_mat(is_ten, 2);
        let xp = mat_mul_par(dim, dim, dim, &xmat, p);
        let px = mat_mul_par(dim, dim, dim, p, &xmat);
        let dx: Vec<C64> = (0..(dim * dim)).map(|i| xp[i].sub(px[i])).collect();
        let a = mat_mul_par(dim, dim, dim, &dx, dp);
        let b = mat_mul_par(dim, dim, dim, dp, &dx);
        let comm: Vec<C64> = (0..(dim * dim)).map(|i| a[i].sub(b[i])).collect();
        let p_comm = mat_mul_par(dim, dim, dim, p, &comm);
        let lhs = C64::I.mul(mat_trace(dim, &p_comm));
        let x_dp = mat_mul_par(dim, dim, dim, &xmat, dp);
        let rhs = C64::new(0.0, -1.0).mul(mat_trace(dim, &x_dp));
        lhs.sub(rhs).norm()
    };
    let mixed_id_10_err = verify_mixed_id(640, &p10_0, &d1p10, true);
    let mixed_id_5_err = verify_mixed_id(320, &p5_0, &d1p5, false);

    let q1_precision_audit = QNonzeroPrecisionAudit {
        omega_10: om10_h.re,
        omega_10_imag_abs: om10_h.im.abs(),
        omega_10_step_halving_rel_err: (om10_h.re - om10_h2.re).abs() / om10_h2.re.abs().max(1e-30),
        omega_10_gauge_inv_err: (om10_h.re - om10_g.re).abs(),
        omega_10_cs_ratio: cs10,
        omega_5bar: om5_h.re,
        omega_5bar_imag_abs: om5_h.im.abs(),
        omega_5bar_step_halving_rel_err: (om5_h.re - om5_h2.re).abs() / om5_h2.re.abs().max(1e-30),
        omega_5bar_gauge_inv_err: (om5_h.re - om5_g.re).abs(),
        omega_5bar_cs_ratio: cs5,
        mixed_identity_10_err: mixed_id_10_err,
        mixed_identity_5bar_err: mixed_id_5_err,
    };

    // [3.3] Closed-loop Pancharatnam-Berry holonomy & Stokes integrability (full mode)
    let closed_loop_stokes = if smoke {
        None
    } else {
        let d = 0.05f64;
        let area = 4.0 * d * d;
        let pts_small: [(f64, f64); 8] = [
            (-d, -d),
            (0.0, -d),
            (d, -d),
            (d, 0.0),
            (d, d),
            (0.0, d),
            (-d, d),
            (-d, 0.0),
        ];
        let mut projs_10 = Vec::new();
        let mut projs_5 = Vec::new();
        for &(s1, s2) in &pts_small {
            let hw10 = build_d4_su5_hw(&torus, true, r_w, m_bare, |x, _, r, dc| {
                make_su5_link(&torus, &gens, 1, 0.5, s1, s2, x, r, dc)
            });
            let hw5 = build_d4_su5_hw(&torus, false, r_w, m_bare, |x, _, r, dc| {
                make_su5_link(&torus, &gens, 1, 0.5, s1, s2, x, r, dc)
            });
            projs_10.push(overlap_projector_ns(640, &hw10).0);
            projs_5.push(overlap_projector_ns(320, &hw5).0);
        }
        let (_, phi10_sm) = closed_loop_berry_holonomy(640, &projs_10);
        let (_, phi5_sm) = closed_loop_berry_holonomy(320, &projs_5);

        let r_big = 0.6f64;
        let n_loop = 12usize;
        let mut projs_10_big = Vec::new();
        let mut projs_5_big = Vec::new();
        for k in 0..n_loop {
            let th = 2.0 * PI * (k as f64) / (n_loop as f64);
            let s1 = r_big * th.cos();
            let s2 = r_big * th.sin();
            let hw10 = build_d4_su5_hw(&torus, true, r_w, m_bare, |x, _, r, dc| {
                make_su5_link(&torus, &gens, 1, 0.5, s1, s2, x, r, dc)
            });
            let hw5 = build_d4_su5_hw(&torus, false, r_w, m_bare, |x, _, r, dc| {
                make_su5_link(&torus, &gens, 1, 0.5, s1, s2, x, r, dc)
            });
            projs_10_big.push(overlap_projector_ns(640, &hw10).0);
            projs_5_big.push(overlap_projector_ns(320, &hw5).0);
        }
        let (_, phi10_big) = closed_loop_berry_holonomy(640, &projs_10_big);
        let (_, phi5_big) = closed_loop_berry_holonomy(320, &projs_5_big);
        Some(ClosedLoopStokesAudit {
            small_square_area: area,
            phi_10_over_area: -phi10_sm / area,
            stokes_rel_err_10: (-phi10_sm / area - om10_h.re).abs() / om10_h.re.abs().max(1e-30),
            phi_5bar_over_area: -phi5_sm / area,
            stokes_rel_err_5bar: (-phi5_sm / area - om5_h.re).abs() / om5_h.re.abs().max(1e-30),
            macro_circle_radius: r_big,
            macro_phi_10: phi10_big,
            macro_phi_5bar: phi5_big,
            macro_phi_sum: phi10_big + phi5_big,
        })
    };

    // Exact mixed U(1)_Y x SU(2)_01^2 zero-mode anomaly cancellation in Q != 0
    let mixed_zero_mode_anomaly = {
        let hw5_q1 = build_d4_su5_hw(&torus, false, r_w, m_bare, |x, _, r, dc| {
            make_su5_link(&torus, &gens, 1, 0.0, 0.0, 0.0, x, r, dc)
        });
        let hw10_q1 = build_d4_su5_hw(&torus, true, r_w, m_bare, |x, _, r, dc| {
            make_su5_link(&torus, &gens, 1, 0.0, 0.0, 0.0, x, r, dc)
        });
        let (p5_q1, _, _, i5_q1, _) = overlap_projector_ns(320, &hw5_q1);
        let (p10_q1, _, _, i10_q1, _) = overlap_projector_ns(640, &hw10_q1);
        let y_5 = [3.0, 3.0, -2.0, -2.0, -2.0];
        let y_5bar = [-3.0, -3.0, 2.0, 2.0, 2.0];
        let mut y_10 = Vec::with_capacity(10);
        for i in 0..5 {
            for j in (i + 1)..5 {
                y_10.push(y_5[i] + y_5[j]);
            }
        }
        let mut tr_y_5bar = 0.0;
        let mut tr_y_10 = 0.0;
        for x in 0..16 {
            for s in 0..4 {
                for c in 0..5 {
                    let idx = (x * 4 + s) * 5 + c;
                    tr_y_5bar += (2.0 * p5_q1[idx * 320 + idx].re - 1.0) * y_5bar[c];
                }
                for c in 0..10 {
                    let idx = (x * 4 + s) * 10 + c;
                    tr_y_10 += (2.0 * p10_q1[idx * 640 + idx].re - 1.0) * y_10[c];
                }
            }
        }
        MixedZeroModeAnomalyAudit {
            ind_5bar: i5_q1,
            ind_10: i10_q1,
            tr_gamma5_hat_y_5bar: tr_y_5bar,
            tr_gamma5_hat_y_10: tr_y_10,
            exact_sum_err: (tr_y_10 + tr_y_5bar).abs(),
        }
    };

    // [3B] Exact Luscher local gauge anomaly A_R(eta) = -i Tr(P_+ X_eta) in Q = 0 and Q != 0
    let eval_anomaly = |p_plus: &[C64], is_ten: bool, mode: usize| -> f64 {
        let nc = if is_ten { 10 } else { 5 };
        let dim = 16 * 4 * nc;
        let mut tr = C64::ZERO;
        for x in 0..16 {
            let x5 = make_site_alg(mode, x);
            let xr = if is_ten {
                su5_rep_ten_alg(&x5)
            } else {
                su5_rep_fivebar_alg(&x5)
            };
            for s in 0..4 {
                for a in 0..nc {
                    let row = (x * 4 + s) * nc + a;
                    for b in 0..nc {
                        let col = (x * 4 + s) * nc + b;
                        tr = tr.add(p_plus[row * dim + col].mul(xr[b * nc + a]));
                    }
                }
            }
        }
        C64::new(0.0, -1.0).mul(tr).re
    };

    let mut luscher_local_anomalies = Vec::new();
    let lam_list_3b: &[f64] = if smoke {
        &[0.5, 0.125, 0.0]
    } else {
        &[1.0, 0.5, 0.25, 0.125, 0.0]
    };
    let q_modes_3b: &[usize] = if smoke { &[1] } else { &[0, 1] };
    for &q_mode in q_modes_3b {
        for &lam in lam_list_3b {
            let make_link_3b = |x: usize, _: usize, r: [i32; 4], dc: [i32; 4]| -> Vec<C64> {
                let c = torus.basis_coords[x];
                let p = torus.cart_coords[x];
                let rf = [r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64];
                let mut u_topo = vec![C64::ZERO; 25];
                if q_mode == 0 {
                    for i in 0..5 {
                        u_topo[i * 5 + i] = C64::ONE;
                    }
                } else {
                    let th = d4_16_flux_phase(c, dc, 1, 1);
                    u_topo[0] = C64::new(th.cos(), th.sin());
                    u_topo[6] = C64::new(th.cos(), -th.sin());
                    u_topo[12] = C64::ONE;
                    u_topo[18] = C64::ONE;
                    u_topo[24] = C64::ONE;
                }
                if lam == 0.0 {
                    return u_topo;
                }
                let mut x_alg = vec![C64::ZERO; 25];
                let add_g = |dst: &mut [C64], gi: usize, cf: f64| {
                    for k in 0..25 {
                        dst[k] = dst[k].add(gens[gi][k].scale(cf));
                    }
                };
                let px = 0.5 * PI * p[0];
                let py = 0.5 * PI * p[1];
                let pz = 0.5 * PI * p[2];
                let pw = 0.5 * PI * p[3];
                add_g(&mut x_alg, 0, lam * 0.16 * rf[0] * py.cos());
                add_g(&mut x_alg, 1, lam * 0.14 * rf[1] * pz.sin());
                add_g(&mut x_alg, 3, lam * 0.15 * rf[2] * pw.cos());
                add_g(&mut x_alg, 6, lam * 0.17 * (rf[0] + rf[3]) * px.sin());
                add_g(&mut x_alg, 14, lam * 0.15 * (rf[2] - rf[0]) * pz.cos());
                add_g(&mut x_alg, 19, lam * 0.13 * rf[0] * (py - pw).sin());
                add_g(
                    &mut x_alg,
                    23,
                    lam * 0.18 * (rf[0] + rf[1] - rf[2] + rf[3]) * (0.5 + 0.5 * px.cos()),
                );
                let u_def = mat_exp_small(5, &x_alg);
                mat_mul_par(5, 5, 5, &u_topo, &u_def)
            };
            let hw5 = build_d4_su5_hw(&torus, false, r_w, m_bare, &make_link_3b);
            let hw10 = build_d4_su5_hw(&torus, true, r_w, m_bare, &make_link_3b);
            let (p5, _, _, i5, _) = overlap_projector_ns(320, &hw5);
            let (p10, _, _, i10, _) = overlap_projector_ns(640, &hw10);
            for &(mode, label) in &[
                (0usize, "Local U(1)_Y (nonzero mean)"),
                (1usize, "Local U(1)_Y (zero-mean oscillating)"),
                (2usize, "Non-Abelian [X_a(x), X_b(x)] in su(5)"),
            ] {
                let a10 = eval_anomaly(&p10, true, mode);
                let a5 = eval_anomaly(&p5, false, mode);
                let sum = a10 + a5;
                let cancel = if a10.abs().max(a5.abs()) < 1e-14 {
                    100.0
                } else {
                    100.0 * (1.0 - sum.abs() / a10.abs().max(a5.abs()))
                };
                luscher_local_anomalies.push(LuscherLocalAnomalyRow {
                    q_mode,
                    gauge_param_label: label.to_string(),
                    lambda: lam,
                    ind_5bar: i5,
                    ind_10: i10,
                    a_10: a10,
                    a_5bar: a5,
                    a_sum: sum,
                    cancellation_pct: cancel,
                });
            }
        }
    }

    D4Su5QNonzeroReport {
        sectors,
        physical_berry_scaling,
        q1_precision_audit,
        closed_loop_stokes,
        mixed_zero_mode_anomaly,
        luscher_local_anomalies,
    }
}
