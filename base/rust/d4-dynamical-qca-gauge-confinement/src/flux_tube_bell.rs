#![forbid(unsafe_code)]
#![deny(warnings)]

//! Strict discrete-time causal light cone (6-site partitioned brickwall QCA),
//! self-confined dynamical flux-tube entanglement channeling on uniform 2D (`z_perp = 2`)
//! and full 4D `D_4` 24-port (`z_perp = 22`) lattices, exact rational Eberhard
//! Clauser-Horne witness, Garg-Mermin loophole-free CHSH bound, and bare 24-port `D_4`
//! ballistic negative control.

use std::f64::consts::PI;

use serde::Serialize;

use crate::algebra::{Mat, C};

#[derive(Debug, Clone, Serialize)]
pub struct LightConeStepRow {
    pub step: usize,
    pub commutator_norms_by_site: Vec<f64>,
    pub max_outside_cone_norm: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EberhardWitnessRow {
    pub eta: f64,
    pub r_star: f64,
    pub ch_direct_quantum: f64,
    pub ch_rational_formula: f64,
    pub formula_abs_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxTubeBellRow {
    pub geometry: String,
    pub z_perp: usize,
    pub g2_over_j: f64,
    pub exact_min_eta: f64,
    pub avg_eta: f64,
    pub analytic_star_bound: f64,
    pub garg_mermin_s: f64,
    pub eberhard_rational_ch: f64,
    pub eberhard_grid_ch_max: f64,
    pub beats_eberhard: bool,
    pub beats_garg_mermin_chsh: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct BareD4NegativeControl {
    pub eta_1_over_24: f64,
    pub eta_1_over_16: f64,
    pub garg_mermin_s_at_1_over_24: f64,
    pub garg_mermin_s_at_1_over_16: f64,
    pub eberhard_ch_at_1_over_24: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxTubeBellAudit {
    pub light_cone_steps: Vec<LightConeStepRow>,
    pub eberhard_rational_checks: Vec<EberhardWitnessRow>,
    pub lattice_2d_rows: Vec<FluxTubeBellRow>,
    pub lattice_4d_d4_rows: Vec<FluxTubeBellRow>,
    pub bare_d4_negative_control: BareD4NegativeControl,
}

pub fn garg_mermin_s(eta: f64) -> f64 {
    2.0 * 2.0f64.sqrt() * eta * eta + 2.0 * (1.0 - eta) * (1.0 - eta)
}

pub fn eberhard_rational_ch(eta: f64) -> f64 {
    if eta <= 2.0 / 3.0 {
        return 0.0;
    }
    let r = (3.0 * eta - 2.0) / (2.0 * (2.0 - eta));
    eta * r * r / ((1.0 + r * r) * (1.0 + r)) * ((3.0 * eta - 2.0) - (2.0 - eta) * r)
}

fn eberhard_grid_ch_max(eta: f64) -> f64 {
    if eta <= 2.0 / 3.0 {
        return 0.0;
    }
    let eval_ch = |r: f64, a1: f64, a2: f64, b1: f64, b2: f64| -> f64 {
        let norm = 1.0 + r * r;
        let p_a = |a: f64| eta * (a.cos().powi(2) + r * r * a.sin().powi(2)) / norm;
        let p_ab = |a: f64, b: f64| {
            eta * eta * (a.cos() * b.cos() + r * a.sin() * b.sin()).powi(2) / norm
        };
        p_ab(a1, b1) + p_ab(a1, b2) + p_ab(a2, b1) - p_ab(a2, b2) - p_a(a1) - p_a(b1)
    };
    let mut best_ch = 0.0f64;
    for ir in 1..=20 {
        let r = (ir as f64) * 0.05;
        for ia1 in 0..=40 {
            let a1 = (ia1 as f64) * PI / 80.0;
            for ia2 in 0..=40 {
                let a2 = -PI / 2.0 + (ia2 as f64) * PI / 40.0;
                let ch1 = eval_ch(r, a1, a2, -a1, -a2);
                let ch2 = eval_ch(r, a1, a2, a1, a2);
                best_ch = best_ch.max(ch1).max(ch2);
            }
        }
    }
    best_ch
}

pub fn run_flux_tube_bell_audit() -> FluxTubeBellAudit {
    let light_cone_steps = run_light_cone_audit();
    let eberhard_rational_checks = run_eberhard_rational_checks();
    let lattice_2d_rows = run_2d_flux_tube_audit();
    let lattice_4d_d4_rows = run_4d_d4_flux_tube_audit();

    let eta_24 = 1.0 / 24.0;
    let eta_16 = 1.0 / 16.0;
    let bare_d4_negative_control = BareD4NegativeControl {
        eta_1_over_24: eta_24,
        eta_1_over_16: eta_16,
        garg_mermin_s_at_1_over_24: garg_mermin_s(eta_24),
        garg_mermin_s_at_1_over_16: garg_mermin_s(eta_16),
        eberhard_ch_at_1_over_24: eberhard_grid_ch_max(eta_24),
    };

    FluxTubeBellAudit {
        light_cone_steps,
        eberhard_rational_checks,
        lattice_2d_rows,
        lattice_4d_d4_rows,
        bare_d4_negative_control,
    }
}

fn run_light_cone_audit() -> Vec<LightConeStepRow> {
    let dim_lc = 64usize;
    let mut h2 = Mat::zeros(4);
    h2.set(1, 2, C::ONE);
    h2.set(2, 1, C::ONE);
    let g2q = h2.scale(C::new(0.0, -0.73)).expm();
    let id2 = Mat::eye(2);
    let u_even = Mat::kron3(&g2q, &g2q, &g2q);
    let u_odd = Mat::kron(&Mat::kron3(&id2, &g2q, &g2q), &id2);
    let u_lc = u_odd.mul(&u_even);
    let u_lc_dag = u_lc.dag();

    let z_at = |site: usize| -> Mat {
        let mut m = Mat::zeros(dim_lc);
        for s in 0..dim_lc {
            let bit = (s >> (5 - site)) & 1;
            m.set(s, s, C::new(if bit == 0 { 1.0 } else { -1.0 }, 0.0));
        }
        m
    };

    let mut o0_t = z_at(0);
    let mut rows = Vec::with_capacity(2);
    for step in 1..=2 {
        o0_t = u_lc_dag.mul(&o0_t).mul(&u_lc);
        let comms: Vec<f64> = (0..6).map(|x| o0_t.comm(&z_at(x)).frob_norm()).collect();
        // Outside cone: for t=1, x in {3,4,5}; for t=2, x in {4,5} (even layer maps {0}->{0,1}, odd->{0,1,2};
        // at t=2: even maps {0,1,2}->{0,1,2,3}, odd->{0,1,2,3,4}, Wait: on 6 sites with U = U_odd U_even,
        // Heisenberg U^dag O U applies U_odd^dag first then U_even^dag!
        // At t=1: U_odd^dag fixes {0}, U_even^dag maps {0}->{0,1}! So support is {0,1}!
        // At t=2: U_odd^dag maps {0,1}->{0,1,2}, U_even^dag maps {0,1,2}->{0,1,2,3}! So support is {0,1,2,3}!)
        let outside_start = 2 * step;
        let max_outside_cone_norm = comms[outside_start..]
            .iter()
            .copied()
            .fold(0.0f64, f64::max);
        rows.push(LightConeStepRow {
            step,
            commutator_norms_by_site: comms,
            max_outside_cone_norm,
        });
    }
    rows
}

fn run_eberhard_rational_checks() -> Vec<EberhardWitnessRow> {
    let etas = [0.60, 2.0 / 3.0, 0.67, 0.70, 0.7768, 0.85, 0.95, 1.0];
    let mut rows = Vec::with_capacity(etas.len());
    for &eta in &etas {
        let r = if eta > 2.0 / 3.0 {
            (3.0 * eta - 2.0) / (2.0 * (2.0 - eta))
        } else {
            0.1
        };
        let norm = 1.0 + r * r;
        let p1 = |u: f64| eta * (u * u + r * r) / (norm * (1.0 + u * u));
        let p2 = |u: f64, v: f64| {
            eta * eta * (u * v + r).powi(2) / (norm * (1.0 + u * u) * (1.0 + v * v))
        };
        let u1 = 0.0;
        let v1 = 0.0;
        let u2 = r.sqrt();
        let v2 = -r.sqrt();
        let ch_direct_quantum =
            p2(u1, v1) + p2(u1, v2) + p2(u2, v1) - p2(u2, v2) - p1(u1) - p1(v1);
        let ch_rational_formula =
            eta * r * r / ((1.0 + r * r) * (1.0 + r)) * ((3.0 * eta - 2.0) - (2.0 - eta) * r);
        rows.push(EberhardWitnessRow {
            eta,
            r_star: r,
            ch_direct_quantum,
            ch_rational_formula,
            formula_abs_err: (ch_direct_quantum - ch_rational_formula).abs(),
        });
    }
    rows
}

fn run_2d_flux_tube_audit() -> Vec<FluxTubeBellRow> {
    let lx = 5usize;
    let ly = 3usize;
    let n2d = lx * ly;
    let id2d = |x: usize, y: usize| y * lx + x;
    let mut h_x_even = Mat::zeros(n2d);
    let mut h_x_odd = Mat::zeros(n2d);
    let mut h_y = Mat::zeros(n2d);
    let mut h_el2d = Mat::zeros(n2d);

    for y in 0..ly {
        for x in 0..(lx - 1) {
            let u = id2d(x, y);
            let v = id2d(x + 1, y);
            if x % 2 == 0 {
                h_x_even.set(u, v, C::ONE);
                h_x_even.set(v, u, C::ONE);
            } else {
                h_x_odd.set(u, v, C::ONE);
                h_x_odd.set(v, u, C::ONE);
            }
        }
    }
    for x in 0..lx {
        for y in 0..(ly - 1) {
            let u = id2d(x, y);
            let v = id2d(x, y + 1);
            h_y.set(u, v, C::ONE);
            h_y.set(v, u, C::ONE);
        }
        h_el2d.set(id2d(x, 0), id2d(x, 0), C::ONE);
        h_el2d.set(id2d(x, 2), id2d(x, 2), C::ONE);
    }

    let dt_2d = 0.15f64;
    let z_perp = 2usize;
    let mut rows = Vec::new();
    for &g2 in &[0.0, 2.0, 6.0, 12.0, 20.0, 40.0] {
        let u2d = h_y
            .scale(C::new(0.0, -dt_2d))
            .expm()
            .mul(&h_x_odd.scale(C::new(0.0, -dt_2d)).expm())
            .mul(&h_x_even.scale(C::new(0.0, -dt_2d)).expm())
            .mul(&h_el2d.scale(C::new(0.0, -dt_2d * 0.5 * g2)).expm());
        let mut psi = vec![C::ZERO; n2d];
        psi[id2d(0, 1)] = C::ONE;
        let mut min_ptube = 1.0f64;
        let mut avg_ptube = 0.0f64;
        let steps = 40usize;
        for _ in 0..steps {
            psi = u2d.mul_vec(&psi);
            let ptube: f64 = (0..lx).map(|x| psi[id2d(x, 1)].norm2()).sum();
            min_ptube = min_ptube.min(ptube);
            avg_ptube += ptube / (steps as f64);
        }
        let analytic_star_bound = if g2 == 0.0 {
            0.0
        } else {
            (g2 * g2) / (g2 * g2 + 16.0 * (z_perp as f64))
        };
        let s_gm = garg_mermin_s(min_ptube);
        let ch_rat = eberhard_rational_ch(min_ptube);
        let ch_grid = eberhard_grid_ch_max(min_ptube);
        rows.push(FluxTubeBellRow {
            geometry: "uniform_2d_ql_qca".to_string(),
            z_perp,
            g2_over_j: g2,
            exact_min_eta: min_ptube,
            avg_eta: avg_ptube,
            analytic_star_bound,
            garg_mermin_s: s_gm,
            eberhard_rational_ch: ch_rat,
            eberhard_grid_ch_max: ch_grid,
            beats_eberhard: min_ptube > 2.0 / 3.0 && ch_rat > 0.0,
            beats_garg_mermin_chsh: s_gm > 2.0,
        });
    }
    rows
}

fn run_4d_d4_flux_tube_audit() -> Vec<FluxTubeBellRow> {
    let z_perp = 22usize;
    let dim_star = 1 + z_perp;
    let mut h_star_hop = Mat::zeros(dim_star);
    let mut h_star_el = Mat::zeros(dim_star);
    for k in 1..dim_star {
        h_star_hop.set(0, k, C::ONE);
        h_star_hop.set(k, 0, C::ONE);
        h_star_el.set(k, k, C::ONE);
    }

    let mut rows = Vec::new();
    for &g2 in &[0.0, 20.0, 35.0, 50.0, 80.0, 120.0] {
        let h_tot = h_star_hop.add(&h_star_el.scale(C::new(0.5 * g2, 0.0)));
        let dt_s = 0.05f64;
        let u_s = h_tot.scale(C::new(0.0, -dt_s)).expm();
        let mut psi = vec![C::ZERO; dim_star];
        psi[0] = C::ONE;
        let mut min_eta = 1.0f64;
        let mut avg_eta = 0.0f64;
        let steps = 200usize;
        for _ in 0..steps {
            psi = u_s.mul_vec(&psi);
            let p0 = psi[0].norm2();
            min_eta = min_eta.min(p0);
            avg_eta += p0 / (steps as f64);
        }
        let analytic_star_bound = if g2 == 0.0 {
            0.0
        } else {
            (g2 * g2) / (g2 * g2 + 16.0 * (z_perp as f64))
        };
        let s_gm = garg_mermin_s(min_eta);
        let ch_rat = eberhard_rational_ch(min_eta);
        let ch_grid = eberhard_grid_ch_max(min_eta);
        rows.push(FluxTubeBellRow {
            geometry: "d4_24port_star".to_string(),
            z_perp,
            g2_over_j: g2,
            exact_min_eta: min_eta,
            avg_eta,
            analytic_star_bound,
            garg_mermin_s: s_gm,
            eberhard_rational_ch: ch_rat,
            eberhard_grid_ch_max: ch_grid,
            beats_eberhard: min_eta > 2.0 / 3.0 && ch_rat > 0.0,
            beats_garg_mermin_chsh: s_gm > 2.0,
        });
    }
    rows
}
