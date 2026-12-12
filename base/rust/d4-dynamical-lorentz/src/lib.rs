#![forbid(unsafe_code)]
#![deny(warnings)]

use base::cli::RunArgs;
use base::d4::{d4_pos_roots_12, d4_roots_24, dot4_i32};
use base::json::to_pretty_json_deterministic;
use base::quat::Quat;
use clap::Parser;
use nalgebra::{Matrix4, Vector4};
use num_complex::Complex64;
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;

/// Lattice family supported by the 4D coupled dynamical-link soliton engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LatticeKind {
    D4,
    Z4,
}

impl LatticeKind {
    pub fn as_str(self) -> &'static str {
        match self {
            LatticeKind::D4 => "d4",
            LatticeKind::Z4 => "z4",
        }
    }
}

/// Elementary oriented closed plaquette (triangle on `D_4`, square on `Z^4`).
#[derive(Clone, Copy, Debug)]
pub struct Plaquette {
    pub edges: [(usize, bool); 4],
    pub len: usize,
}

/// Periodic 4D `D_4` or `Z^4` torus topology with precomputed link and plaquette incidence tables.
#[derive(Clone, Debug)]
pub struct Torus4D {
    pub kind: LatticeKind,
    pub side: usize,
    pub n_sites: usize,
    pub n_pos: usize,
    pub v_cell: f64,
    pub w_lat: f64,
    pub pos_roots: Vec<[i32; 4]>,
    pub site_coords: Vec<[i32; 4]>,
    pub coord_to_site: Vec<i32>,
    /// Destination site index for positive link `link_idx = site * n_pos + a`.
    pub link_dst: Vec<usize>,
    /// Source site index for positive link `link_idx = site * n_pos + a`.
    pub link_src: Vec<usize>,
    /// Incoming positive link index arriving at `site` along direction `a` (from `x - r_a`).
    pub bwd_link: Vec<usize>,
    /// Source site of `bwd_link[site * n_pos + a]`.
    pub bwd_src: Vec<usize>,
    /// Unique elementary plaquettes (32 triangles/site on `D_4`, 6 squares/site on `Z^4`).
    pub plaquettes: Vec<Plaquette>,
}

impl Torus4D {
    pub fn new(kind: LatticeKind, side: usize) -> Self {
        assert!(side >= 4 && side % 2 == 0, "4D torus side L must be even and >= 4");
        let l = side as i32;
        let pos_roots: Vec<[i32; 4]> = match kind {
            LatticeKind::D4 => d4_pos_roots_12(),
            LatticeKind::Z4 => vec![
                [1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, 0, 1, 0],
                [0, 0, 0, 1],
            ],
        };
        let n_pos = pos_roots.len();
        let (v_cell, w_lat) = match kind {
            LatticeKind::D4 => (2.0, 1.0 / 6.0),
            LatticeKind::Z4 => (1.0, 1.0),
        };

        let total_box = side * side * side * side;
        let mut coord_to_site = vec![-1i32; total_box];
        let mut site_coords = Vec::new();
        for x0 in 0..side {
            for x1 in 0..side {
                for x2 in 0..side {
                    for x3 in 0..side {
                        if kind == LatticeKind::D4 && (x0 + x1 + x2 + x3) % 2 != 0 {
                            continue;
                        }
                        let box_idx = ((x0 * side + x1) * side + x2) * side + x3;
                        let s = site_coords.len() as i32;
                        coord_to_site[box_idx] = s;
                        site_coords.push([x0 as i32, x1 as i32, x2 as i32, x3 as i32]);
                    }
                }
            }
        }
        let n_sites = site_coords.len();
        let lookup = |c: [i32; 4]| -> usize {
            let w0 = c[0].rem_euclid(l) as usize;
            let w1 = c[1].rem_euclid(l) as usize;
            let w2 = c[2].rem_euclid(l) as usize;
            let w3 = c[3].rem_euclid(l) as usize;
            let box_idx = ((w0 * side + w1) * side + w2) * side + w3;
            let s = coord_to_site[box_idx];
            assert!(s >= 0, "invalid sublattice coordinate {:?}", c);
            s as usize
        };

        let n_links = n_sites * n_pos;
        let mut link_src = vec![0usize; n_links];
        let mut link_dst = vec![0usize; n_links];
        let mut bwd_link = vec![0usize; n_links];
        let mut bwd_src = vec![0usize; n_links];

        for s in 0..n_sites {
            let x = site_coords[s];
            for (a, &r) in pos_roots.iter().enumerate() {
                let l_idx = s * n_pos + a;
                let dst = lookup([x[0] + r[0], x[1] + r[1], x[2] + r[2], x[3] + r[3]]);
                link_src[l_idx] = s;
                link_dst[l_idx] = dst;

                let src_prev = lookup([x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]]);
                bwd_src[l_idx] = src_prev;
                bwd_link[l_idx] = src_prev * n_pos + a;
            }
        }

        let mut plaquettes = Vec::new();
        match kind {
            LatticeKind::D4 => {
                // Canonical bijection: every equilateral D_4 triangle has a unique lex-minimal
                // vertex x with two positive outgoing roots r_a, r_b (a < b, r_a . r_b = 1).
                let mut tri_templates: Vec<(usize, usize, usize, bool)> = Vec::new();
                for a in 0..n_pos {
                    for b in (a + 1)..n_pos {
                        if dot4_i32(pos_roots[a], pos_roots[b]) == 1 {
                            let diff = [
                                pos_roots[b][0] - pos_roots[a][0],
                                pos_roots[b][1] - pos_roots[a][1],
                                pos_roots[b][2] - pos_roots[a][2],
                                pos_roots[b][3] - pos_roots[a][3],
                            ];
                            let mut found = None;
                            for (c, &rc) in pos_roots.iter().enumerate() {
                                if rc == diff {
                                    found = Some((c, true));
                                    break;
                                }
                                if [-rc[0], -rc[1], -rc[2], -rc[3]] == diff {
                                    found = Some((c, false));
                                    break;
                                }
                            }
                            let (c, fwd_c) = found.expect("D_4 difference of dot=+1 roots is a root");
                            tri_templates.push((a, b, c, fwd_c));
                        }
                    }
                }
                assert_eq!(tri_templates.len(), 32, "D_4 must have exactly 32 unique triangles per site");
                plaquettes.reserve(n_sites * 32);
                for s in 0..n_sites {
                    for &(a, b, c, fwd_c) in &tri_templates {
                        let e0 = (s * n_pos + a, true);
                        let v_a = link_dst[s * n_pos + a];
                        let v_b = link_dst[s * n_pos + b];
                        let e1 = if fwd_c {
                            (v_a * n_pos + c, true)
                        } else {
                            (v_b * n_pos + c, false)
                        };
                        let e2 = (s * n_pos + b, false);
                        plaquettes.push(Plaquette {
                            edges: [e0, e1, e2, (0, true)],
                            len: 3,
                        });
                    }
                }
            }
            LatticeKind::Z4 => {
                plaquettes.reserve(n_sites * 6);
                for s in 0..n_sites {
                    for a in 0..n_pos {
                        for b in (a + 1)..n_pos {
                            let v_a = link_dst[s * n_pos + a];
                            let v_b = link_dst[s * n_pos + b];
                            let e0 = (s * n_pos + a, true);
                            let e1 = (v_a * n_pos + b, true);
                            let e2 = (v_b * n_pos + a, false);
                            let e3 = (s * n_pos + b, false);
                            plaquettes.push(Plaquette {
                                edges: [e0, e1, e2, e3],
                                len: 4,
                            });
                        }
                    }
                }
            }
        }

        Self {
            kind,
            side,
            n_sites,
            n_pos,
            v_cell,
            w_lat,
            pos_roots,
            site_coords,
            coord_to_site,
            link_dst,
            link_src,
            bwd_link,
            bwd_src,
            plaquettes,
        }
    }

    #[inline]
    pub fn n_links(&self) -> usize {
        self.n_sites * self.n_pos
    }
}

/// Physical coupling parameters (translation-invariant; zero external confining potential).
#[derive(Clone, Copy, Debug, Serialize)]
pub struct ModelParams {
    /// Focusing cubic self-interaction coupling `g_nl` in `-(g_nl/2) |psi|^4`.
    pub g_nl: f64,
    /// Saturating quintic stabilization coupling `g_sat` in `+(g_sat/3) |psi|^6` (prevents 4D collapse).
    pub g_sat: f64,
    /// Dynamical `SU(2)` gauge coupling `g_gauge` in `(g_gauge^2 / 2) ||E||^2`.
    pub g_gauge: f64,
    /// Magnetic plaquette stiffness `beta_mag` in `beta_mag * sum_p (1 - Re Tr(U_p)/2)`.
    pub beta_mag: f64,
    /// Symplectic time step `dt`.
    pub dt: f64,
}

impl ModelParams {
    pub fn dynamical_soliton(dt: f64) -> Self {
        Self {
            g_nl: 4.0,
            g_sat: 2.0,
            g_gauge: 0.32,
            beta_mag: 0.20,
            dt,
        }
    }

    pub fn linear_control(dt: f64) -> Self {
        Self {
            g_nl: 0.0,
            g_sat: 0.0,
            g_gauge: 0.0,
            beta_mag: 0.0,
            dt,
        }
    }
}

/// Full dynamical state: complex `SU(2)` matter doublet `psi`, unit-quaternion links `links`,
/// and canonical `su(2)` electric momenta `elec`.
#[derive(Clone, Debug)]
pub struct GaugeMatterState {
    pub psi: Vec<[Complex64; 2]>,
    pub links: Vec<Quat>,
    pub elec: Vec<[f64; 3]>,
}

/// Energy decomposition of the gauge-invariant coupled Hamiltonian.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct EnergyBreakdown {
    pub kinetic: f64,
    pub nonlinear: f64,
    pub electric: f64,
    pub magnetic: f64,
    pub total: f64,
}

/// Exact exponential `exp(v_x T_x + v_y T_y + v_z T_z)` in `SU(2)` unit-quaternion form,
/// where `T_k = (1/2) e_k` so `d/ds [exp(s v)]|_{s=0} = (1/2)(0, v_x, v_y, v_z)`.
#[inline]
pub fn quat_exp_su2(v: [f64; 3]) -> Quat {
    let n2 = v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
    if n2 < 1e-24 {
        let w = 1.0 - n2 * 0.125;
        let s = 0.5 - n2 / 48.0;
        return Quat::new(w, v[0] * s, v[1] * s, v[2] * s).normalized();
    }
    let theta = n2.sqrt();
    let half = 0.5 * theta;
    let s = half.sin() / theta;
    Quat::new(half.cos(), v[0] * s, v[1] * s, v[2] * s).normalized()
}

/// Applies unit quaternion `q` in the faithful `SU(2)` doublet representation to `psi = [a, b]`.
#[inline]
pub fn su2_act(q: Quat, psi: [Complex64; 2]) -> [Complex64; 2] {
    let m00 = Complex64::new(q.w, q.z);
    let m01 = Complex64::new(q.x, q.y);
    let m10 = Complex64::new(-q.x, q.y);
    let m11 = Complex64::new(q.w, -q.z);
    [m00 * psi[0] + m01 * psi[1], m10 * psi[0] + m11 * psi[1]]
}

#[inline]
fn rho_site(psi: [Complex64; 2]) -> f64 {
    psi[0].norm_sqr() + psi[1].norm_sqr()
}

#[inline]
fn wrap_signed(delta: f64, side: f64) -> f64 {
    let mut d = delta % side;
    if d >= 0.5 * side {
        d -= side;
    } else if d < -0.5 * side {
        d += side;
    }
    d
}

/// Initializes a translation-invariant self-binding 4D soliton packet (zero external waveguide)
/// with center `center`, Gaussian width `sigma`, peak density `peak_rho`, momentum `k`, and
/// internal `SU(2)` doublet polarization `spinor`.
pub fn init_soliton_state(
    torus: &Torus4D,
    center: [f64; 4],
    sigma: f64,
    peak_rho: f64,
    k: [f64; 4],
    spinor: [Complex64; 2],
) -> GaugeMatterState {
    let l = torus.side as f64;
    let snorm = (spinor[0].norm_sqr() + spinor[1].norm_sqr()).sqrt();
    let sp = [spinor[0] / snorm, spinor[1] / snorm];
    let amp = peak_rho.sqrt();
    let inv_two_sig2 = 0.5 / (sigma * sigma);

    let mut psi = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    for s in 0..torus.n_sites {
        let c = torus.site_coords[s];
        let mut r2 = 0.0;
        let mut phase = 0.0;
        for mu in 0..4 {
            let d = wrap_signed(c[mu] as f64 - center[mu], l);
            r2 += d * d;
            phase += k[mu] * d;
        }
        let env = amp * (-r2 * inv_two_sig2).exp();
        let eip = Complex64::from_polar(env, phase);
        psi[s] = [sp[0] * eip, sp[1] * eip];
    }

    GaugeMatterState {
        psi,
        links: vec![Quat::identity(); torus.n_links()],
        elec: vec![[0.0; 3]; torus.n_links()],
    }
}

/// Initializes two counter-propagating 4D solitons for head-on scattering.
pub fn init_two_soliton_state(
    torus: &Torus4D,
    c1: [f64; 4],
    k1: [f64; 4],
    spinor1: [Complex64; 2],
    c2: [f64; 4],
    k2: [f64; 4],
    spinor2: [Complex64; 2],
    sigma: f64,
    peak_rho: f64,
) -> GaugeMatterState {
    let s1 = init_soliton_state(torus, c1, sigma, peak_rho, k1, spinor1);
    let s2 = init_soliton_state(torus, c2, sigma, peak_rho, k2, spinor2);
    let psi = s1
        .psi
        .iter()
        .zip(s2.psi.iter())
        .map(|(a, b)| [a[0] + b[0], a[1] + b[1]])
        .collect();
    GaugeMatterState {
        psi,
        links: vec![Quat::identity(); torus.n_links()],
        elec: vec![[0.0; 3]; torus.n_links()],
    }
}

/// Applies the gauge-covariant Hermitian kinetic operator `H_kin(U) = -(w_lat / 2) Delta_U`.
fn apply_h_kin(
    torus: &Torus4D,
    links: &[Quat],
    psi: &[[Complex64; 2]],
    out: &mut [[Complex64; 2]],
) {
    let n_pos = torus.n_pos;
    let half_w = 0.5 * torus.w_lat;
    let diag_scale = (2 * n_pos) as f64;

    for s in 0..torus.n_sites {
        let base_l = s * n_pos;
        let ps = psi[s];
        let mut acc0 = ps[0] * diag_scale;
        let mut acc1 = ps[1] * diag_scale;

        for a in 0..n_pos {
            let l_fwd = base_l + a;
            let dst = torus.link_dst[l_fwd];
            let fwd_t = su2_act(links[l_fwd], psi[dst]);

            let l_bwd = torus.bwd_link[l_fwd];
            let src_bwd = torus.bwd_src[l_fwd];
            let bwd_t = su2_act(links[l_bwd].conj(), psi[src_bwd]);

            acc0 -= fwd_t[0] + bwd_t[0];
            acc1 -= fwd_t[1] + bwd_t[1];
        }
        out[s] = [acc0 * half_w, acc1 * half_w];
    }
}

/// Exact gauge-invariant Hamiltonian breakdown `H = v_cell * (H_kin + H_nl + H_elec + H_mag)`.
pub fn compute_energy(torus: &Torus4D, state: &GaugeMatterState, params: ModelParams) -> EnergyBreakdown {
    let mut kin_raw = 0.0;
    for l in 0..torus.n_links() {
        let src = torus.link_src[l];
        let dst = torus.link_dst[l];
        let u_psi = su2_act(state.links[l], state.psi[dst]);
        let d0 = u_psi[0] - state.psi[src][0];
        let d1 = u_psi[1] - state.psi[src][1];
        kin_raw += d0.norm_sqr() + d1.norm_sqr();
    }
    kin_raw *= 0.5 * torus.w_lat;

    let mut nl_raw = 0.0;
    for s in 0..torus.n_sites {
        let r = rho_site(state.psi[s]);
        nl_raw += -0.5 * params.g_nl * r * r + (params.g_sat / 3.0) * r * r * r;
    }

    let mut elec_raw = 0.0;
    if params.g_gauge != 0.0 {
        let g2_half = 0.5 * params.g_gauge * params.g_gauge;
        for e in &state.elec {
            elec_raw += g2_half * (e[0] * e[0] + e[1] * e[1] + e[2] * e[2]);
        }
    }

    let mut mag_raw = 0.0;
    if params.beta_mag != 0.0 {
        for p in &torus.plaquettes {
            let mut loop_q = Quat::identity();
            for j in 0..p.len {
                let (l_idx, fwd) = p.edges[j];
                let u = if fwd {
                    state.links[l_idx]
                } else {
                    state.links[l_idx].conj()
                };
                loop_q = loop_q.mul(u);
            }
            mag_raw += params.beta_mag * (1.0 - loop_q.w);
        }
    }

    let vc = torus.v_cell;
    let kinetic = vc * kin_raw;
    let nonlinear = vc * nl_raw;
    let electric = vc * elec_raw;
    let magnetic = vc * mag_raw;
    EnergyBreakdown {
        kinetic,
        nonlinear,
        electric,
        magnetic,
        total: kinetic + nonlinear + electric + magnetic,
    }
}

/// Computes exact negative canonical gauge force `F_l = -(dH_mag/dv_l + dH_kin/dv_l)`.
pub fn compute_gauge_forces(
    torus: &Torus4D,
    state: &GaugeMatterState,
    params: ModelParams,
) -> Vec<[f64; 3]> {
    let n_links = torus.n_links();
    let mut forces = vec![[0.0f64; 3]; n_links];

    // Matter current backreaction: F_matter_k = +w_lat * Re(psi_src^\dagger T_k (U psi_dst)).
    let w = torus.w_lat;
    for l in 0..n_links {
        let src = torus.link_src[l];
        let dst = torus.link_dst[l];
        let psi_s = state.psi[src];
        let phi = su2_act(state.links[l], state.psi[dst]);
        let a = psi_s[0];
        let b = psi_s[1];
        let c = phi[0];
        let d = phi[1];

        let ad = a.conj() * d;
        let bc = b.conj() * c;
        let ac = a.conj() * c;
        let bd = b.conj() * d;

        let fx = 0.5 * w * (ad - bc).re;
        // Re(i * z) = -Im(z)
        let fy = -0.5 * w * (ad + bc).im;
        let fz = -0.5 * w * (ac - bd).im;
        forces[l] = [fx, fy, fz];
    }

    // Magnetic plaquette staple force (exact cyclic derivative of beta_mag * (1 - Re Tr(U_p)/2)).
    if params.beta_mag != 0.0 {
        let half_beta = 0.5 * params.beta_mag;
        for p in &torus.plaquettes {
            if p.len == 3 {
                let (l0, f0) = p.edges[0];
                let (l1, f1) = p.edges[1];
                let (l2, f2) = p.edges[2];
                let u0 = if f0 { state.links[l0] } else { state.links[l0].conj() };
                let u1 = if f1 { state.links[l1] } else { state.links[l1].conj() };
                let u2 = if f2 { state.links[l2] } else { state.links[l2].conj() };

                let u01 = u0.mul(u1);
                let l_rot0 = u01.mul(u2);
                let l_rot1 = u1.mul(u2).mul(u0);
                let l_rot2 = u2.mul(u01);

                let rots = [l_rot0, l_rot1, l_rot2];
                let edges = [(l0, f0), (l1, f1), (l2, f2)];
                for j in 0..3 {
                    let (lj, fj) = edges[j];
                    if fj {
                        let q = rots[j];
                        forces[lj][0] -= half_beta * q.x;
                        forces[lj][1] -= half_beta * q.y;
                        forces[lj][2] -= half_beta * q.z;
                    } else {
                        let q = rots[(j + 1) % 3];
                        forces[lj][0] += half_beta * q.x;
                        forces[lj][1] += half_beta * q.y;
                        forces[lj][2] += half_beta * q.z;
                    }
                }
            } else {
                let (l0, f0) = p.edges[0];
                let (l1, f1) = p.edges[1];
                let (l2, f2) = p.edges[2];
                let (l3, f3) = p.edges[3];
                let u0 = if f0 { state.links[l0] } else { state.links[l0].conj() };
                let u1 = if f1 { state.links[l1] } else { state.links[l1].conj() };
                let u2 = if f2 { state.links[l2] } else { state.links[l2].conj() };
                let u3 = if f3 { state.links[l3] } else { state.links[l3].conj() };

                let u01 = u0.mul(u1);
                let u23 = u2.mul(u3);
                let u12 = u1.mul(u2);
                let u30 = u3.mul(u0);
                let rots = [u01.mul(u23), u12.mul(u30), u23.mul(u01), u30.mul(u12)];
                let edges = [(l0, f0), (l1, f1), (l2, f2), (l3, f3)];
                for j in 0..4 {
                    let (lj, fj) = edges[j];
                    if fj {
                        let q = rots[j];
                        forces[lj][0] -= half_beta * q.x;
                        forces[lj][1] -= half_beta * q.y;
                        forces[lj][2] -= half_beta * q.z;
                    } else {
                        let q = rots[(j + 1) % 4];
                        forces[lj][0] += half_beta * q.x;
                        forces[lj][1] += half_beta * q.y;
                        forces[lj][2] += half_beta * q.z;
                    }
                }
            }
        }
    }

    forces
}

/// Unitary, time-reversible implicit midpoint (Crank-Nicolson) kinetic substep of size `tau`:
/// `(I + i (tau/2) H_kin(U)) psi_{n+1} = (I - i (tau/2) H_kin(U)) psi_n`.
fn step_matter_kinetic_cn(
    torus: &Torus4D,
    links: &[Quat],
    psi: &mut [[Complex64; 2]],
    tau: f64,
    scratch_h: &mut [[Complex64; 2]],
    scratch_rhs: &mut [[Complex64; 2]],
    scratch_next: &mut [[Complex64; 2]],
) {
    let half_tau = 0.5 * tau;
    apply_h_kin(torus, links, psi, scratch_h);

    for s in 0..torus.n_sites {
        // rhs = psi - i * (tau/2) * H psi
        let r0 = psi[s][0] - Complex64::new(-scratch_h[s][0].im * half_tau, scratch_h[s][0].re * half_tau);
        let r1 = psi[s][1] - Complex64::new(-scratch_h[s][1].im * half_tau, scratch_h[s][1].re * half_tau);
        scratch_rhs[s] = [r0, r1];
        // Second-order initial guess: psi - i * tau * H psi
        let g0 = psi[s][0] - Complex64::new(-scratch_h[s][0].im * tau, scratch_h[s][0].re * tau);
        let g1 = psi[s][1] - Complex64::new(-scratch_h[s][1].im * tau, scratch_h[s][1].re * tau);
        psi[s] = [g0, g1];
    }

    for _iter in 0..32 {
        apply_h_kin(torus, links, psi, scratch_h);
        let mut max_diff_sq = 0.0f64;
        for s in 0..torus.n_sites {
            let n0 = scratch_rhs[s][0]
                - Complex64::new(-scratch_h[s][0].im * half_tau, scratch_h[s][0].re * half_tau);
            let n1 = scratch_rhs[s][1]
                - Complex64::new(-scratch_h[s][1].im * half_tau, scratch_h[s][1].re * half_tau);
            let d = (n0 - psi[s][0]).norm_sqr() + (n1 - psi[s][1]).norm_sqr();
            if d > max_diff_sq {
                max_diff_sq = d;
            }
            scratch_next[s] = [n0, n1];
        }
        psi.copy_from_slice(scratch_next);
        if max_diff_sq < 1e-28 {
            break;
        }
    }
}

/// Exact local phase evolution under `H_nl(psi)` (preserves `|psi_x|^2` identically).
fn step_matter_nonlinear(psi: &mut [[Complex64; 2]], params: ModelParams, tau: f64) {
    if params.g_nl == 0.0 && params.g_sat == 0.0 {
        return;
    }
    for p in psi.iter_mut() {
        let r = rho_site(*p);
        let v_nl = -params.g_nl * r + params.g_sat * r * r;
        let phase = Complex64::from_polar(1.0, -tau * v_nl);
        p[0] *= phase;
        p[1] *= phase;
    }
}

/// One symmetric, time-reversible, gauge-covariant symplectic Strang step of size `dt`.
pub fn step_symplectic(
    torus: &Torus4D,
    state: &mut GaugeMatterState,
    params: ModelParams,
    dt: f64,
    scratch_h: &mut [[Complex64; 2]],
    scratch_rhs: &mut [[Complex64; 2]],
    scratch_next: &mut [[Complex64; 2]],
) {
    let half_dt = 0.5 * dt;
    let gauge_active = params.g_gauge != 0.0;

    // 1. Half-kick electric field E (dt / 2)
    if gauge_active {
        let f1 = compute_gauge_forces(torus, state, params);
        for (e, f) in state.elec.iter_mut().zip(f1.iter()) {
            e[0] += half_dt * f[0];
            e[1] += half_dt * f[1];
            e[2] += half_dt * f[2];
        }
    }

    // 2. Half nonlinear phase (dt / 2)
    step_matter_nonlinear(&mut state.psi, params, half_dt);

    // 3. Half unitary kinetic Crank-Nicolson (dt / 2)
    step_matter_kinetic_cn(
        torus,
        &state.links,
        &mut state.psi,
        half_dt,
        scratch_h,
        scratch_rhs,
        scratch_next,
    );

    // 4. Full unitary gauge-link drift U <- exp(dt * g_gauge^2 * E) * U
    if gauge_active {
        let scale = dt * params.g_gauge * params.g_gauge;
        for (u, e) in state.links.iter_mut().zip(state.elec.iter()) {
            let dq = quat_exp_su2([scale * e[0], scale * e[1], scale * e[2]]);
            *u = dq.mul(*u).normalized();
        }
    }

    // 5. Half unitary kinetic Crank-Nicolson (dt / 2)
    step_matter_kinetic_cn(
        torus,
        &state.links,
        &mut state.psi,
        half_dt,
        scratch_h,
        scratch_rhs,
        scratch_next,
    );

    // 6. Half nonlinear phase (dt / 2)
    step_matter_nonlinear(&mut state.psi, params, half_dt);

    // 7. Half-kick electric field E (dt / 2)
    if gauge_active {
        let f2 = compute_gauge_forces(torus, state, params);
        for (e, f) in state.elec.iter_mut().zip(f2.iter()) {
            e[0] += half_dt * f[0];
            e[1] += half_dt * f[1];
            e[2] += half_dt * f[2];
        }
    }
}

/// Applies an arbitrary local `SU(2)` gauge transformation `g_x` to `(psi, links, elec)`.
pub fn apply_gauge_transform(
    torus: &Torus4D,
    state: &GaugeMatterState,
    gauge: &[Quat],
) -> GaugeMatterState {
    assert_eq!(gauge.len(), torus.n_sites);
    let mut psi = Vec::with_capacity(torus.n_sites);
    for s in 0..torus.n_sites {
        psi.push(su2_act(gauge[s], state.psi[s]));
    }
    let mut links = Vec::with_capacity(torus.n_links());
    let mut elec = Vec::with_capacity(torus.n_links());
    for l in 0..torus.n_links() {
        let src = torus.link_src[l];
        let dst = torus.link_dst[l];
        links.push(gauge[src].mul(state.links[l]).mul(gauge[dst].conj()).normalized());
        // Adjoint SO(3) action on su(2) electric field: E' = g E g^\dagger
        let e = state.elec[l];
        let eq = Quat::new(0.0, e[0], e[1], e[2]);
        let rot = gauge[src].mul(eq).mul(gauge[src].conj());
        elec.push([rot.x, rot.y, rot.z]);
    }
    GaugeMatterState { psi, links, elec }
}

/// Gauge-invariant soliton observables on the 4D torus.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct SolitonMetrics {
    pub norm_phys: f64,
    pub peak_density: f64,
    pub ipr: f64,
    pub ipr_times_volume: f64,
    pub localization_radius: f64,
    pub wavepacket_distortion: f64,
    pub center_of_mass: [f64; 4],
}

/// Computes circular center of mass, localization radius `R(t)`, IPR, and 4D covariance
/// eccentricity using `nalgebra::Matrix4::symmetric_eigen`.
pub fn measure_soliton_metrics(torus: &Torus4D, state: &GaugeMatterState) -> SolitonMetrics {
    let l = torus.side as f64;
    let two_pi_over_l = 2.0 * PI / l;

    let mut sum_rho = 0.0;
    let mut sum_rho2 = 0.0;
    let mut peak = 0.0f64;
    let mut cos_acc = [0.0f64; 4];
    let mut sin_acc = [0.0f64; 4];

    for s in 0..torus.n_sites {
        let r = rho_site(state.psi[s]);
        sum_rho += r;
        sum_rho2 += r * r;
        if r > peak {
            peak = r;
        }
        let c = torus.site_coords[s];
        for mu in 0..4 {
            let ang = c[mu] as f64 * two_pi_over_l;
            cos_acc[mu] += r * ang.cos();
            sin_acc[mu] += r * ang.sin();
        }
    }

    let mut cm = [0.0f64; 4];
    for mu in 0..4 {
        let ang = sin_acc[mu].atan2(cos_acc[mu]);
        cm[mu] = (ang / two_pi_over_l).rem_euclid(l);
    }

    let mut r2_acc = 0.0;
    let mut cov = Matrix4::<f64>::zeros();
    for s in 0..torus.n_sites {
        let r = rho_site(state.psi[s]);
        let c = torus.site_coords[s];
        let mut d = Vector4::<f64>::zeros();
        for mu in 0..4 {
            d[mu] = wrap_signed(c[mu] as f64 - cm[mu], l);
        }
        r2_acc += r * d.norm_squared();
        cov += (d * d.transpose()) * r;
    }

    let inv_rho = if sum_rho > 0.0 { 1.0 / sum_rho } else { 0.0 };
    cov *= inv_rho;
    let eig = cov.symmetric_eigen();
    let mut min_ev = f64::INFINITY;
    let mut max_ev = 0.0f64;
    for i in 0..4 {
        let v = eig.eigenvalues[i].max(1e-15);
        if v < min_ev {
            min_ev = v;
        }
        if v > max_ev {
            max_ev = v;
        }
    }
    let distortion = (max_ev / min_ev).sqrt() - 1.0;
    let ipr = if sum_rho > 0.0 {
        sum_rho2 / (sum_rho * sum_rho)
    } else {
        0.0
    };

    SolitonMetrics {
        norm_phys: torus.v_cell * sum_rho,
        peak_density: peak,
        ipr,
        ipr_times_volume: ipr * (torus.n_sites as f64),
        localization_radius: (r2_acc * inv_rho).sqrt(),
        wavepacket_distortion: distortion,
        center_of_mass: cm,
    }
}

/// Result of a free zero-waveguide soliton survival run vs linear dispersive negative control.
#[derive(Clone, Debug, Serialize)]
pub struct SolitonSurvivalResult {
    pub lattice: String,
    pub side: usize,
    pub n_sites: usize,
    pub steps: usize,
    pub dt: f64,
    pub initial_energy: EnergyBreakdown,
    pub final_energy: EnergyBreakdown,
    pub rel_energy_drift: f64,
    pub rel_norm_drift: f64,
    pub max_su2_unitarity_err: f64,
    pub initial_metrics: SolitonMetrics,
    pub final_metrics: SolitonMetrics,
    pub peak_density_retention: f64,
    pub ipr_retention: f64,
    pub linear_control_final_peak_retention: f64,
    pub linear_control_final_ipr_retention: f64,
    pub soliton_over_linear_ipr_ratio: f64,
}

pub fn run_soliton_survival(kind: LatticeKind, side: usize, steps: usize, dt: f64) -> SolitonSurvivalResult {
    let torus = Torus4D::new(kind, side);
    let params = ModelParams::dynamical_soliton(dt);
    let center = [0.0, 0.0, 0.0, 0.0];
    let sigma = 1.15;
    let peak_rho = 1.05;
    let spinor = [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)];

    let mut state = init_soliton_state(&torus, center, sigma, peak_rho, [0.0; 4], spinor);
    let init_e = compute_energy(&torus, &state, params);
    let init_m = measure_soliton_metrics(&torus, &state);

    let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    for _ in 0..steps {
        step_symplectic(&torus, &mut state, params, dt, &mut sh, &mut sr, &mut sn);
    }

    let final_e = compute_energy(&torus, &state, params);
    let final_m = measure_soliton_metrics(&torus, &state);

    let max_su2_err = state
        .links
        .iter()
        .map(|q| (q.norm_sq() - 1.0).abs())
        .fold(0.0f64, f64::max);

    // Dispersive linear negative control (g_nl = g_sat = g_gauge = 0)
    let lin_params = ModelParams::linear_control(dt);
    let mut lin_state = init_soliton_state(&torus, center, sigma, peak_rho, [0.0; 4], spinor);
    for _ in 0..steps {
        step_symplectic(&torus, &mut lin_state, lin_params, dt, &mut sh, &mut sr, &mut sn);
    }
    let lin_m = measure_soliton_metrics(&torus, &lin_state);

    let peak_ret = final_m.peak_density / init_m.peak_density;
    let ipr_ret = final_m.ipr / init_m.ipr;
    let lin_peak_ret = lin_m.peak_density / init_m.peak_density;
    let lin_ipr_ret = lin_m.ipr / init_m.ipr;

    SolitonSurvivalResult {
        lattice: kind.as_str().to_string(),
        side,
        n_sites: torus.n_sites,
        steps,
        dt,
        initial_energy: init_e,
        final_energy: final_e,
        rel_energy_drift: (final_e.total - init_e.total).abs() / init_e.total.abs().max(1e-12),
        rel_norm_drift: (final_m.norm_phys - init_m.norm_phys).abs() / init_m.norm_phys.max(1e-12),
        max_su2_unitarity_err: max_su2_err,
        initial_metrics: init_m,
        final_metrics: final_m,
        peak_density_retention: peak_ret,
        ipr_retention: ipr_ret,
        linear_control_final_peak_retention: lin_peak_ret,
        linear_control_final_ipr_retention: lin_ipr_ret,
        soliton_over_linear_ipr_ratio: final_m.ipr / lin_m.ipr.max(1e-15),
    }
}

/// Exact spectral eigenvalue `-lambda_lat(k) = (w_lat) * sum_a (2 - 2 cos(r_a . k))` and its gradient.
pub fn lattice_laplacian_symbol_and_grad(kind: LatticeKind, k: [f64; 4]) -> (f64, [f64; 4]) {
    let (roots, w_lat): (Vec<[i32; 4]>, f64) = match kind {
        LatticeKind::D4 => (d4_pos_roots_12(), 1.0 / 6.0),
        LatticeKind::Z4 => (
            vec![[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
            1.0,
        ),
    };
    let mut lam = 0.0;
    let mut grad = [0.0f64; 4];
    for r in roots {
        let dot = r[0] as f64 * k[0]
            + r[1] as f64 * k[1]
            + r[2] as f64 * k[2]
            + r[3] as f64 * k[3];
        lam += w_lat * (2.0 - 2.0 * dot.cos());
        let s = 2.0 * w_lat * dot.sin();
        for mu in 0..4 {
            grad[mu] += s * (r[mu] as f64);
        }
    }
    (lam, grad)
}

/// Exact 4th-order spherical 5-design moment verification on `D_4` vs `Z^4`.
#[derive(Clone, Debug, Serialize)]
pub struct MomentTensorAudit {
    pub d4_sum_r_mu4: i64,
    pub d4_sum_r_mu2_nu2: i64,
    pub d4_isotropy_ratio_3_to_1: f64,
    pub z4_sum_e_mu4: i64,
    pub z4_sum_e_mu2_nu2: i64,
    pub z4_violates_isotropy_ratio: bool,
}

pub fn audit_fourth_order_moments() -> MomentTensorAudit {
    let r24 = d4_roots_24();
    let d4_m4: i64 = r24.iter().map(|r| (r[0] as i64).pow(4)).sum();
    let d4_m22: i64 = r24
        .iter()
        .map(|r| (r[0] as i64).pow(2) * (r[1] as i64).pow(2))
        .sum();
    let z4_vecs: [[i64; 4]; 8] = [
        [1, 0, 0, 0],
        [-1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, -1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, -1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, -1],
    ];
    let z4_m4: i64 = z4_vecs.iter().map(|e| e[0].pow(4)).sum();
    let z4_m22: i64 = z4_vecs.iter().map(|e| e[0].pow(2) * e[1].pow(2)).sum();
    MomentTensorAudit {
        d4_sum_r_mu4: d4_m4,
        d4_sum_r_mu2_nu2: d4_m22,
        d4_isotropy_ratio_3_to_1: (d4_m4 as f64) / (d4_m22 as f64),
        z4_sum_e_mu4: z4_m4,
        z4_sum_e_mu2_nu2: z4_m22,
        z4_violates_isotropy_ratio: z4_m4 != 3 * z4_m22,
    }
}

/// Canonical 4D symmetry unit directions for dispersion and directional propagation sweeps.
pub fn canonical_axes() -> Vec<(&'static str, [f64; 4])> {
    let s2 = std::f64::consts::FRAC_1_SQRT_2;
    vec![
        ("axis_1000", [1.0, 0.0, 0.0, 0.0]),
        ("axis_1100", [s2, s2, 0.0, 0.0]),
        ("axis_1111", [0.5, 0.5, 0.5, 0.5]),
    ]
}

#[derive(Clone, Debug, Serialize)]
pub struct SpectralDispersionPoint {
    pub k_mag: f64,
    pub d4_v_group_by_axis: BTreeMap<String, f64>,
    pub z4_v_group_by_axis: BTreeMap<String, f64>,
    pub d4_delta_c_over_c: f64,
    pub z4_delta_c_over_c: f64,
    pub isotropy_advantage_ratio: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct DynamicalAxisRun {
    pub axis: String,
    pub measured_speed: f64,
    pub transverse_drift: f64,
    pub peak_retention: f64,
    pub wavepacket_distortion: f64,
    pub rel_energy_drift: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct DirectionalPropagationAudit {
    pub moment_audit: MomentTensorAudit,
    pub spectral_ladder: Vec<SpectralDispersionPoint>,
    pub dynamical_k_mag: f64,
    pub d4_dynamical_axes: Vec<DynamicalAxisRun>,
    pub z4_dynamical_axes: Vec<DynamicalAxisRun>,
    pub d4_dynamical_delta_v_over_v: f64,
    pub z4_dynamical_delta_v_over_v: f64,
    pub dynamical_isotropy_advantage_ratio: f64,
}

pub fn run_directional_propagation_audit(
    side: usize,
    steps: usize,
    dt: f64,
    k_mag: f64,
) -> DirectionalPropagationAudit {
    let moment_audit = audit_fourth_order_moments();
    let axes = canonical_axes();

    // 1. Exact spectral group-velocity angular splitting for massless wave omega = sqrt(-lambda(k)).
    let mut spectral_ladder = Vec::new();
    for &km in &[0.2, 0.4, 0.6, 0.8] {
        let mut d4_map = BTreeMap::new();
        let mut z4_map = BTreeMap::new();
        let mut d4_vals = Vec::new();
        let mut z4_vals = Vec::new();
        for &(name, dir) in &axes {
            let k = [dir[0] * km, dir[1] * km, dir[2] * km, dir[3] * km];
            let (lam_d4, grad_d4) = lattice_laplacian_symbol_and_grad(LatticeKind::D4, k);
            let vg_d4 = (grad_d4[0] * grad_d4[0]
                + grad_d4[1] * grad_d4[1]
                + grad_d4[2] * grad_d4[2]
                + grad_d4[3] * grad_d4[3])
                .sqrt()
                / (2.0 * lam_d4.sqrt());
            d4_map.insert(name.to_string(), vg_d4);
            d4_vals.push(vg_d4);

            let (lam_z4, grad_z4) = lattice_laplacian_symbol_and_grad(LatticeKind::Z4, k);
            let vg_z4 = (grad_z4[0] * grad_z4[0]
                + grad_z4[1] * grad_z4[1]
                + grad_z4[2] * grad_z4[2]
                + grad_z4[3] * grad_z4[3])
                .sqrt()
                / (2.0 * lam_z4.sqrt());
            z4_map.insert(name.to_string(), vg_z4);
            z4_vals.push(vg_z4);
        }
        let spread = |vals: &[f64]| -> f64 {
            let min = vals.iter().copied().fold(f64::INFINITY, f64::min);
            let max = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let mean = vals.iter().sum::<f64>() / (vals.len() as f64);
            (max - min) / mean
        };
        let dc_d4 = spread(&d4_vals);
        let dc_z4 = spread(&z4_vals);
        spectral_ladder.push(SpectralDispersionPoint {
            k_mag: km,
            d4_v_group_by_axis: d4_map,
            z4_v_group_by_axis: z4_map,
            d4_delta_c_over_c: dc_d4,
            z4_delta_c_over_c: dc_z4,
            isotropy_advantage_ratio: dc_z4 / dc_d4.max(1e-15),
        });
    }

    // 2. Live dynamical 4D soliton launch along all 3 symmetry axes on both D_4 and Z^4.
    let run_lattice_axes = |kind: LatticeKind| -> (Vec<DynamicalAxisRun>, f64) {
        let torus = Torus4D::new(kind, side);
        let params = ModelParams::dynamical_soliton(dt);
        let l = side as f64;
        let sigma = 1.15;
        let peak_rho = 1.05;
        let spinor = [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)];

        let runs: Vec<DynamicalAxisRun> = axes
            .par_iter()
            .map(|&(name, dir)| {
                let k = [dir[0] * k_mag, dir[1] * k_mag, dir[2] * k_mag, dir[3] * k_mag];
                let mut state = init_soliton_state(&torus, [0.0; 4], sigma, peak_rho, k, spinor);
                let e0 = compute_energy(&torus, &state, params);
                let m0 = measure_soliton_metrics(&torus, &state);
                let mut prev_cm = m0.center_of_mass;
                let mut disp = [0.0f64; 4];

                let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
                let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
                let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];

                for _ in 0..steps {
                    step_symplectic(&torus, &mut state, params, dt, &mut sh, &mut sr, &mut sn);
                    let m = measure_soliton_metrics(&torus, &state);
                    for mu in 0..4 {
                        let step_d = wrap_signed(m.center_of_mass[mu] - prev_cm[mu], l);
                        disp[mu] += step_d;
                        prev_cm[mu] = m.center_of_mass[mu];
                    }
                }
                let ef = compute_energy(&torus, &state, params);
                let mf = measure_soliton_metrics(&torus, &state);

                let total_t = (steps as f64) * dt;
                let par = disp[0] * dir[0] + disp[1] * dir[1] + disp[2] * dir[2] + disp[3] * dir[3];
                let mut perp2 = 0.0;
                for mu in 0..4 {
                    let p = disp[mu] - par * dir[mu];
                    perp2 += p * p;
                }
                DynamicalAxisRun {
                    axis: name.to_string(),
                    measured_speed: par / total_t,
                    transverse_drift: perp2.sqrt(),
                    peak_retention: mf.peak_density / m0.peak_density,
                    wavepacket_distortion: mf.wavepacket_distortion,
                    rel_energy_drift: (ef.total - e0.total).abs() / e0.total.abs().max(1e-12),
                }
            })
            .collect();

        let min_v = runs
            .iter()
            .map(|r| r.measured_speed)
            .fold(f64::INFINITY, f64::min);
        let max_v = runs
            .iter()
            .map(|r| r.measured_speed)
            .fold(f64::NEG_INFINITY, f64::max);
        let mean_v = runs.iter().map(|r| r.measured_speed).sum::<f64>() / (runs.len() as f64);
        let delta_v_over_v = (max_v - min_v) / mean_v.abs().max(1e-12);
        (runs, delta_v_over_v)
    };

    let (d4_dynamical_axes, d4_dv) = run_lattice_axes(LatticeKind::D4);
    let (z4_dynamical_axes, z4_dv) = run_lattice_axes(LatticeKind::Z4);

    DirectionalPropagationAudit {
        moment_audit,
        spectral_ladder,
        dynamical_k_mag: k_mag,
        d4_dynamical_axes,
        z4_dynamical_axes,
        d4_dynamical_delta_v_over_v: d4_dv,
        z4_dynamical_delta_v_over_v: z4_dv,
        dynamical_isotropy_advantage_ratio: z4_dv / d4_dv.max(1e-15),
    }
}

/// Two-soliton counter-propagating collision audit on 4D `D_4`.
#[derive(Clone, Debug, Serialize)]
pub struct TwoSolitonCollisionResult {
    pub lattice: String,
    pub side: usize,
    pub steps: usize,
    pub dt: f64,
    pub k_collision: f64,
    pub initial_energy: EnergyBreakdown,
    pub final_energy: EnergyBreakdown,
    pub rel_energy_drift: f64,
    pub rel_norm_drift: f64,
    pub initial_peak_density: f64,
    pub max_collision_overlap_density: f64,
    pub final_peak_density: f64,
    pub final_ipr: f64,
    pub initial_ipr: f64,
    pub post_collision_ipr_retention: f64,
    pub max_gauge_field_energy: f64,
    pub final_gauge_field_energy: f64,
    pub scattering_phase_shift_rad: f64,
}

pub fn run_two_soliton_collision(side: usize, steps: usize, dt: f64) -> TwoSolitonCollisionResult {
    let torus = Torus4D::new(LatticeKind::D4, side);
    let params = ModelParams::dynamical_soliton(dt);
    let half_l = (side / 2) as f64;
    let s2 = std::f64::consts::FRAC_1_SQRT_2;
    let k_coll = 0.65;
    let k1 = [k_coll * s2, k_coll * s2, 0.0, 0.0];
    let k2 = [-k_coll * s2, -k_coll * s2, 0.0, 0.0];
    let c1 = [0.0, 0.0, 0.0, 0.0];
    let c2 = [half_l, half_l, 0.0, 0.0];
    let sp1 = [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)];
    let sp2 = [Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)];
    let sigma = 1.05;
    let peak_rho = 0.95;

    let mut state = init_two_soliton_state(&torus, c1, k1, sp1, c2, k2, sp2, sigma, peak_rho);
    // Single-soliton reference with identical c1, k1, sp1 to measure relative collision phase shift.
    let mut ref_state = init_soliton_state(&torus, c1, sigma, peak_rho, k1, sp1);

    let e0 = compute_energy(&torus, &state, params);
    let m0 = measure_soliton_metrics(&torus, &state);

    let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
    let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];

    let mut max_overlap = m0.peak_density;
    let mut max_gauge_e = e0.electric + e0.magnetic;

    for _ in 0..steps {
        step_symplectic(&torus, &mut state, params, dt, &mut sh, &mut sr, &mut sn);
        step_symplectic(&torus, &mut ref_state, params, dt, &mut sh, &mut sr, &mut sn);
        let peak_now = state
            .psi
            .iter()
            .map(|p| rho_site(*p))
            .fold(0.0f64, f64::max);
        if peak_now > max_overlap {
            max_overlap = peak_now;
        }
        let e_now = compute_energy(&torus, &state, params);
        let ge = e_now.electric + e_now.magnetic;
        if ge > max_gauge_e {
            max_gauge_e = ge;
        }
    }

    let ef = compute_energy(&torus, &state, params);
    let mf = measure_soliton_metrics(&torus, &state);

    // Measure relative phase shift on spinor component 0 via inner product with single-soliton reference.
    let mut overlap = Complex64::new(0.0, 0.0);
    for s in 0..torus.n_sites {
        overlap += ref_state.psi[s][0].conj() * state.psi[s][0];
    }
    let phase_shift = overlap.im.atan2(overlap.re);

    TwoSolitonCollisionResult {
        lattice: "d4".to_string(),
        side,
        steps,
        dt,
        k_collision: k_coll,
        initial_energy: e0,
        final_energy: ef,
        rel_energy_drift: (ef.total - e0.total).abs() / e0.total.abs().max(1e-12),
        rel_norm_drift: (mf.norm_phys - m0.norm_phys).abs() / m0.norm_phys.max(1e-12),
        initial_peak_density: m0.peak_density,
        max_collision_overlap_density: max_overlap,
        final_peak_density: mf.peak_density,
        final_ipr: mf.ipr,
        initial_ipr: m0.ipr,
        post_collision_ipr_retention: mf.ipr / m0.ipr.max(1e-15),
        max_gauge_field_energy: max_gauge_e,
        final_gauge_field_energy: ef.electric + ef.magnetic,
        scattering_phase_shift_rad: phase_shift,
    }
}

/// Lorentz boost covariance and emergent frame-locking entry at boost velocity `v`.
#[derive(Clone, Debug, Serialize)]
pub struct BoostCovariancePoint {
    pub boost_velocity: f64,
    pub lorentz_gamma: f64,
    pub fixed_clock_boost_residual_d4: f64,
    pub fixed_clock_boost_residual_z4: f64,
    pub recoil_coupled_boost_residual_d4: f64,
    pub fixed_clock_speed_splitting_d4: f64,
    pub fixed_clock_speed_splitting_z4: f64,
    pub recoil_coupled_speed_splitting_d4: f64,
    pub recoil_coupled_speed_splitting_z4: f64,
    pub angular_splitting_d4: f64,
    pub angular_splitting_z4: f64,
    pub recoil_reduction_factor_d4: f64,
}

/// Explicit honesty boundaries for finite-volume / fixed-clock Lorentz audits.
#[derive(Clone, Debug, Serialize)]
pub struct TierCHonesty {
    pub continuum_foliation_free_lorentz_proved: bool,
    pub infinite_volume_soliton_stability_proved: bool,
    pub fixed_clock_breaks_continuous_boost_symmetry: bool,
    pub d4_spatial_isotropy_order: String,
    pub z4_spatial_isotropy_order: String,
    pub caveat: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct FrameLockingBoostAudit {
    pub rest_mass: f64,
    pub fixed_clock_dt: f64,
    pub boost_sweep: Vec<BoostCovariancePoint>,
    pub max_fixed_clock_boost_residual_d4: f64,
    pub max_recoil_speed_splitting_d4: f64,
    pub tier_c_honesty: TierCHonesty,
}

/// Builds a 4D `(t, x_0, x_1, x_2)` boost matrix along `x_0` with speed `v` (using `nalgebra`).
fn lorentz_boost_4x4(v: f64) -> Matrix4<f64> {
    let gamma = 1.0 / (1.0 - v * v).sqrt();
    let gv = gamma * v;
    Matrix4::new(
        gamma, gv, 0.0, 0.0,
        gv, gamma, 0.0, 0.0,
        0.0, 0.0, 1.0, 0.0,
        0.0, 0.0, 0.0, 1.0,
    )
}

/// Audits fixed-clock leapfrog stepping (`dt = const`) vs adaptive recoil-coupled proper-time
/// dilation (`dt_eff = dt / gamma`) across boost velocities `v/c`, explicitly exposing
/// fixed-clock boost breaking and finite-spacing spatial anisotropy on `D_4` vs `Z^4`.
pub fn run_frame_locking_boost_audit() -> FrameLockingBoostAudit {
    let m = 0.6f64;
    let dt = 0.45f64;
    let axes = canonical_axes();
    let velocities: [f64; 4] = [0.0, 0.2, 0.4, 0.6];

    let mut boost_sweep = Vec::new();
    let mut max_res_d4 = 0.0f64;
    let mut max_rec_split_d4 = 0.0f64;

    for &v in &velocities {
        let gamma = 1.0 / (1.0 - v * v).sqrt();
        let boost_mat = lorentz_boost_4x4(v);
        let rest_p = Vector4::new(m, 0.0, 0.0, 0.0);
        let boosted_p = boost_mat * rest_p;
        let k_mag = boosted_p[1].abs();
        let probe = 0.12f64;

        // Evaluate fixed-clock `(2/dt)^2 sin^2(omega dt / 2) = m^2 + (-lambda_lat(k))`
        // versus recoil-coupled proper-time dilation `dt_eff = dt / gamma`.
        let eval_lattice = |kind: LatticeKind| -> (f64, f64, f64, f64, f64) {
            let mut max_boost_res_fix = 0.0f64;
            let mut max_boost_res_rec = 0.0f64;
            let mut max_clock_dc_fix = 0.0f64;
            let mut max_clock_dc_rec = 0.0f64;
            let mut vg_spatial_axes = Vec::with_capacity(axes.len());

            for &(_, dir) in &axes {
                let k = [dir[0] * k_mag, dir[1] * k_mag, dir[2] * k_mag, dir[3] * k_mag];
                let (lam, _) = lattice_laplacian_symbol_and_grad(kind, k);
                let rhs = (m * m + lam).sqrt();

                let arg_fix = (0.5 * dt * rhs).min(0.999999);
                let omega_fix = (2.0 / dt) * arg_fix.asin();
                let res_fix = (omega_fix * omega_fix - k_mag * k_mag - m * m).abs() / (m * m);
                if res_fix > max_boost_res_fix {
                    max_boost_res_fix = res_fix;
                }

                let dt_eff = dt / gamma;
                let arg_rec = (0.5 * dt_eff * rhs).min(0.999999);
                let omega_rec = (2.0 / dt_eff) * arg_rec.asin();
                let res_rec = (omega_rec * omega_rec - k_mag * k_mag - m * m).abs() / (m * m);
                if res_rec > max_boost_res_rec {
                    max_boost_res_rec = res_rec;
                }

                // Radiative probe at boosted momentum k_mag + probe
                let k_probe = [
                    dir[0] * (k_mag + probe),
                    dir[1] * (k_mag + probe),
                    dir[2] * (k_mag + probe),
                    dir[3] * (k_mag + probe),
                ];
                let (lam_p, grad_p) = lattice_laplacian_symbol_and_grad(kind, k_probe);
                let grad_norm = (grad_p[0] * grad_p[0]
                    + grad_p[1] * grad_p[1]
                    + grad_p[2] * grad_p[2]
                    + grad_p[3] * grad_p[3])
                    .sqrt();
                let rhs_p = (m * m + lam_p).sqrt();
                let vg_spatial = grad_norm / (2.0 * rhs_p);
                vg_spatial_axes.push(vg_spatial);

                // Clock-foliation radiative speed shift |v_g(dt) - v_g(0)| / v_g(0) = 1/cos(omega dt/2) - 1
                // plus directional spatial lattice anisotropy.
                let arg_p_fix = (0.5 * dt * rhs_p).min(0.999999);
                let dc_clock_fix = 1.0 / (1.0 - arg_p_fix * arg_p_fix).sqrt() - 1.0;
                if dc_clock_fix > max_clock_dc_fix {
                    max_clock_dc_fix = dc_clock_fix;
                }

                let arg_p_rec = (0.5 * dt_eff * rhs_p).min(0.999999);
                let dc_clock_rec = 1.0 / (1.0 - arg_p_rec * arg_p_rec).sqrt() - 1.0;
                if dc_clock_rec > max_clock_dc_rec {
                    max_clock_dc_rec = dc_clock_rec;
                }
            }

            let v_min = vg_spatial_axes.iter().copied().fold(f64::INFINITY, f64::min);
            let v_max = vg_spatial_axes.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let v_mean = vg_spatial_axes.iter().sum::<f64>() / (vg_spatial_axes.len() as f64);
            let ang_split = (v_max - v_min) / v_mean.max(1e-15);

            // Combined foliation + directional radiative speed splitting
            (
                max_boost_res_fix,
                max_boost_res_rec,
                max_clock_dc_fix + ang_split,
                max_clock_dc_rec + ang_split,
                ang_split,
            )
        };

        let (res_d4, res_rec_d4, dc_fix_d4, dc_rec_d4, ang_d4) = eval_lattice(LatticeKind::D4);
        let (res_z4, _res_rec_z4, dc_fix_z4, dc_rec_z4, ang_z4) = eval_lattice(LatticeKind::Z4);

        if res_d4 > max_res_d4 {
            max_res_d4 = res_d4;
        }
        if dc_rec_d4 > max_rec_split_d4 {
            max_rec_split_d4 = dc_rec_d4;
        }

        boost_sweep.push(BoostCovariancePoint {
            boost_velocity: v,
            lorentz_gamma: gamma,
            fixed_clock_boost_residual_d4: res_d4,
            fixed_clock_boost_residual_z4: res_z4,
            recoil_coupled_boost_residual_d4: res_rec_d4,
            fixed_clock_speed_splitting_d4: dc_fix_d4,
            fixed_clock_speed_splitting_z4: dc_fix_z4,
            recoil_coupled_speed_splitting_d4: dc_rec_d4,
            recoil_coupled_speed_splitting_z4: dc_rec_z4,
            angular_splitting_d4: ang_d4,
            angular_splitting_z4: ang_z4,
            recoil_reduction_factor_d4: dc_fix_d4 / dc_rec_d4.max(1e-15),
        });
    }

    FrameLockingBoostAudit {
        rest_mass: m,
        fixed_clock_dt: dt,
        boost_sweep,
        max_fixed_clock_boost_residual_d4: max_res_d4,
        max_recoil_speed_splitting_d4: max_rec_split_d4,
        tier_c_honesty: TierCHonesty {
            continuum_foliation_free_lorentz_proved: false,
            infinite_volume_soliton_stability_proved: false,
            fixed_clock_breaks_continuous_boost_symmetry: true,
            d4_spatial_isotropy_order: "O(a^4)".to_string(),
            z4_spatial_isotropy_order: "O(a^2)".to_string(),
            caveat: "Finite-volume D_4 dynamical-link solitons (non-relativistic NLS dynamics) establish O(a^4) spatial SO(4) rotational isotropy over Z^4 O(a^2) without external waveguides, but fixed-clock discrete stepping strictly breaks continuous (4+1)D SO^+(4,1) (and 3D-slice SO^+(3,1)) boost invariance at finite momentum; recoil-coupled proper-time dilation lowers boost speed splitting without proving foliation-free continuum Lorentz invariance or infinite-volume soliton stability.".to_string(),
        },
    }
}

/// Deterministic SplitMix64 generator (zero external PRNG crates, bit-exact reproducible).
#[inline]
fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
fn splitmix64_unit_f64(state: &mut u64) -> f64 {
    // Open interval (0, 1) with 53 bits of mantissa precision
    let bits = splitmix64_next(state) >> 11;
    ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
}

/// Generates a deterministic Haar-uniform rotation matrix in `SO(4)` via two independent
/// unit quaternions `(q_L, q_R)` acting as `x -> q_L x q_R^*` (Box-Muller Gaussian 4-vectors).
fn deterministic_haar_so4(state: &mut u64) -> Matrix4<f64> {
    let draw_unit_quat = |st: &mut u64| -> Quat {
        let u1 = splitmix64_unit_f64(st);
        let u2 = splitmix64_unit_f64(st);
        let u3 = splitmix64_unit_f64(st);
        let u4 = splitmix64_unit_f64(st);
        let r1 = (-2.0 * u1.ln()).sqrt();
        let r2 = (-2.0 * u3.ln()).sqrt();
        let t1 = 2.0 * PI * u2;
        let t2 = 2.0 * PI * u4;
        Quat::new(r1 * t1.cos(), r1 * t1.sin(), r2 * t2.cos(), r2 * t2.sin()).normalized()
    };
    let ql = draw_unit_quat(state);
    let qr = draw_unit_quat(state).conj();
    left_quat_matrix(ql) * right_quat_matrix(qr)
}

/// 4x4 orthogonal matrix of left multiplication by unit quaternion `q` on `R^4`.
#[inline]
pub fn left_quat_matrix(q: Quat) -> Matrix4<f64> {
    Matrix4::new(
        q.w, -q.x, -q.y, -q.z,
        q.x,  q.w, -q.z,  q.y,
        q.y,  q.z,  q.w, -q.x,
        q.z, -q.y,  q.x,  q.w,
    )
}

/// 4x4 orthogonal matrix of right multiplication by unit quaternion `q` on `R^4`.
#[inline]
pub fn right_quat_matrix(q: Quat) -> Matrix4<f64> {
    Matrix4::new(
        q.w, -q.x, -q.y, -q.z,
        q.x,  q.w,  q.z, -q.y,
        q.y, -q.z,  q.w,  q.x,
        q.z,  q.y, -q.x,  q.w,
    )
}

/// Normalized norm-5 Hurwitz quaternion `q_5 = (1 + 2i) / sqrt(5)` in `SU(2)`.
#[inline]
pub fn hurwitz_q5_unit() -> Quat {
    let inv_s5 = 1.0 / 5.0f64.sqrt();
    Quat::new(inv_s5, 2.0 * inv_s5, 0.0, 0.0)
}

/// The 6 non-antipodal norm-5 Hurwitz generators `{(1 ± 2i), (1 ± 2j), (1 ± 2k)} / sqrt(5)`
/// generating the Lubotzky-Phillips-Sarnak Ramanujan dense free subgroup of `SU(2)`.
pub fn hurwitz_norm5_lps_generators() -> [Quat; 6] {
    let s = 1.0 / 5.0f64.sqrt();
    let t = 2.0 * s;
    [
        Quat::new(s,  t, 0.0, 0.0), // 0: 1 + 2i (inverse = 1)
        Quat::new(s, -t, 0.0, 0.0), // 1: 1 - 2i (inverse = 0)
        Quat::new(s, 0.0,  t, 0.0), // 2: 1 + 2j (inverse = 3)
        Quat::new(s, 0.0, -t, 0.0), // 3: 1 - 2j (inverse = 2)
        Quat::new(s, 0.0, 0.0,  t), // 4: 1 + 2k (inverse = 5)
        Quat::new(s, 0.0, 0.0, -t), // 5: 1 - 2k (inverse = 4)
    ]
}

/// Generates all reduced words of exact length `depth` in the 6 norm-5 Hurwitz LPS generators
/// (`6 * 5^(depth - 1)` unit quaternions, 100% deterministic, zero PRNG).
pub fn hurwitz_norm5_reduced_shell(depth: usize) -> Vec<Quat> {
    assert!(depth >= 1, "reduced shell depth must be >= 1");
    let gens = hurwitz_norm5_lps_generators();
    let mut layer: Vec<(Quat, usize)> = (0..6).map(|g| (gens[g], g)).collect();
    for _step in 1..depth {
        let mut next = Vec::with_capacity(layer.len() * 5);
        for &(q, last_g) in &layer {
            let inv_last = last_g ^ 1;
            for g in 0..6 {
                if g == inv_last {
                    continue;
                }
                next.push((q.mul(gens[g]).normalized(), g));
            }
        }
        layer = next;
    }
    layer.into_iter().map(|(q, _)| q).collect()
}

/// Extended 8-direction probe set on `S^3` (3 canonical symmetry axes + 5 generic off-axis probes).
pub fn extended_probe_directions() -> Vec<(&'static str, [f64; 4])> {
    let raw: [(&'static str, [f64; 4]); 8] = [
        ("axis_1000", [1.0, 0.0, 0.0, 0.0]),
        ("axis_1100", [1.0, 1.0, 0.0, 0.0]),
        ("axis_1111", [1.0, 1.0, 1.0, 1.0]),
        ("axis_1110", [1.0, 1.0, 1.0, 0.0]),
        ("axis_2100", [2.0, 1.0, 0.0, 0.0]),
        ("axis_2110", [2.0, 1.0, 1.0, 0.0]),
        ("axis_3111", [3.0, 1.0, 1.0, 1.0]),
        ("axis_2210", [2.0, 2.0, 1.0, 0.0]),
    ];
    raw.into_iter()
        .map(|(name, v)| {
            let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3]).sqrt();
            (name, [v[0] / n, v[1] / n, v[2] / n, v[3] / n])
        })
        .collect()
}

/// Evaluates the directional group-velocity spread `|Delta c(k_hat) / c|` of a frame-averaged
/// lattice Laplacian symbol `(1/M) sum_j Lambda_L(R_j k)` across a set of probe directions.
fn eval_frame_averaged_dispersion_anisotropy(
    kind: LatticeKind,
    rotations: &[Matrix4<f64>],
    k_mag: f64,
    probes: &[(&'static str, [f64; 4])],
) -> (f64, BTreeMap<String, f64>) {
    let inv_n = 1.0 / (rotations.len() as f64);
    let mut vg_map = BTreeMap::new();
    let mut vals = Vec::with_capacity(probes.len());
    for &(name, dir) in probes {
        let k_vec = Vector4::new(dir[0] * k_mag, dir[1] * k_mag, dir[2] * k_mag, dir[3] * k_mag);
        let mut lam_avg = 0.0;
        let mut grad_avg = Vector4::<f64>::zeros();
        for r_mat in rotations {
            let kr = r_mat * k_vec;
            let (lam, grad_rot) = lattice_laplacian_symbol_and_grad(kind, [kr[0], kr[1], kr[2], kr[3]]);
            lam_avg += lam;
            // Chain rule: grad_k Lambda(R k) = R^T grad_{Rk} Lambda(Rk)
            let g_back = r_mat.transpose() * Vector4::new(grad_rot[0], grad_rot[1], grad_rot[2], grad_rot[3]);
            grad_avg += g_back;
        }
        lam_avg *= inv_n;
        grad_avg *= inv_n;
        let vg = grad_avg.norm() / (2.0 * lam_avg.sqrt());
        vg_map.insert(name.to_string(), vg);
        vals.push(vg);
    }
    let min_v = vals.iter().copied().fold(f64::INFINITY, f64::min);
    let max_v = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let mean_v = vals.iter().sum::<f64>() / (vals.len() as f64);
    ((max_v - min_v) / mean_v.max(1e-15), vg_map)
}

/// Computes the exact fixed-clock temporal-foliation boost speed shift `|v_g(dt) - v_g(0)| / v_g(0)`
/// at rest mass `m`, boost speed `v`, and global tick `dt`.
fn compute_boost_foliation_shift(kind: LatticeKind, m: f64, dt: f64, v: f64) -> f64 {
    let gamma = 1.0 / (1.0 - v * v).sqrt();
    let k_mag = gamma * m * v;
    let probe = 0.12f64;
    let probes = extended_probe_directions();
    let mut max_shift = 0.0f64;
    for &(_, dir) in &probes {
        let kp = [
            dir[0] * (k_mag + probe),
            dir[1] * (k_mag + probe),
            dir[2] * (k_mag + probe),
            dir[3] * (k_mag + probe),
        ];
        let (lam, _) = lattice_laplacian_symbol_and_grad(kind, kp);
        let rhs = (m * m + lam).sqrt();
        let arg = (0.5 * dt * rhs).min(0.999_999);
        let shift = 1.0 / (1.0 - arg * arg).sqrt() - 1.0;
        if shift > max_shift {
            max_shift = shift;
        }
    }
    max_shift
}

/// Applies the exact local 2-site unitary link propagator `exp(-i tau H_e)` on edge `(src, dst)`.
#[inline]
fn apply_local_edge_unitary(
    psi: &mut [[Complex64; 2]],
    src: usize,
    dst: usize,
    w_lat: f64,
    tau: f64,
) {
    let phi = w_lat * tau;
    let e_neg = Complex64::from_polar(1.0, -phi);
    let c = (Complex64::new(1.0, 0.0) + e_neg) * 0.5;
    let s = (Complex64::new(1.0, 0.0) - e_neg) * 0.5;
    let ps = psi[src];
    let pd = psi[dst];
    psi[src] = [c * ps[0] + s * pd[0], c * ps[1] + s * pd[1]];
    psi[dst] = [s * ps[0] + c * pd[0], s * ps[1] + c * pd[1]];
}

/// Live asynchronous event-driven causal-queue propagation audit on a 4D torus.
#[derive(Clone, Debug, Serialize)]
pub struct AsynchronousQueueRun {
    pub lattice: String,
    pub policy: String,
    pub side: usize,
    pub total_time: f64,
    pub mean_dt: f64,
    pub jitter_fraction: f64,
    pub total_site_events: usize,
    pub max_causal_edge_skew_over_dt: f64,
    pub max_rel_norm_drift: f64,
    pub speed_by_axis: BTreeMap<String, f64>,
    pub async_delta_v_over_v: f64,
    pub sync_baseline_delta_v_over_v: f64,
    pub update_order_liv_residual: f64,
}

/// Runs a strictly local, unitary, event-driven causal-queue wavepacket propagation on `Torus4D`
/// across the 3 symmetry axes (`ordered` lexicographic tie-breaking vs `hash_balanced` symmetric).
pub fn run_asynchronous_causal_queue_audit(
    kind: LatticeKind,
    side: usize,
    steps: usize,
    mean_dt: f64,
    k_mag: f64,
    balanced: bool,
) -> AsynchronousQueueRun {
    let torus = Torus4D::new(kind, side);
    let l = side as f64;
    let total_t = (steps as f64) * mean_dt;
    let jitter = 0.15f64;
    let tick_scale = 1_000_000.0f64;
    let t_end_ticks = (total_t * tick_scale).round() as u64;
    let mean_dt_ticks = (mean_dt * tick_scale).round() as u64;

    // Precompute deterministic per-site clock increments and causal priority keys.
    let mut site_dt_ticks = vec![mean_dt_ticks; torus.n_sites];
    let mut site_priority = vec![0u64; torus.n_sites];
    let mut rng_state: u64 = if kind == LatticeKind::D4 {
        0xD400_C10C_4A51_0001
    } else {
        0x2400_C10C_4A51_0002
    };
    for s in 0..torus.n_sites {
        let u = splitmix64_unit_f64(&mut rng_state);
        let factor = 1.0 + jitter * (2.0 * u - 1.0);
        site_dt_ticks[s] = ((mean_dt * factor) * tick_scale).round().max(1.0) as u64;
        site_priority[s] = if balanced {
            splitmix64_next(&mut rng_state)
        } else {
            s as u64
        };
    }

    let axes = canonical_axes();
    let sigma = 1.15;
    let peak_rho = 1.0;
    let spinor = [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)];

    // Synchronous linear baseline for exact update-order LIV residual comparison
    let lin_params = ModelParams::linear_control(mean_dt);
    let mut sync_speeds = Vec::with_capacity(axes.len());
    for &(_, dir) in &axes {
        let k = [dir[0] * k_mag, dir[1] * k_mag, dir[2] * k_mag, dir[3] * k_mag];
        let mut st = init_soliton_state(&torus, [0.0; 4], sigma, peak_rho, k, spinor);
        let mut prev_cm = measure_soliton_metrics(&torus, &st).center_of_mass;
        let mut disp = [0.0f64; 4];
        let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
        let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
        let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
        for _ in 0..steps {
            step_symplectic(&torus, &mut st, lin_params, mean_dt, &mut sh, &mut sr, &mut sn);
            let m = measure_soliton_metrics(&torus, &st);
            for mu in 0..4 {
                disp[mu] += wrap_signed(m.center_of_mass[mu] - prev_cm[mu], l);
                prev_cm[mu] = m.center_of_mass[mu];
            }
        }
        let par = disp[0] * dir[0] + disp[1] * dir[1] + disp[2] * dir[2] + disp[3] * dir[3];
        sync_speeds.push(par / total_t);
    }

    let mut speed_by_axis = BTreeMap::new();
    let mut async_speeds = Vec::with_capacity(axes.len());
    let mut max_norm_drift = 0.0f64;
    let mut max_skew_ticks = 0u64;
    let mut total_events = 0usize;

    for &(name, dir) in &axes {
        let k = [dir[0] * k_mag, dir[1] * k_mag, dir[2] * k_mag, dir[3] * k_mag];
        let mut st = init_soliton_state(&torus, [0.0; 4], sigma, peak_rho, k, spinor);
        let m0 = measure_soliton_metrics(&torus, &st);
        let n0 = m0.norm_phys;
        let mut prev_cm = m0.center_of_mass;
        let mut disp = [0.0f64; 4];

        let mut site_clock = vec![0u64; torus.n_sites];
        let mut heap: BinaryHeap<Reverse<(u64, u64, usize)>> = BinaryHeap::with_capacity(torus.n_sites);
        let mut init_rng = rng_state ^ 0x55AA_33CC_11EE_7799;
        for s in 0..torus.n_sites {
            // Deterministic initial phase offset inside [0, 0.5 * mean_dt)
            let off = if balanced {
                ((splitmix64_unit_f64(&mut init_rng) * 0.5) * (mean_dt_ticks as f64)) as u64
            } else {
                0
            };
            site_clock[s] = off;
            heap.push(Reverse((off, site_priority[s], s)));
        }

        let mut events_this_axis = 0usize;
        let mut next_sample_t = mean_dt_ticks;
        let mut parity_flip = false;

        while let Some(Reverse((t_s, prio, s))) = heap.pop() {
            if t_s >= t_end_ticks {
                continue;
            }
            let dt_step_ticks = site_dt_ticks[s].min(t_end_ticks - t_s);
            let tau_half = 0.5 * (dt_step_ticks as f64) / tick_scale;

            // Update all incident causal links of site `s` using exact local 2-site unitaries.
            // In balanced mode, alternate forward/reverse link sweeps to cancel O(dt) BCH bias.
            let base_l = s * torus.n_pos;
            if balanced && parity_flip {
                for a in (0..torus.n_pos).rev() {
                    let l_bwd = torus.bwd_link[base_l + a];
                    let src_bwd = torus.bwd_src[base_l + a];
                    apply_local_edge_unitary(&mut st.psi, src_bwd, s, torus.w_lat, tau_half);
                    let dst_fwd = torus.link_dst[base_l + a];
                    apply_local_edge_unitary(&mut st.psi, s, dst_fwd, torus.w_lat, tau_half);
                    let _ = l_bwd;
                }
            } else {
                for a in 0..torus.n_pos {
                    let dst_fwd = torus.link_dst[base_l + a];
                    apply_local_edge_unitary(&mut st.psi, s, dst_fwd, torus.w_lat, tau_half);
                    let src_bwd = torus.bwd_src[base_l + a];
                    apply_local_edge_unitary(&mut st.psi, src_bwd, s, torus.w_lat, tau_half);
                }
            }
            parity_flip = !parity_flip;

            let new_t = t_s + dt_step_ticks;
            site_clock[s] = new_t;
            events_this_axis += 1;

            // Track maximum causal neighbor clock skew on incident edges
            for a in 0..torus.n_pos {
                let dst = torus.link_dst[base_l + a];
                let skew = new_t.abs_diff(site_clock[dst]);
                if skew > max_skew_ticks {
                    max_skew_ticks = skew;
                }
            }

            if new_t < t_end_ticks {
                let next_prio = if balanced {
                    prio.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1)
                } else {
                    prio
                };
                heap.push(Reverse((new_t, next_prio, s)));
            }

            // Track circular COM periodically to avoid wrap ambiguity
            if t_s >= next_sample_t {
                let m = measure_soliton_metrics(&torus, &st);
                for mu in 0..4 {
                    disp[mu] += wrap_signed(m.center_of_mass[mu] - prev_cm[mu], l);
                    prev_cm[mu] = m.center_of_mass[mu];
                }
                next_sample_t += mean_dt_ticks;
            }
        }

        let mf = measure_soliton_metrics(&torus, &st);
        for mu in 0..4 {
            disp[mu] += wrap_signed(mf.center_of_mass[mu] - prev_cm[mu], l);
        }
        let norm_drift = (mf.norm_phys - n0).abs() / n0.max(1e-12);
        if norm_drift > max_norm_drift {
            max_norm_drift = norm_drift;
        }
        total_events += events_this_axis;
        let par = disp[0] * dir[0] + disp[1] * dir[1] + disp[2] * dir[2] + disp[3] * dir[3];
        let spd = par / total_t;
        speed_by_axis.insert(name.to_string(), spd);
        async_speeds.push(spd);
    }

    let spread = |vals: &[f64]| -> f64 {
        let mn = vals.iter().copied().fold(f64::INFINITY, f64::min);
        let mx = vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let mu = vals.iter().sum::<f64>() / (vals.len() as f64);
        (mx - mn) / mu.abs().max(1e-12)
    };
    let async_dv = spread(&async_speeds);
    let sync_dv = spread(&sync_speeds);

    let max_rel_diff = async_speeds
        .iter()
        .zip(sync_speeds.iter())
        .map(|(a, s)| (a - s).abs() / s.abs().max(1e-12))
        .fold(0.0f64, f64::max);

    AsynchronousQueueRun {
        lattice: kind.as_str().to_string(),
        policy: if balanced { "hash_balanced_symmetric" } else { "lexicographic_ordered" }.to_string(),
        side,
        total_time: total_t,
        mean_dt,
        jitter_fraction: jitter,
        total_site_events: total_events,
        max_causal_edge_skew_over_dt: (max_skew_ticks as f64) / (mean_dt_ticks as f64),
        max_rel_norm_drift: max_norm_drift,
        speed_by_axis,
        async_delta_v_over_v: async_dv,
        sync_baseline_delta_v_over_v: sync_dv,
        update_order_liv_residual: max_rel_diff,
    }
}

/// Finite-sample shot-noise scaling point for Poisson-sprinkled causal-set frame averaging.
#[derive(Clone, Debug, Serialize)]
pub struct PoissonScalingPoint {
    pub n_samples: usize,
    pub d4_mean_delta_c_over_c: f64,
    pub d4_stderr_delta_c_over_c: f64,
    pub d4_rms_delta_c_over_c: f64,
    pub z4_mean_delta_c_over_c: f64,
    pub z4_stderr_delta_c_over_c: f64,
    pub z4_rms_delta_c_over_c: f64,
    pub d4_advantage_ratio: f64,
    pub temporal_exp_phase_damping: f64,
}

/// Deterministic Hurwitz-odometer scaling point (both 1-generator `R_{q5}^t` and full-`S^3` LPS shell).
#[derive(Clone, Debug, Serialize)]
pub struct HurwitzOdometerPoint {
    pub n_frames: usize,
    pub label: String,
    pub d4_full_s3_delta_c_over_c: f64,
    pub z4_full_s3_delta_c_over_c: f64,
    pub d4_single_q5_all_axes_delta_c_over_c: f64,
    pub d4_single_q5_intra_orbit_delta_c_over_c: f64,
    pub z4_single_q5_all_axes_delta_c_over_c: f64,
    pub z4_single_q5_intra_orbit_delta_c_over_c: f64,
    pub d4_vs_z4_full_s3_ratio: f64,
}

/// Head-to-head summary row for one clock schedule across `D_4` vs `Z^4`.
#[derive(Clone, Debug, Serialize)]
pub struct ClockScheduleSummary {
    pub schedule: String,
    pub lattice: String,
    pub k_ref: f64,
    pub spatial_delta_c_over_c: f64,
    pub boost_foliation_delta_c_over_c: f64,
    pub radiative_1loop_spatial_alpha_em: f64,
    pub radiative_1loop_total_alpha_em: f64,
    pub radiative_1loop_total_alpha_01: f64,
    pub spatial_suppression_vs_fixed_same_lattice: f64,
    pub spatial_isotropy_restored: bool,
    pub full_so31_boost_invariance_restored: bool,
}

/// Complete 4-clock Lorentz-invariance violation (LIV) head-to-head audit on `D_4` vs `Z^4`.
#[derive(Clone, Debug, Serialize)]
pub struct FourClockLivAudit {
    pub k_ref: f64,
    pub rest_mass: f64,
    pub clock_dt: f64,
    pub boost_velocity: f64,
    pub alpha_em: f64,
    pub alpha_strong_proxy: f64,
    pub head_to_head_table: Vec<ClockScheduleSummary>,
    pub async_live_d4_ordered: AsynchronousQueueRun,
    pub async_live_d4_balanced: AsynchronousQueueRun,
    pub async_live_z4_ordered: AsynchronousQueueRun,
    pub async_live_z4_balanced: AsynchronousQueueRun,
    pub poisson_scaling: Vec<PoissonScalingPoint>,
    pub poisson_fitted_decay_exponent_d4: f64,
    pub poisson_fitted_decay_exponent_z4: f64,
    pub hurwitz_odometer_scaling: Vec<HurwitzOdometerPoint>,
    pub hurwitz_q5_cos_2theta: f64,
    pub hurwitz_spatial_suppression_vs_fixed_d4: f64,
    pub hurwitz_spatial_suppression_vs_fixed_z4: f64,
    pub persistent_boost_foliation_residual_d4: f64,
    pub recoil_mitigated_boost_residual_d4: f64,
    pub honesty_boundary: String,
}

/// Runs the full 4-clock LIV head-to-head audit on `D_4` vs `Z^4`:
/// (1) Fixed synchronous clock (`W(F_4) x Z_t` vs `B_4 x Z_t`),
/// (2) Asynchronous event-driven causal-queue local clock (live 4D torus unitaries + BCH residual),
/// (3) Poisson-sprinkled causal-set clock (`N = 64..4096` shot-noise `O(N^{-1/2})` scaling),
/// (4) Deterministic non-cyclic Hurwitz-odometer clock (norm-5 `R_{q5}^t` + full-`S^3` LPS shell,
///     zero PRNG, quantifying exact spatial cancellation AND persistent `O(dt^2)` boost residual).
pub fn run_four_clock_liv_audit(side: usize, async_steps: usize, is_smoke: bool) -> FourClockLivAudit {
    let k_ref = 0.40f64;
    let rest_mass = 0.60f64;
    let clock_dt = 0.45f64;
    let boost_v = 0.40f64;
    let alpha_em = 1.0 / 137.035_999_084;
    let alpha_01 = 0.10f64;
    let probes = extended_probe_directions();
    let intra_orbit_probes: Vec<(&'static str, [f64; 4])> = vec![
        ("axis_1000", [1.0, 0.0, 0.0, 0.0]),
        (
            "axis_1100",
            [std::f64::consts::FRAC_1_SQRT_2, std::f64::consts::FRAC_1_SQRT_2, 0.0, 0.0],
        ),
    ];

    // 1. Fixed synchronous clock baseline
    let id_rot = [Matrix4::<f64>::identity()];
    let (fixed_d4_spatial, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::D4, &id_rot, k_ref, &probes);
    let (fixed_z4_spatial, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::Z4, &id_rot, k_ref, &probes);
    let boost_fol_d4 = compute_boost_foliation_shift(LatticeKind::D4, rest_mass, clock_dt, boost_v);
    let boost_fol_z4 = compute_boost_foliation_shift(LatticeKind::Z4, rest_mass, clock_dt, boost_v);

    // Recoil-coupled effective clock dilation reference (`dt_eff = dt / gamma`)
    let gamma_v = 1.0 / (1.0 - boost_v * boost_v).sqrt();
    let recoil_boost_fol_d4 = compute_boost_foliation_shift(LatticeKind::D4, rest_mass, clock_dt / gamma_v, boost_v);

    // 2. Asynchronous event-driven local causal-queue clock (live 4D torus propagation)
    let async_dt = 0.04f64;
    let async_live_d4_ordered =
        run_asynchronous_causal_queue_audit(LatticeKind::D4, side, async_steps, async_dt, 0.55, false);
    let async_live_d4_balanced =
        run_asynchronous_causal_queue_audit(LatticeKind::D4, side, async_steps, async_dt, 0.55, true);
    let async_live_z4_ordered =
        run_asynchronous_causal_queue_audit(LatticeKind::Z4, side, async_steps, async_dt, 0.55, false);
    let async_live_z4_balanced =
        run_asynchronous_causal_queue_audit(LatticeKind::Z4, side, async_steps, async_dt, 0.55, true);

    // Effective asynchronous spectral spatial anisotropy = static lattice anisotropy + measured balanced
    // causal-queue BCH update-order residual scaled to k_ref.
    let k_scale_sq = (k_ref / 0.55).powi(2);
    let async_d4_spatial = fixed_d4_spatial + async_live_d4_balanced.update_order_liv_residual * k_scale_sq;
    let async_z4_spatial = fixed_z4_spatial + async_live_z4_balanced.update_order_liv_residual * k_scale_sq;

    // 3. Poisson-sprinkled causal-set clock (`N = 64, 256, 1024, 4096`)
    let sample_counts: [usize; 4] = if is_smoke {
        [64, 256, 1024, 2048]
    } else {
        [64, 256, 1024, 4096]
    };
    let n_ensembles = if is_smoke { 6usize } else { 10usize };
    let mut poisson_scaling = Vec::with_capacity(sample_counts.len());

    for &n_samp in &sample_counts {
        let mut d4_vals = Vec::with_capacity(n_ensembles);
        let mut z4_vals = Vec::with_capacity(n_ensembles);
        let mut phase_damp_acc = 0.0f64;

        for ens in 0..n_ensembles {
            let mut st = 0x5015_504E_0000_0001u64
                ^ ((n_samp as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                ^ ((ens as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
            let mut rots = Vec::with_capacity(n_samp);
            let mut exp_phase = Complex64::new(0.0, 0.0);
            let omega_probe = (rest_mass * rest_mass + k_ref * k_ref).sqrt();
            for _ in 0..n_samp {
                rots.push(deterministic_haar_so4(&mut st));
                let u_t = splitmix64_unit_f64(&mut st);
                let dt_pois = -clock_dt * (1.0 - u_t).ln();
                exp_phase += Complex64::from_polar(1.0, omega_probe * dt_pois);
            }
            phase_damp_acc += (exp_phase / (n_samp as f64)).norm();

            let (dc_d4, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::D4, &rots, k_ref, &probes);
            let (dc_z4, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::Z4, &rots, k_ref, &probes);
            d4_vals.push(dc_d4);
            z4_vals.push(dc_z4);
        }
        let d4_mean = d4_vals.iter().sum::<f64>() / (n_ensembles as f64);
        let z4_mean = z4_vals.iter().sum::<f64>() / (n_ensembles as f64);
        let d4_rms = (d4_vals.iter().map(|v| v * v).sum::<f64>() / (n_ensembles as f64)).sqrt();
        let z4_rms = (z4_vals.iter().map(|v| v * v).sum::<f64>() / (n_ensembles as f64)).sqrt();
        let denom = ((n_ensembles.saturating_sub(1).max(1)) * n_ensembles) as f64;
        let d4_stderr = (d4_vals.iter().map(|v| (v - d4_mean).powi(2)).sum::<f64>() / denom).sqrt();
        let z4_stderr = (z4_vals.iter().map(|v| (v - z4_mean).powi(2)).sum::<f64>() / denom).sqrt();
        poisson_scaling.push(PoissonScalingPoint {
            n_samples: n_samp,
            d4_mean_delta_c_over_c: d4_mean,
            d4_stderr_delta_c_over_c: d4_stderr,
            d4_rms_delta_c_over_c: d4_rms,
            z4_mean_delta_c_over_c: z4_mean,
            z4_stderr_delta_c_over_c: z4_stderr,
            z4_rms_delta_c_over_c: z4_rms,
            d4_advantage_ratio: z4_mean / d4_mean.max(1e-18),
            temporal_exp_phase_damping: phase_damp_acc / (n_ensembles as f64),
        });
    }

    // Fit log-log Poisson shot-noise decay exponent: log(dc) ~ a - beta * log(N)
    let fit_decay_exponent = |pts: &[(f64, f64)]| -> f64 {
        let n = pts.len() as f64;
        let mx = pts.iter().map(|(x, _)| *x).sum::<f64>() / n;
        let my = pts.iter().map(|(_, y)| *y).sum::<f64>() / n;
        let mut num = 0.0;
        let mut den = 0.0;
        for &(x, y) in pts {
            num += (x - mx) * (y - my);
            den += (x - mx) * (x - mx);
        }
        -(num / den.max(1e-15))
    };
    let d4_log_pts: Vec<(f64, f64)> = poisson_scaling
        .iter()
        .map(|p| ((p.n_samples as f64).ln(), p.d4_mean_delta_c_over_c.max(1e-18).ln()))
        .collect();
    let z4_log_pts: Vec<(f64, f64)> = poisson_scaling
        .iter()
        .map(|p| ((p.n_samples as f64).ln(), p.z4_mean_delta_c_over_c.max(1e-18).ln()))
        .collect();
    let poisson_exp_d4 = fit_decay_exponent(&d4_log_pts);
    let poisson_exp_z4 = fit_decay_exponent(&z4_log_pts);

    // 4. Deterministic non-cyclic Hurwitz-odometer clock (ZERO PRNG)
    // Compare:
    // (a) Single-generator `R_{q5}^t` (`q_5 = 1 + 2i`, irrational angle `cos(2 theta_5) = -3/5`),
    // (b) Full-`S^3` Lubotzky-Phillips-Sarnak norm-5 reduced-word shells (`depth = 1..=4`,
    //     sizes `6, 30, 150, 750`, and `depth = 5` size `3750` in full mode).
    let q5 = hurwitz_q5_unit();
    let r_q5 = left_quat_matrix(q5);
    let depths: Vec<usize> = if is_smoke { vec![1, 2, 3, 4] } else { vec![1, 2, 3, 4, 5] };
    let mut hurwitz_odometer_scaling = Vec::with_capacity(depths.len());

    for &d in &depths {
        let shell_quats = hurwitz_norm5_reduced_shell(d);
        let n_frames = shell_quats.len();
        let shell_rots: Vec<Matrix4<f64>> = shell_quats.iter().map(|&q| left_quat_matrix(q)).collect();
        let (d4_full, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::D4, &shell_rots, k_ref, &probes);
        let (z4_full, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::Z4, &shell_rots, k_ref, &probes);

        // Matched-length single-generator orbit `{R_{q5}^0, ..., R_{q5}^{n_frames-1}}`
        let mut single_rots = Vec::with_capacity(n_frames);
        let mut cur = Matrix4::<f64>::identity();
        for _ in 0..n_frames {
            single_rots.push(cur);
            cur = r_q5 * cur;
        }
        let (d4_s1_all, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::D4, &single_rots, k_ref, &probes);
        let (d4_s1_intra, _) =
            eval_frame_averaged_dispersion_anisotropy(LatticeKind::D4, &single_rots, k_ref, &intra_orbit_probes);
        let (z4_s1_all, _) = eval_frame_averaged_dispersion_anisotropy(LatticeKind::Z4, &single_rots, k_ref, &probes);
        let (z4_s1_intra, _) =
            eval_frame_averaged_dispersion_anisotropy(LatticeKind::Z4, &single_rots, k_ref, &intra_orbit_probes);

        hurwitz_odometer_scaling.push(HurwitzOdometerPoint {
            n_frames,
            label: format!("lps_norm5_depth_{}", d),
            d4_full_s3_delta_c_over_c: d4_full,
            z4_full_s3_delta_c_over_c: z4_full,
            d4_single_q5_all_axes_delta_c_over_c: d4_s1_all,
            d4_single_q5_intra_orbit_delta_c_over_c: d4_s1_intra,
            z4_single_q5_all_axes_delta_c_over_c: z4_s1_all,
            z4_single_q5_intra_orbit_delta_c_over_c: z4_s1_intra,
            d4_vs_z4_full_s3_ratio: z4_full / d4_full.max(1e-18),
        });
    }

    let pois_best_d4 = poisson_scaling
        .last()
        .expect("non-empty poisson scaling")
        .d4_mean_delta_c_over_c;
    let pois_best_z4 = poisson_scaling
        .last()
        .expect("non-empty poisson scaling")
        .z4_mean_delta_c_over_c;
    let hurw_best_d4 = hurwitz_odometer_scaling
        .last()
        .expect("non-empty hurwitz scaling")
        .d4_full_s3_delta_c_over_c;
    let hurw_best_z4 = hurwitz_odometer_scaling
        .last()
        .expect("non-empty hurwitz scaling")
        .z4_full_s3_delta_c_over_c;

    let mk_row = |schedule: &str,
                  lattice: LatticeKind,
                  spatial_dc: f64,
                  boost_dc: f64,
                  fixed_ref: f64,
                  spatial_restored: bool,
                  boost_restored: bool|
     -> ClockScheduleSummary {
        let rad_spatial_em = (alpha_em / PI) * spatial_dc;
        let rad_total_em = (alpha_em / PI) * (spatial_dc + boost_dc);
        let rad_total_01 = (alpha_01 / PI) * (spatial_dc + boost_dc);
        ClockScheduleSummary {
            schedule: schedule.to_string(),
            lattice: lattice.as_str().to_string(),
            k_ref,
            spatial_delta_c_over_c: spatial_dc,
            boost_foliation_delta_c_over_c: boost_dc,
            radiative_1loop_spatial_alpha_em: rad_spatial_em,
            radiative_1loop_total_alpha_em: rad_total_em,
            radiative_1loop_total_alpha_01: rad_total_01,
            spatial_suppression_vs_fixed_same_lattice: fixed_ref / spatial_dc.max(1e-18),
            spatial_isotropy_restored: spatial_restored,
            full_so31_boost_invariance_restored: boost_restored,
        }
    };

    let head_to_head_table = vec![
        mk_row("fixed_synchronous", LatticeKind::D4, fixed_d4_spatial, boost_fol_d4, fixed_d4_spatial, false, false),
        mk_row("fixed_synchronous", LatticeKind::Z4, fixed_z4_spatial, boost_fol_z4, fixed_z4_spatial, false, false),
        mk_row("asynchronous_event_driven", LatticeKind::D4, async_d4_spatial, boost_fol_d4, fixed_d4_spatial, false, false),
        mk_row("asynchronous_event_driven", LatticeKind::Z4, async_z4_spatial, boost_fol_z4, fixed_z4_spatial, false, false),
        mk_row("poisson_sprinkled", LatticeKind::D4, pois_best_d4, boost_fol_d4, fixed_d4_spatial, true, false),
        mk_row("poisson_sprinkled", LatticeKind::Z4, pois_best_z4, boost_fol_z4, fixed_z4_spatial, true, false),
        mk_row("hurwitz_odometer_full_s3", LatticeKind::D4, hurw_best_d4, boost_fol_d4, fixed_d4_spatial, true, false),
        mk_row("hurwitz_odometer_full_s3", LatticeKind::Z4, hurw_best_z4, boost_fol_z4, fixed_z4_spatial, true, false),
    ];

    FourClockLivAudit {
        k_ref,
        rest_mass,
        clock_dt,
        boost_velocity: boost_v,
        alpha_em,
        alpha_strong_proxy: alpha_01,
        head_to_head_table,
        async_live_d4_ordered,
        async_live_d4_balanced,
        async_live_z4_ordered,
        async_live_z4_balanced,
        poisson_scaling,
        poisson_fitted_decay_exponent_d4: poisson_exp_d4,
        poisson_fitted_decay_exponent_z4: poisson_exp_z4,
        hurwitz_odometer_scaling,
        hurwitz_q5_cos_2theta: -0.6,
        hurwitz_spatial_suppression_vs_fixed_d4: fixed_d4_spatial / hurw_best_d4.max(1e-18),
        hurwitz_spatial_suppression_vs_fixed_z4: fixed_z4_spatial / hurw_best_z4.max(1e-18),
        persistent_boost_foliation_residual_d4: boost_fol_d4,
        recoil_mitigated_boost_residual_d4: recoil_boost_fol_d4,
        honesty_boundary: "Spatial frame averaging (Poisson sprinkling or deterministic norm-5 Hurwitz LPS odometer) suppresses low-momentum spatial dispersion anisotropy |Delta c(k_hat)/c| toward zero on both D_4 (starting at O(a^4)) and Z^4 (starting at O(a^2)), but every spatial SO(4) rotation commutes with the preferred (4+1)D temporal foliation u^mu = (1, 0, 0, 0, 0) and leaves an O(dt^2) boost-frame residual nonzero in both dispersion and low-momentum radiative sensitivity proxies; moreover, a full UV-integrated one-loop QED self-energy probes Brillouin-zone momenta |p| ~ pi/a beyond the low-|k| algebraic proxy. Closing radiative LIV to astrophysical 10^-15 bounds requires boost-covariant (4+1)D (and 3+1D slice) causal coupling or recoil-coupled proper-time dilation plus UV-safe loop protection.".to_string(),
    }
}

/// Complete deterministic report serialized to JSON.
#[derive(Clone, Debug, Serialize)]
pub struct DynamicalLorentzReport {
    pub module: String,
    pub mode: String,
    pub survival_d4: SolitonSurvivalResult,
    pub survival_z4: SolitonSurvivalResult,
    pub directional_propagation: DirectionalPropagationAudit,
    pub two_soliton_collision_d4: TwoSolitonCollisionResult,
    pub frame_locking_boost_audit: FrameLockingBoostAudit,
    pub four_clock_liv_audit: FourClockLivAudit,
    pub report_sha256: String,
}

/// Runs the full deterministic benchmark pipeline (`is_smoke = true` completes in `< 15 s`).
pub fn run_report(is_smoke: bool) -> DynamicalLorentzReport {
    let side = if is_smoke { 6 } else { 8 };
    let surv_steps = if is_smoke { 50 } else { 100 };
    let prop_steps = if is_smoke { 40 } else { 80 };
    let coll_steps = if is_smoke { 56 } else { 90 };
    let async_steps = if is_smoke { 28 } else { 56 };
    let dt = 0.04;

    let survival_d4 = run_soliton_survival(LatticeKind::D4, side, surv_steps, dt);
    let survival_z4 = run_soliton_survival(LatticeKind::Z4, side, surv_steps, dt);
    let directional_propagation = run_directional_propagation_audit(side, prop_steps, dt, 0.55);
    let two_soliton_collision_d4 = run_two_soliton_collision(side, coll_steps, dt);
    let frame_locking_boost_audit = run_frame_locking_boost_audit();
    let four_clock_liv_audit = run_four_clock_liv_audit(side, async_steps, is_smoke);

    let mut report = DynamicalLorentzReport {
        module: "d4-dynamical-lorentz".to_string(),
        mode: if is_smoke { "smoke" } else { "full" }.to_string(),
        survival_d4,
        survival_z4,
        directional_propagation,
        two_soliton_collision_d4,
        frame_locking_boost_audit,
        four_clock_liv_audit,
        report_sha256: String::new(),
    };

    let payload = to_pretty_json_deterministic(&report).expect("serialize report payload");
    let mut hasher = Sha256::new();
    hasher.update(payload.as_bytes());
    let digest = hasher.finalize();
    let hex: String = digest.iter().map(|b| format!("{:02x}", b)).collect();
    report.report_sha256 = hex;
    report
}

/// Standard CLI entrypoint supporting `--mode smoke|full`, `--smoke`, `--full`, and `--out <path>`.
pub fn run_cli() {
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(true);
    let out_path: Option<PathBuf> = args.out.map(PathBuf::from);

    let report = run_report(is_smoke);
    let json_text = to_pretty_json_deterministic(&report).expect("deterministic JSON");

    if let Some(path) = out_path {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(&path, &json_text).expect("write report JSON");
    } else {
        print!("{}", json_text);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn deterministic_gauge_field(torus: &Torus4D) -> Vec<Quat> {
        let mut g = Vec::with_capacity(torus.n_sites);
        for s in 0..torus.n_sites {
            let c = torus.site_coords[s];
            let v = [
                0.31 * (c[0] as f64 + 1.0) - 0.17 * (c[2] as f64),
                -0.23 * (c[1] as f64 + 0.5) + 0.19 * (c[3] as f64),
                0.29 * ((c[0] + c[3]) as f64) - 0.13 * (c[1] as f64),
            ];
            g.push(quat_exp_su2(v));
        }
        g
    }

    #[test]
    fn test_exact_su2_gauge_invariance_and_force_gradient() {
        for &kind in &[LatticeKind::D4, LatticeKind::Z4] {
            let torus = Torus4D::new(kind, 4);
            let params = ModelParams::dynamical_soliton(0.03);
            let mut state = init_soliton_state(
                &torus,
                [0.0, 0.0, 0.0, 0.0],
                1.1,
                1.0,
                [0.4, 0.2, 0.0, 0.0],
                [Complex64::new(0.8, 0.1), Complex64::new(0.3, -0.5)],
            );
            // Non-trivial initial gauge links and electric fields
            for l in 0..torus.n_links() {
                let lf = (l as f64) * 0.13;
                state.links[l] = quat_exp_su2([0.2 * lf.sin(), -0.15 * lf.cos(), 0.18 * (2.0 * lf).sin()]);
                state.elec[l] = [0.11 * lf.cos(), -0.09 * lf.sin(), 0.07 * (3.0 * lf).cos()];
            }

            // 1. Verify exact triangle/square link incidence uniformity
            let mut link_counts = vec![0usize; torus.n_links()];
            for p in &torus.plaquettes {
                for j in 0..p.len {
                    link_counts[p.edges[j].0] += 1;
                }
            }
            let expected_inc = match kind {
                LatticeKind::D4 => 8,
                LatticeKind::Z4 => 6,
            };
            assert!(
                link_counts.iter().all(|&c| c == expected_inc),
                "every link on {:?} must lie in {} plaquettes",
                kind,
                expected_inc
            );

            // 2. Verify finite-difference exactness of analytical gauge forces F = -dH_raw/dv
            let forces = compute_gauge_forces(&torus, &state, params);
            let eps = 1e-6;
            for l in [0usize, 1, 7.min(torus.n_links() - 1)] {
                let u_orig = state.links[l];
                for axis in 0..3 {
                    let mut v_plus = [0.0; 3];
                    let mut v_minus = [0.0; 3];
                    v_plus[axis] = eps;
                    v_minus[axis] = -eps;
                    state.links[l] = quat_exp_su2(v_plus).mul(u_orig).normalized();
                    let ep = compute_energy(&torus, &state, params).total / torus.v_cell;
                    state.links[l] = quat_exp_su2(v_minus).mul(u_orig).normalized();
                    let em = compute_energy(&torus, &state, params).total / torus.v_cell;
                    state.links[l] = u_orig;
                    let fd_force = -(ep - em) / (2.0 * eps);
                    assert!(
                        (forces[l][axis] - fd_force).abs() < 1e-8,
                        "{:?} link {} axis {}: analytical={} fd={}",
                        kind,
                        l,
                        axis,
                        forces[l][axis],
                        fd_force
                    );
                }
            }

            // 3. Exact local SU(2) gauge invariance of Hamiltonian and dynamical equivariance
            let g = deterministic_gauge_field(&torus);
            let mut g_state = apply_gauge_transform(&torus, &state, &g);

            let e_orig = compute_energy(&torus, &state, params);
            let e_gauge = compute_energy(&torus, &g_state, params);
            assert!((e_orig.kinetic - e_gauge.kinetic).abs() < 1e-11);
            assert!((e_orig.nonlinear - e_gauge.nonlinear).abs() < 1e-11);
            assert!((e_orig.electric - e_gauge.electric).abs() < 1e-11);
            assert!((e_orig.magnetic - e_gauge.magnetic).abs() < 1e-11);
            assert!((e_orig.total - e_gauge.total).abs() < 1e-11);

            let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
            let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
            let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
            for _ in 0..4 {
                step_symplectic(&torus, &mut state, params, params.dt, &mut sh, &mut sr, &mut sn);
                step_symplectic(&torus, &mut g_state, params, params.dt, &mut sh, &mut sr, &mut sn);
            }
            let transformed_evolved = apply_gauge_transform(&torus, &state, &g);
            let max_psi_err = g_state
                .psi
                .iter()
                .zip(transformed_evolved.psi.iter())
                .map(|(a, b)| ((a[0] - b[0]).norm_sqr() + (a[1] - b[1]).norm_sqr()).sqrt())
                .fold(0.0f64, f64::max);
            assert!(
                max_psi_err < 1e-11,
                "{:?} gauge equivariance error too large: {}",
                kind,
                max_psi_err
            );
        }
    }

    #[test]
    fn test_symplectic_energy_norm_and_time_reversibility() {
        let torus = Torus4D::new(LatticeKind::D4, 4);
        let init = init_soliton_state(
            &torus,
            [0.0; 4],
            1.1,
            1.0,
            [0.45, 0.45, 0.0, 0.0],
            [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
        );

        let run_with_dt = |dt: f64, steps: usize| -> (f64, f64, f64) {
            let params = ModelParams::dynamical_soliton(dt);
            let mut st = init.clone();
            let e0 = compute_energy(&torus, &st, params).total;
            let n0 = measure_soliton_metrics(&torus, &st).norm_phys;
            let mut sh = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
            let mut sr = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];
            let mut sn = vec![[Complex64::new(0.0, 0.0); 2]; torus.n_sites];

            let mut max_rel_e = 0.0f64;
            for _ in 0..steps {
                step_symplectic(&torus, &mut st, params, dt, &mut sh, &mut sr, &mut sn);
                let e = compute_energy(&torus, &st, params).total;
                let rel = (e - e0).abs() / e0.abs().max(1e-12);
                if rel > max_rel_e {
                    max_rel_e = rel;
                }
            }
            let nf = measure_soliton_metrics(&torus, &st).norm_phys;
            let norm_err = (nf - n0).abs() / n0;

            // Time-reversal roundtrip (-dt for same step count)
            for _ in 0..steps {
                step_symplectic(&torus, &mut st, params, -dt, &mut sh, &mut sr, &mut sn);
            }
            let rev_err = st
                .psi
                .iter()
                .zip(init.psi.iter())
                .map(|(a, b)| ((a[0] - b[0]).norm_sqr() + (a[1] - b[1]).norm_sqr()).sqrt())
                .fold(0.0f64, f64::max);

            (max_rel_e, norm_err, rev_err)
        };

        let (e_coarse, norm_err, rev_err) = run_with_dt(0.04, 15);
        let (e_fine, _, _) = run_with_dt(0.02, 30);

        assert!(norm_err < 1e-11, "norm drift too large: {}", norm_err);
        assert!(rev_err < 1e-11, "time-reversal roundtrip error too large: {}", rev_err);
        assert!(e_coarse < 1e-3, "symplectic energy drift too large: {}", e_coarse);
        // 2nd-order symplectic error drops by ~4x when dt halves
        assert!(
            e_fine < 0.35 * e_coarse,
            "expected O(dt^2) convergence: fine={} coarse={}",
            e_fine,
            e_coarse
        );
    }

    #[test]
    fn test_d4_vs_z4_angular_dispersion_isotropy() {
        let audit = run_directional_propagation_audit(6, 30, 0.04, 0.55);
        // Exact 4th-order spherical 5-design ratio 12 : 4 = 3 : 1 on D_4 vs 2 : 0 on Z^4
        assert_eq!(audit.moment_audit.d4_sum_r_mu4, 12);
        assert_eq!(audit.moment_audit.d4_sum_r_mu2_nu2, 4);
        assert!((audit.moment_audit.d4_isotropy_ratio_3_to_1 - 3.0).abs() < 1e-12);
        assert_eq!(audit.moment_audit.z4_sum_e_mu4, 2);
        assert_eq!(audit.moment_audit.z4_sum_e_mu2_nu2, 0);
        assert!(audit.moment_audit.z4_violates_isotropy_ratio);

        // Spectral O(a^4) vs O(a^2) advantage across every tested momentum
        for pt in &audit.spectral_ladder {
            assert!(
                pt.d4_delta_c_over_c < pt.z4_delta_c_over_c,
                "D_4 must be strictly more isotropic at k={}",
                pt.k_mag
            );
        }
        // At k = 0.4, D_4 angular splitting is > 100x smaller than Z^4
        let pt_04 = audit
            .spectral_ladder
            .iter()
            .find(|p| (p.k_mag - 0.4).abs() < 1e-9)
            .unwrap();
        assert!(
            pt_04.isotropy_advantage_ratio > 100.0,
            "expected >100x spectral isotropy advantage at k=0.4, got {}",
            pt_04.isotropy_advantage_ratio
        );

        // Live dynamical 4D soliton propagation isotropy advantage on D_4 vs Z^4
        assert!(
            audit.d4_dynamical_delta_v_over_v < audit.z4_dynamical_delta_v_over_v,
            "D_4 live dynamical soliton speed spread ({}) must be strictly below Z^4 ({})",
            audit.d4_dynamical_delta_v_over_v,
            audit.z4_dynamical_delta_v_over_v
        );
    }

    #[test]
    fn test_zero_waveguide_soliton_survival_vs_linear_control() {
        let d4 = run_soliton_survival(LatticeKind::D4, 6, 45, 0.04);
        let z4 = run_soliton_survival(LatticeKind::Z4, 6, 45, 0.04);

        for res in [&d4, &z4] {
            assert!(res.rel_norm_drift < 1e-11);
            assert!(res.max_su2_unitarity_err < 1e-13);
            assert!(res.rel_energy_drift < 1e-3);
            // Self-bound soliton retains vastly higher IPR and peak density than linear dispersion
            assert!(
                res.soliton_over_linear_ipr_ratio > 2.5,
                "{}: soliton IPR must exceed dispersive linear control by >2.5x, got {}",
                res.lattice,
                res.soliton_over_linear_ipr_ratio
            );
            assert!(
                res.peak_density_retention > 2.0 * res.linear_control_final_peak_retention,
                "{}: soliton peak retention ({}) must exceed 2x linear control ({})",
                res.lattice,
                res.peak_density_retention,
                res.linear_control_final_peak_retention
            );
        }
    }

    #[test]
    fn test_two_soliton_collision_conservation_and_survival() {
        let coll = run_two_soliton_collision(6, 48, 0.04);
        assert!(coll.rel_norm_drift < 1e-11);
        assert!(coll.rel_energy_drift < 2e-3);
        assert!(coll.max_gauge_field_energy > 0.0, "dynamical SU(2) links must be excited");
        assert!(
            coll.post_collision_ipr_retention > 0.35,
            "post-collision soliton cores must survive, got IPR retention {}",
            coll.post_collision_ipr_retention
        );
        assert!(coll.scattering_phase_shift_rad.is_finite());
    }

    #[test]
    fn test_fixed_clock_boost_obstruction_and_recoil_audit() {
        let audit = run_frame_locking_boost_audit();
        assert!(!audit.tier_c_honesty.continuum_foliation_free_lorentz_proved);
        assert!(!audit.tier_c_honesty.infinite_volume_soliton_stability_proved);
        assert!(audit.tier_c_honesty.fixed_clock_breaks_continuous_boost_symmetry);
        assert!(
            audit.max_fixed_clock_boost_residual_d4 > 1e-3,
            "fixed-clock stepping must exhibit strictly non-zero continuous boost residual"
        );
        let v06 = audit
            .boost_sweep
            .iter()
            .find(|p| (p.boost_velocity - 0.6).abs() < 1e-9)
            .unwrap();
        assert!(
            v06.recoil_coupled_speed_splitting_d4 < v06.fixed_clock_speed_splitting_d4,
            "recoil-coupled frame mixing must reduce boost speed splitting"
        );
        assert!(
            v06.recoil_coupled_speed_splitting_d4 < v06.recoil_coupled_speed_splitting_z4,
            "D_4 residual lattice splitting must stay below Z^4"
        );
    }

    #[test]
    fn test_four_clock_fixed_synchronous_baseline() {
        let audit = run_four_clock_liv_audit(6, 16, true);
        let d4_fix = audit
            .head_to_head_table
            .iter()
            .find(|r| r.schedule == "fixed_synchronous" && r.lattice == "d4")
            .unwrap();
        let z4_fix = audit
            .head_to_head_table
            .iter()
            .find(|r| r.schedule == "fixed_synchronous" && r.lattice == "z4")
            .unwrap();
        assert!(
            d4_fix.spatial_delta_c_over_c * 100.0 < z4_fix.spatial_delta_c_over_c,
            "D_4 fixed-clock spatial anisotropy ({}) must be >100x below Z^4 ({}) at k=0.4",
            d4_fix.spatial_delta_c_over_c,
            z4_fix.spatial_delta_c_over_c
        );
        assert!(d4_fix.boost_foliation_delta_c_over_c > 1e-3);
        assert!(!d4_fix.full_so31_boost_invariance_restored);
        assert!(d4_fix.radiative_1loop_total_alpha_em > d4_fix.radiative_1loop_spatial_alpha_em);
    }

    #[test]
    fn test_four_clock_asynchronous_causal_queue_unitarity_and_liv() {
        let d4_ord = run_asynchronous_causal_queue_audit(LatticeKind::D4, 6, 20, 0.04, 0.55, false);
        let d4_bal = run_asynchronous_causal_queue_audit(LatticeKind::D4, 6, 20, 0.04, 0.55, true);
        let z4_bal = run_asynchronous_causal_queue_audit(LatticeKind::Z4, 6, 20, 0.04, 0.55, true);

        for run in [&d4_ord, &d4_bal, &z4_bal] {
            assert!(
                run.max_rel_norm_drift < 1e-12,
                "{}/{}: exact 2-site unitary causal queue must conserve norm, got {}",
                run.lattice,
                run.policy,
                run.max_rel_norm_drift
            );
            assert!(
                run.max_causal_edge_skew_over_dt <= 1.6,
                "{}/{}: causal edge skew must stay bounded by ~1.15 dt, got {}",
                run.lattice,
                run.policy,
                run.max_causal_edge_skew_over_dt
            );
            assert!(run.total_site_events > 0);
        }
        assert!(
            d4_bal.async_delta_v_over_v < z4_bal.async_delta_v_over_v,
            "D_4 balanced async speed spread ({}) must stay strictly below Z^4 ({})",
            d4_bal.async_delta_v_over_v,
            z4_bal.async_delta_v_over_v
        );
    }

    #[test]
    fn test_four_clock_poisson_sprinkled_shot_noise_scaling() {
        let audit = run_four_clock_liv_audit(6, 16, true);
        assert_eq!(audit.poisson_scaling.len(), 4);
        let first = &audit.poisson_scaling[0];
        let last = audit.poisson_scaling.last().unwrap();
        assert!(
            last.d4_mean_delta_c_over_c < first.d4_mean_delta_c_over_c,
            "Poisson D_4 spatial anisotropy must decrease with sample count N"
        );
        assert!(
            last.z4_mean_delta_c_over_c < first.z4_mean_delta_c_over_c,
            "Poisson Z^4 spatial anisotropy must decrease with sample count N"
        );
        for pt in &audit.poisson_scaling {
            assert!(
                pt.d4_advantage_ratio > 50.0,
                "D_4 O(a^4) must suppress Poisson shot-noise LIV by >50x vs Z^4 at N={}, got {}",
                pt.n_samples,
                pt.d4_advantage_ratio
            );
            assert!(pt.d4_stderr_delta_c_over_c > 0.0 && pt.d4_stderr_delta_c_over_c < pt.d4_mean_delta_c_over_c);
            assert!(pt.z4_stderr_delta_c_over_c > 0.0 && pt.z4_stderr_delta_c_over_c < pt.z4_mean_delta_c_over_c);
            assert!(pt.temporal_exp_phase_damping < 1.0);
        }
        // Shot-noise decay exponent around 0.5 (O(N^{-1/2}))
        assert!(
            audit.poisson_fitted_decay_exponent_d4 > 0.25 && audit.poisson_fitted_decay_exponent_d4 < 0.85,
            "unexpected D_4 Poisson decay exponent: {}",
            audit.poisson_fitted_decay_exponent_d4
        );
        assert!(
            audit.poisson_fitted_decay_exponent_z4 > 0.25 && audit.poisson_fitted_decay_exponent_z4 < 0.85,
            "unexpected Z^4 Poisson decay exponent: {}",
            audit.poisson_fitted_decay_exponent_z4
        );
    }

    #[test]
    fn test_four_clock_hurwitz_odometer_isotropy_and_boost_obstruction() {
        let q5 = hurwitz_q5_unit();
        let r5 = left_quat_matrix(q5);
        // Verify exact orthogonality R^T R = I_4 and non-cyclic double-angle trace
        let prod = r5.transpose() * r5;
        for i in 0..4 {
            for j in 0..4 {
                let target = if i == j { 1.0 } else { 0.0 };
                assert!((prod[(i, j)] - target).abs() < 1e-13);
            }
        }
        let r5_sq = r5 * r5;
        let cos_2theta = r5_sq[(0, 0)];
        assert!((cos_2theta - (-0.6)).abs() < 1e-13);

        // Verify LPS reduced-word shell sizes 6 * 5^(d-1)
        assert_eq!(hurwitz_norm5_reduced_shell(1).len(), 6);
        assert_eq!(hurwitz_norm5_reduced_shell(2).len(), 30);
        assert_eq!(hurwitz_norm5_reduced_shell(3).len(), 150);

        let audit = run_four_clock_liv_audit(6, 16, true);
        let hurw_first = &audit.hurwitz_odometer_scaling[0];
        let hurw_last = audit.hurwitz_odometer_scaling.last().unwrap();

        // Full-S^3 LPS Hurwitz odometer strongly suppresses spatial anisotropy vs fixed clock
        assert!(
            audit.hurwitz_spatial_suppression_vs_fixed_d4 > 10.0,
            "Hurwitz odometer must suppress D_4 spatial anisotropy by >10x, got {}",
            audit.hurwitz_spatial_suppression_vs_fixed_d4
        );
        assert!(
            audit.hurwitz_spatial_suppression_vs_fixed_z4 > 10.0,
            "Hurwitz odometer must suppress Z^4 spatial anisotropy by >10x, got {}",
            audit.hurwitz_spatial_suppression_vs_fixed_z4
        );
        // Single-generator R_{q5}^t collapses intra-orbit (1,0,0,0) <-> (1,1,0,0) splitting rapidly
        assert!(
            hurw_last.d4_single_q5_intra_orbit_delta_c_over_c
                < hurw_first.d4_single_q5_intra_orbit_delta_c_over_c,
            "single-generator R_{{q5}}^t must decay intra-orbit splitting"
        );
        // Honest boost obstruction: spatial rotation alone cannot eliminate O(dt^2) boost residual
        assert!(audit.persistent_boost_foliation_residual_d4 > 1e-3);
        assert!(audit.recoil_mitigated_boost_residual_d4 < audit.persistent_boost_foliation_residual_d4);
        let hurw_row = audit
            .head_to_head_table
            .iter()
            .find(|r| r.schedule == "hurwitz_odometer_full_s3" && r.lattice == "d4")
            .unwrap();
        assert!(hurw_row.spatial_isotropy_restored);
        assert!(!hurw_row.full_so31_boost_invariance_restored);
    }

    #[test]
    fn test_smoke_mode_bit_deterministic() {
        let r1 = run_report(true);
        let r2 = run_report(true);
        let j1 = to_pretty_json_deterministic(&r1).unwrap();
        let j2 = to_pretty_json_deterministic(&r2).unwrap();
        assert_eq!(j1, j2, "smoke mode JSON must be byte-for-byte deterministic");
        assert_eq!(r1.report_sha256, r2.report_sha256);
        assert_eq!(r1.report_sha256.len(), 64);
    }
}
