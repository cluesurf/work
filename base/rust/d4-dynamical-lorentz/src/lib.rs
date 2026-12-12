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
use std::collections::BTreeMap;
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
            caveat: "Finite-volume D_4 dynamical-link solitons establish O(a^4) spatial rotational isotropy over Z^4 O(a^2) without external waveguides, but fixed-clock discrete stepping strictly breaks continuous SO(3,1) boost invariance at finite momentum; recoil-coupled proper-time dilation lowers boost speed splitting without proving foliation-free continuum Lorentz invariance or infinite-volume soliton stability.".to_string(),
        },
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
    pub report_sha256: String,
}

/// Runs the full deterministic benchmark pipeline (`is_smoke = true` completes in `< 8 s`).
pub fn run_report(is_smoke: bool) -> DynamicalLorentzReport {
    let side = if is_smoke { 6 } else { 8 };
    let surv_steps = if is_smoke { 50 } else { 100 };
    let prop_steps = if is_smoke { 40 } else { 80 };
    let coll_steps = if is_smoke { 56 } else { 90 };
    let dt = 0.04;

    let survival_d4 = run_soliton_survival(LatticeKind::D4, side, surv_steps, dt);
    let survival_z4 = run_soliton_survival(LatticeKind::Z4, side, surv_steps, dt);
    let directional_propagation = run_directional_propagation_audit(side, prop_steps, dt, 0.55);
    let two_soliton_collision_d4 = run_two_soliton_collision(side, coll_steps, dt);
    let frame_locking_boost_audit = run_frame_locking_boost_audit();

    let mut report = DynamicalLorentzReport {
        module: "d4-dynamical-lorentz".to_string(),
        mode: if is_smoke { "smoke" } else { "full" }.to_string(),
        survival_d4,
        survival_z4,
        directional_propagation,
        two_soliton_collision_d4,
        frame_locking_boost_audit,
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
