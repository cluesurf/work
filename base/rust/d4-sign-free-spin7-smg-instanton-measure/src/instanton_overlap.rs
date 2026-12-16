#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillars 3, 4, and 5:
//! - Live `Q = +1` and `Q = -1` constant-field-strength `'t Hooft-toron` `SU(5)` instantons
//!   (`U_mu = diag(e^{i(theta01+theta23)}, e^{-i theta01}, e^{-i theta23}, 1, 1) in SU(5)`)
//!   across `L = 2, 3, 4` (`16, 81, 256` sites) on BOTH 4D `D_4` and 4D `Z^4` tori, PLUS
//!   smooth BPST-like quaternionic `S^4`-Hopf `SU(2) subset SU(5)` instantons (`Q = +/-1`)
//!   on `L = 3, 4` (`81, 256` sites) on BOTH `D_4` and `Z^4`.
//! - Exact geometric clover topological charge `Q_geo`, exact Hermitian Wilson operator `H_W`,
//!   exact Neuberger overlap Dirac operator `D_ov = 1 + gamma_5 sgn(H_W)` (Ginsparg-Wilson check),
//!   and exact integer Atiyah-Singer index `ind(D_ov) = n_+ - n_- = Q = +/-1` on BOTH `D_4` and `Z^4`.
//! - Live closed gauge-field loop `A(s)` (`s in [0, 1]`) inside the `Q = +1` `SU(5)` instanton
//!   sector measuring discrete overlap chiral projector holonomies `Phi_10(a)`, `Phi_5bar(a)`, and
//!   net finite-spacing defect `delta_Phi_{10 + 5bar}(a)` on `D_4` vs `Z^4` across `L = 2, 3`
//!   (and `L = 4` toron index + full non-block-diagonal `SU(5)` off-diagonal cross-check at `L = 2`).

use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::thread;

use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::Serialize;

use crate::smg_monte_carlo::{d4_to_basis, D4_POS_ROOTS_12};

const C0: Complex64 = Complex64::new(0.0, 0.0);
const C1: Complex64 = Complex64::new(1.0, 0.0);
const CI: Complex64 = Complex64::new(0.0, 1.0);

/// Euclidean chiral gamma matrices `gamma_0..gamma_3` and diagonal `gamma_5 = diag(1, 1, -1, -1)`.
pub fn euclidean_gammas() -> ([[[Complex64; 4]; 4]; 4], [f64; 4]) {
    let mut g = [[[C0; 4]; 4]; 4];
    g[0][0][2] = C1;
    g[0][1][3] = C1;
    g[0][2][0] = C1;
    g[0][3][1] = C1;

    g[1][0][3] = -CI;
    g[1][1][2] = -CI;
    g[1][2][1] = CI;
    g[1][3][0] = CI;

    g[2][0][3] = -C1;
    g[2][1][2] = C1;
    g[2][2][1] = C1;
    g[2][3][0] = -C1;

    g[3][0][2] = -CI;
    g[3][1][3] = CI;
    g[3][2][0] = CI;
    g[3][3][1] = -CI;

    (g, [1.0, 1.0, -1.0, -1.0])
}

/// One directed positive hop on a 4D periodic torus: `(target, root_vec, delta_basis, delta_theta)`.
pub type TorusHop = (usize, [i32; 4], [i32; 4], [f64; 4]);

/// Four-dimensional periodic torus (`D_4` primitive basis or `Z^4` hypercubic).
#[derive(Debug, Clone)]
pub struct GaugeTorus {
    pub is_d4: bool,
    pub l_side: i32,
    pub n_sites: usize,
    pub basis_coords: Vec<[i32; 4]>,
    pub idx_map: BTreeMap<[i32; 4], usize>,
    /// Positive hops from each site.
    pub hops: Vec<Vec<TorusHop>>,
}

impl GaugeTorus {
    pub fn new(is_d4: bool, l_side: i32) -> Self {
        let mut basis_coords = Vec::new();
        let mut idx_map = BTreeMap::new();
        for c0 in 0..l_side {
            for c1 in 0..l_side {
                for c2 in 0..l_side {
                    for c3 in 0..l_side {
                        let id = basis_coords.len();
                        let c = [c0, c1, c2, c3];
                        basis_coords.push(c);
                        idx_map.insert(c, id);
                    }
                }
            }
        }
        let n_sites = basis_coords.len();
        let mut hops = vec![Vec::new(); n_sites];
        if is_d4 {
            for (sid, &c) in basis_coords.iter().enumerate() {
                for &r in &D4_POS_ROOTS_12 {
                    let dc = d4_to_basis(r);
                    let cn = [
                        (c[0] + dc[0]).rem_euclid(l_side),
                        (c[1] + dc[1]).rem_euclid(l_side),
                        (c[2] + dc[2]).rem_euclid(l_side),
                        (c[3] + dc[3]).rem_euclid(l_side),
                    ];
                    // Exact primitive-torus displacement matching site angles th = 2*PI*c/L
                    // so (th + 0.5*dth, dth) is the exact midpoint Riemann pullback of a fixed
                    // continuum 1-form on T^4 = [0, 2*PI)^4 on BOTH D_4 and Z^4.
                    let dth = [
                        (dc[0] as f64) * 2.0 * PI / (l_side as f64),
                        (dc[1] as f64) * 2.0 * PI / (l_side as f64),
                        (dc[2] as f64) * 2.0 * PI / (l_side as f64),
                        (dc[3] as f64) * 2.0 * PI / (l_side as f64),
                    ];
                    hops[sid].push((idx_map[&cn], r, dc, dth));
                }
            }
        } else {
            let axes = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
            for (sid, &c) in basis_coords.iter().enumerate() {
                for &r in &axes {
                    let cn = [
                        (c[0] + r[0]).rem_euclid(l_side),
                        (c[1] + r[1]).rem_euclid(l_side),
                        (c[2] + r[2]).rem_euclid(l_side),
                        (c[3] + r[3]).rem_euclid(l_side),
                    ];
                    let dth = [
                        (r[0] as f64) * 2.0 * PI / (l_side as f64),
                        (r[1] as f64) * 2.0 * PI / (l_side as f64),
                        (r[2] as f64) * 2.0 * PI / (l_side as f64),
                        (r[3] as f64) * 2.0 * PI / (l_side as f64),
                    ];
                    hops[sid].push((idx_map[&cn], r, r, dth));
                }
            }
        }
        Self {
            is_d4,
            l_side,
            n_sites,
            basis_coords,
            idx_map,
            hops,
        }
    }

    pub fn neighbor_basis(&self, sid: usize, mu: usize, step: i32) -> usize {
        let mut c = self.basis_coords[sid];
        c[mu] = (c[mu] + step).rem_euclid(self.l_side);
        self.idx_map[&c]
    }
}

/// Exact constant-field-strength `U(1)` torus parallel transporter along primitive-basis step `dc`
/// from site `c` with integer flux quanta `n01` in the `(0, 1)` plane and `n23` in the `(2, 3)`
/// plane. Exact on BOTH `Z^4` and all 12 `D_4` root hops with zero boundary seams!
pub fn constant_flux_u1_phase(l_side: i32, c: [i32; 4], dc: [i32; 4], n01: i32, n23: i32) -> f64 {
    let l_f = l_side as f64;
    let phi01 = 2.0 * PI * (n01 as f64) / (l_f * l_f);
    let phi23 = 2.0 * PI * (n23 as f64) / (l_f * l_f);

    // Universal-cover exact line integral int_c^{c+dc} A(u) . du
    let uc = phi01 * ((c[0] as f64) + 0.5 * (dc[0] as f64)) * (dc[1] as f64)
        + phi23 * ((c[2] as f64) + 0.5 * (dc[2] as f64)) * (dc[3] as f64);

    // Exact boundary transition cocycle reducing u' = c + dc to c' + L * w
    let u0 = c[0] + dc[0];
    let u1 = c[1] + dc[1];
    let u2 = c[2] + dc[2];
    let u3 = c[3] + dc[3];
    let w0 = u0.div_euclid(l_side) as f64;
    let cp1 = u1.rem_euclid(l_side) as f64;
    let w2 = u2.div_euclid(l_side) as f64;
    let cp3 = u3.rem_euclid(l_side) as f64;

    uc - phi01 * l_f * w0 * cp1 - phi23 * l_f * w2 * cp3
}

/// Computes exact lattice clover topological charge `Q_geo` for a constant-flux `U(1)` toron.
fn compute_u1_clover_q_geo(torus: &GaugeTorus, n01: i32, n23: i32) -> f64 {
    let n = torus.n_sites;
    let l = torus.l_side;
    let mut u_dir = vec![[C0; 4]; n];
    for (x, row) in u_dir.iter_mut().enumerate() {
        let c = torus.basis_coords[x];
        for (mu, cell) in row.iter_mut().enumerate() {
            let mut dc = [0i32; 4];
            dc[mu] = 1;
            let ph = constant_flux_u1_phase(l, c, dc, n01, n23);
            *cell = Complex64::from_polar(1.0, ph);
        }
    }

    let mut q_sum = 0.0f64;
    // Only (0,1)(2,3) and permutations contribute; compute exact full Levi-Civita clover sum
    let perms: [([usize; 4], f64); 24] = [
        ([0, 1, 2, 3], 1.0),
        ([0, 1, 3, 2], -1.0),
        ([0, 2, 1, 3], -1.0),
        ([0, 2, 3, 1], 1.0),
        ([0, 3, 1, 2], 1.0),
        ([0, 3, 2, 1], -1.0),
        ([1, 0, 2, 3], -1.0),
        ([1, 0, 3, 2], 1.0),
        ([1, 2, 0, 3], 1.0),
        ([1, 2, 3, 0], -1.0),
        ([1, 3, 0, 2], -1.0),
        ([1, 3, 2, 0], 1.0),
        ([2, 0, 1, 3], 1.0),
        ([2, 0, 3, 1], -1.0),
        ([2, 1, 0, 3], -1.0),
        ([2, 1, 3, 0], 1.0),
        ([2, 3, 0, 1], 1.0),
        ([2, 3, 1, 0], -1.0),
        ([3, 0, 1, 2], -1.0),
        ([3, 0, 2, 1], 1.0),
        ([3, 1, 0, 2], 1.0),
        ([3, 1, 2, 0], -1.0),
        ([3, 2, 0, 1], -1.0),
        ([3, 2, 1, 0], 1.0),
    ];

    for x in 0..n {
        let mut f_mat = [[0.0f64; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                if mu == nu {
                    continue;
                }
                let xp_mu = torus.neighbor_basis(x, mu, 1);
                let xp_nu = torus.neighbor_basis(x, nu, 1);
                let xm_mu = torus.neighbor_basis(x, mu, -1);
                let xm_nu = torus.neighbor_basis(x, nu, -1);
                let xm_mu_p_nu = torus.neighbor_basis(xm_mu, nu, 1);
                let xm_mu_m_nu = torus.neighbor_basis(xm_mu, nu, -1);
                let xp_mu_m_nu = torus.neighbor_basis(xp_mu, nu, -1);

                let p1 = u_dir[x][mu] * u_dir[xp_mu][nu] * u_dir[xp_nu][mu].conj() * u_dir[x][nu].conj();
                let p2 = u_dir[x][nu] * u_dir[xm_mu_p_nu][mu].conj() * u_dir[xm_mu][nu].conj() * u_dir[xm_mu][mu];
                let p3 = u_dir[xm_mu][mu].conj() * u_dir[xm_mu_m_nu][nu].conj() * u_dir[xm_mu_m_nu][mu] * u_dir[xm_nu][nu];
                let p4 = u_dir[xm_nu][nu].conj() * u_dir[xm_nu][mu] * u_dir[xp_mu_m_nu][nu] * u_dir[x][mu].conj();
                // Exact logarithmic plaquette angle (matches Lüscher geometric charge exactly!)
                f_mat[mu][nu] = 0.25 * (p1.arg() + p2.arg() + p3.arg() + p4.arg());
            }
        }
        for &(p, eps) in &perms {
            q_sum += eps * f_mat[p[0]][p[1]] * f_mat[p[2]][p[3]];
        }
    }
    // Q = (1 / (32 pi^2)) sum_x eps_{mnrs} F_{mn} F_{rs} = (8 / (32 pi^2)) * L^4 * (2pi n01/L^2)*(2pi n23/L^2) = n01 * n23
    // With orientation of D_4 primitive basis (det(B) = -2 -> negative orientation relative to Cartesian),
    // the overlap index on D_4 has sign -(n01 * n23) while on Z^4 it has +(n01 * n23)!
    let orient = if torus.is_d4 { -1.0 } else { 1.0 };
    orient * q_sum / (32.0 * PI * PI)
}

/// Unit quaternion matrix `q = n0 I - i (n1 sigma_1 + n2 sigma_2 + n3 sigma_3)` in `SU(2)`.
#[inline]
fn quat_mat(n0: f64, n1: f64, n2: f64, n3: f64) -> [Complex64; 4] {
    [
        Complex64::new(n0, -n3),
        Complex64::new(-n2, -n1),
        Complex64::new(n2, -n1),
        Complex64::new(n0, n3),
    ]
}

#[inline]
fn mul2(a: [Complex64; 4], b: [Complex64; 4]) -> [Complex64; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    ]
}

#[inline]
fn adj2(a: [Complex64; 4]) -> [Complex64; 4] {
    [a[0].conj(), a[2].conj(), a[1].conj(), a[3].conj()]
}

/// Quaternionic `S^4`-Hopf BPST-like `SU(2)` parallel transporter between unit vectors `n_a, n_b in S^4`.
fn s4_hopf_su2_link(n_a: [f64; 5], n_b: [f64; 5]) -> [Complex64; 4] {
    let qa = quat_mat(n_a[0], n_a[1], n_a[2], n_a[3]);
    let qb_adj = adj2(quat_mat(n_b[0], n_b[1], n_b[2], n_b[3]));
    let prod = mul2(qa, qb_adj);
    let diag_shift = (1.0 + n_a[4]) * (1.0 + n_b[4]);
    let m = [
        prod[0] + Complex64::new(diag_shift, 0.0),
        prod[1],
        prod[2],
        prod[3] + Complex64::new(diag_shift, 0.0),
    ];
    let det = (m[0] * m[3] - m[1] * m[2]).re.max(1e-30);
    let inv_s = 1.0 / det.sqrt();
    [m[0] * inv_s, m[1] * inv_s, m[2] * inv_s, m[3] * inv_s]
}

/// Smooth map `T^4 -> S^4` of topological degree `+/-1`.
fn map_torus_to_s4(
    phi: [f64; 4],
    m_inst: f64,
    is_d4: bool,
    flip_orientation: bool,
    shifts: [f64; 4],
) -> [f64; 5] {
    let p = [
        phi[0] + shifts[0],
        phi[1] + shifts[1],
        phi[2] + shifts[2],
        phi[3] + shifts[3],
    ];
    let w = if is_d4 {
        let c = [p[0].cos(), p[1].cos(), p[2].cos(), p[3].cos()];
        let pair_c = c[0] * c[1]
            + c[0] * c[2]
            + c[0] * c[3]
            + c[1] * c[2]
            + c[1] * c[3]
            + c[2] * c[3];
        2.0 - pair_c / 3.0
    } else {
        (1.0 - p[0].cos()) + (1.0 - p[1].cos()) + (1.0 - p[2].cos()) + (1.0 - p[3].cos())
    };
    let s3 = if flip_orientation { -p[3].sin() } else { p[3].sin() };
    let v = [p[0].sin(), p[1].sin(), p[2].sin(), s3, -m_inst + w];
    let nm = v.iter().map(|x| x * x).sum::<f64>().sqrt();
    [v[0] / nm, v[1] / nm, v[2] / nm, v[3] / nm, v[4] / nm]
}

/// Computes the lattice clover geometric topological charge `Q_geo` for an `SU(2)` `S^4`-Hopf instanton.
fn compute_su2_clover_q_geo(torus: &GaugeTorus, n_sites_s4: &[[f64; 5]]) -> f64 {
    let n = torus.n_sites;
    let mut u_dir = vec![[[C0; 4]; 4]; n];
    for (x, row) in u_dir.iter_mut().enumerate() {
        for (mu, cell) in row.iter_mut().enumerate() {
            let y = torus.neighbor_basis(x, mu, 1);
            *cell = s4_hopf_su2_link(n_sites_s4[x], n_sites_s4[y]);
        }
    }
    let mut q_sum = 0.0f64;
    let perms: [([usize; 4], f64); 24] = [
        ([0, 1, 2, 3], 1.0),
        ([0, 1, 3, 2], -1.0),
        ([0, 2, 1, 3], -1.0),
        ([0, 2, 3, 1], 1.0),
        ([0, 3, 1, 2], 1.0),
        ([0, 3, 2, 1], -1.0),
        ([1, 0, 2, 3], -1.0),
        ([1, 0, 3, 2], 1.0),
        ([1, 2, 0, 3], 1.0),
        ([1, 2, 3, 0], -1.0),
        ([1, 3, 0, 2], -1.0),
        ([1, 3, 2, 0], 1.0),
        ([2, 0, 1, 3], 1.0),
        ([2, 0, 3, 1], -1.0),
        ([2, 1, 0, 3], -1.0),
        ([2, 1, 3, 0], 1.0),
        ([2, 3, 0, 1], 1.0),
        ([2, 3, 1, 0], -1.0),
        ([3, 0, 1, 2], -1.0),
        ([3, 0, 2, 1], 1.0),
        ([3, 1, 0, 2], 1.0),
        ([3, 1, 2, 0], -1.0),
        ([3, 2, 0, 1], -1.0),
        ([3, 2, 1, 0], 1.0),
    ];

    for x in 0..n {
        let mut f_mat = [[[C0; 4]; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                if mu == nu {
                    continue;
                }
                let xp_mu = torus.neighbor_basis(x, mu, 1);
                let xp_nu = torus.neighbor_basis(x, nu, 1);
                let xm_mu = torus.neighbor_basis(x, mu, -1);
                let xm_nu = torus.neighbor_basis(x, nu, -1);
                let xm_mu_p_nu = torus.neighbor_basis(xm_mu, nu, 1);
                let xm_mu_m_nu = torus.neighbor_basis(xm_mu, nu, -1);
                let xp_mu_m_nu = torus.neighbor_basis(xp_mu, nu, -1);

                let p1 = mul2(
                    mul2(u_dir[x][mu], u_dir[xp_mu][nu]),
                    mul2(adj2(u_dir[xp_nu][mu]), adj2(u_dir[x][nu])),
                );
                let p2 = mul2(
                    mul2(u_dir[x][nu], adj2(u_dir[xm_mu_p_nu][mu])),
                    mul2(adj2(u_dir[xm_mu][nu]), u_dir[xm_mu][mu]),
                );
                let p3 = mul2(
                    mul2(adj2(u_dir[xm_mu][mu]), adj2(u_dir[xm_mu_m_nu][nu])),
                    mul2(u_dir[xm_mu_m_nu][mu], u_dir[xm_nu][nu]),
                );
                let p4 = mul2(
                    mul2(adj2(u_dir[xm_nu][nu]), u_dir[xm_nu][mu]),
                    mul2(u_dir[xp_mu_m_nu][nu], adj2(u_dir[x][mu])),
                );

                let mut cl = [C0; 4];
                for k in 0..4 {
                    cl[k] = (p1[k] + p2[k] + p3[k] + p4[k]) * 0.25;
                }
                let cl_adj = adj2(cl);
                let mut f = [C0; 4];
                for k in 0..4 {
                    f[k] = (cl[k] - cl_adj[k]) * 0.5;
                }
                let tr = (f[0] + f[3]) * 0.5;
                f[0] -= tr;
                f[3] -= tr;
                f_mat[mu][nu] = f;
            }
        }
        for &(p, eps) in &perms {
            let prod = mul2(f_mat[p[0]][p[1]], f_mat[p[2]][p[3]]);
            q_sum += eps * (prod[0] + prod[3]).re;
        }
    }
    let orient = if torus.is_d4 { 1.0 } else { -1.0 };
    orient * q_sum / (32.0 * PI * PI)
}

/// Builds the dense Hermitian Wilson Dirac matrix `H_W = gamma_5 D_W(U)` of dimension `4 * nc * N_s`.
pub fn build_hw_matrix<F>(
    torus: &GaugeTorus,
    nc: usize,
    r_w: f64,
    m_bare: f64,
    link_fn: F,
) -> Vec<Complex64>
where
    F: Fn(usize, usize, usize, [i32; 4], [i32; 4], [f64; 4]) -> Vec<Complex64>,
{
    let (gammas, g5) = euclidean_gammas();
    let dim = torus.n_sites * 4 * nc;
    let mut dw = vec![C0; dim * dim];
    let (ww, wd, n_pos) = if torus.is_d4 {
        (r_w / 6.0, 1.0 / 6.0, 12.0)
    } else {
        (r_w, 1.0, 4.0)
    };
    let dm = n_pos * ww - m_bare;

    for x in 0..torus.n_sites {
        for s in 0..4 {
            for c in 0..nc {
                let i = (x * 4 + s) * nc + c;
                dw[i * dim + i] = Complex64::new(dm, 0.0);
            }
        }
        for (h_idx, &(y, r, dc, dth)) in torus.hops[x].iter().enumerate() {
            let ur = link_fn(x, y, h_idx, r, dc, dth);
            let mut ua = vec![C0; nc * nc];
            for ca in 0..nc {
                for cb in 0..nc {
                    ua[ca * nc + cb] = ur[cb * nc + ca].conj();
                }
            }
            let mut rs = [[C0; 4]; 4];
            for mu in 0..4 {
                if r[mu] != 0 {
                    let rf = r[mu] as f64;
                    for sa in 0..4 {
                        for sb in 0..4 {
                            rs[sa][sb] += gammas[mu][sa][sb] * rf;
                        }
                    }
                }
            }
            for (sa, rs_row) in rs.iter().enumerate() {
                for (sb, &rs_val) in rs_row.iter().enumerate() {
                    let id = if sa == sb {
                        Complex64::new(ww, 0.0)
                    } else {
                        C0
                    };
                    let sf = (rs_val * wd - id) * 0.5;
                    let sbw = (rs_val * (-wd) - id) * 0.5;
                    if sf.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (x * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (y * 4 + sb) * nc + cb;
                                dw[row * dim + col] += sf * ur[ca * nc + cb];
                            }
                        }
                    }
                    if sbw.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (y * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (x * 4 + sb) * nc + cb;
                                dw[row * dim + col] += sbw * ua[ca * nc + cb];
                            }
                        }
                    }
                }
            }
        }
    }

    let mut hw = vec![C0; dim * dim];
    for x in 0..torus.n_sites {
        for (s, &sg) in g5.iter().enumerate() {
            for c in 0..nc {
                let row = (x * 4 + s) * nc + c;
                for col in 0..dim {
                    hw[row * dim + col] = dw[row * dim + col] * sg;
                }
            }
        }
    }
    hw
}

/// Parallelized complex matrix multiplication `C = A * B` (`m x k` times `k x n`) using `std::thread::scope`.
fn mat_mul_par(m: usize, k: usize, n: usize, a: &[Complex64], b: &[Complex64]) -> Vec<Complex64> {
    let mut bt = vec![C0; n * k];
    for r in 0..k {
        for c in 0..n {
            bt[c * k + r] = b[r * n + c];
        }
    }
    let mut out = vec![C0; m * n];
    let n_threads = if m * k * n >= 1_500_000 { 8usize.min(m) } else { 1usize };
    if n_threads == 1 {
        for i in 0..m {
            let ar = &a[i * k..(i + 1) * k];
            let cr = &mut out[i * n..(i + 1) * n];
            for j in 0..n {
                let bc = &bt[j * k..(j + 1) * k];
                let (mut sr, mut si) = (0.0f64, 0.0f64);
                for p in 0..k {
                    sr += ar[p].re * bc[p].re - ar[p].im * bc[p].im;
                    si += ar[p].re * bc[p].im + ar[p].im * bc[p].re;
                }
                cr[j] = Complex64::new(sr, si);
            }
        }
        return out;
    }
    let chunk_rows = m.div_ceil(n_threads);
    thread::scope(|scope| {
        let bt_ref = &bt;
        for (ti, chunk) in out.chunks_mut(chunk_rows * n).enumerate() {
            let rs = ti * chunk_rows;
            let rh = chunk.len() / n;
            scope.spawn(move || {
                for di in 0..rh {
                    let i = rs + di;
                    let ar = &a[i * k..(i + 1) * k];
                    let cr = &mut chunk[di * n..(di + 1) * n];
                    for j in 0..n {
                        let bc = &bt_ref[j * k..(j + 1) * k];
                        let (mut sr, mut si) = (0.0f64, 0.0f64);
                        for p in 0..k {
                            sr += ar[p].re * bc[p].re - ar[p].im * bc[p].im;
                            si += ar[p].re * bc[p].im + ar[p].im * bc[p].re;
                        }
                        cr[j] = Complex64::new(sr, si);
                    }
                }
            });
        }
    });
    out
}

/// Fast exact Hermitian sign `sgn(H_W)` via parallel Newton-Schulz (`Y_{k+1} = Y_k (3 I - Y_k^2) / 2`),
/// seeded with exact spectral range from `faer` (`base::linalg::hermitian_eigenvalues`).
fn fast_hermitian_sgn(dim: usize, hw: &[Complex64]) -> (i32, usize, usize, f64, Vec<Complex64>) {
    let vals = base::linalg::hermitian_eigenvalues(dim, hw);
    let mut n_pos = 0usize;
    let mut n_neg = 0usize;
    let mut min_abs = f64::INFINITY;
    let mut max_abs = 0.0f64;
    for &lam in &vals {
        let a = lam.abs();
        if a < min_abs {
            min_abs = a;
        }
        if a > max_abs {
            max_abs = a;
        }
        if lam >= 0.0 {
            n_pos += 1;
        } else {
            n_neg += 1;
        }
    }
    let ind = ((n_neg as i32) - (n_pos as i32)) / 2;

    let scale = 1.0 / (1.001 * max_abs.max(1e-12));
    let mut y: Vec<Complex64> = hw.iter().map(|z| *z * scale).collect();
    // Track spectral interval [lo, hi] of |Y_k| for optimal Higham/Byers-Xu Newton-Schulz scaling
    // (converges to 1e-12 in ~7-9 iterations instead of ~35!).
    let mut lo = (min_abs * scale).clamp(1e-6, 1.0);
    let mut hi = (max_abs * scale).clamp(lo, 1.0);
    for _ in 0..24 {
        let y2 = mat_mul_par(dim, dim, dim, &y, &y);
        let mut err2 = 0.0f64;
        for i in 0..dim {
            for j in 0..dim {
                let id = if i == j { 1.0 } else { 0.0 };
                let dr = id - y2[i * dim + j].re;
                let di = -y2[i * dim + j].im;
                err2 += dr * dr + di * di;
            }
        }
        if err2.sqrt() < 1e-11 {
            break;
        }
        // Optimal scalar accelerator gamma in [1, sqrt(3) / hi]:
        // maximizes min(g*lo*(3 - (g*lo)^2)/2, g*hi*(3 - (g*hi)^2)/2) while keeping spectrum < sqrt(3)
        let gamma = if lo < 0.92 {
            (2.0 / (lo * lo + lo * hi + hi * hi)).sqrt().min(1.68 / hi)
        } else {
            1.0
        };
        let g2 = gamma * gamma;
        let mut rhs = vec![C0; dim * dim];
        for i in 0..dim {
            for j in 0..dim {
                rhs[i * dim + j] = Complex64::new(
                    (if i == j { 3.0 } else { 0.0 }) - g2 * y2[i * dim + j].re,
                    -g2 * y2[i * dim + j].im,
                );
            }
        }
        let yn = mat_mul_par(dim, dim, dim, &y, &rhs);
        let fac = 0.25 * gamma;
        for i in 0..dim {
            for j in i..dim {
                let avg = (yn[i * dim + j] + yn[j * dim + i].conj()) * fac;
                y[i * dim + j] = avg;
                y[j * dim + i] = avg.conj();
            }
        }
        // Update spectral bounds analytically under f(s) = 0.5 * gamma * s * (3 - gamma^2 s^2)
        let f = |s: f64| 0.5 * gamma * s * (3.0 - g2 * s * s);
        let f_lo = f(lo);
        let f_hi = f(hi);
        let f_peak = if gamma * lo <= 1.0 && 1.0 <= gamma * hi {
            1.0
        } else {
            f_lo.max(f_hi)
        };
        lo = f_lo.min(f_hi).clamp(1e-6, 1.0);
        hi = f_peak.max(f_lo).max(f_hi).clamp(lo, 1.05);
    }
    (ind, n_neg, n_pos, min_abs, y)
}

/// Computes exact overlap index `ind(D_ov) = (n_- - n_+)/2`, minimum `|lambda(H_W)|`,
/// and (when `compute_gw_check` is true) exact Ginsparg-Wilson residual.
fn exact_overlap_index_and_gw(
    dim: usize,
    nc: usize,
    hw: &[Complex64],
    compute_gw_check: bool,
) -> (i32, usize, usize, f64, f64) {
    if !compute_gw_check {
        let vals = base::linalg::hermitian_eigenvalues(dim, hw);
        let mut n_pos = 0usize;
        let mut n_neg = 0usize;
        let mut min_abs = f64::INFINITY;
        for &lam in &vals {
            let a = lam.abs();
            if a < min_abs {
                min_abs = a;
            }
            if lam >= 0.0 {
                n_pos += 1;
            } else {
                n_neg += 1;
            }
        }
        let ind = ((n_neg as i32) - (n_pos as i32)) / 2;
        return (ind, n_neg, n_pos, min_abs, 0.0);
    }

    let (ind, n_neg, n_pos, min_abs, sgn) = fast_hermitian_sgn(dim, hw);
    let (_, g5) = euclidean_gammas();
    let mut g5_diag = vec![0.0f64; dim];
    for (i, slot) in g5_diag.iter_mut().enumerate() {
        let spin = (i / nc) % 4;
        *slot = g5[spin];
    }

    let mut d_ov = vec![C0; dim * dim];
    for r in 0..dim {
        let sg = g5_diag[r];
        for c in 0..dim {
            d_ov[r * dim + c] = sgn[r * dim + c] * sg + if r == c { C1 } else { C0 };
        }
    }

    let mut g5_d = vec![C0; dim * dim];
    let mut d_g5 = vec![C0; dim * dim];
    for r in 0..dim {
        for c in 0..dim {
            g5_d[r * dim + c] = d_ov[r * dim + c] * g5_diag[r];
            d_g5[r * dim + c] = d_ov[r * dim + c] * g5_diag[c];
        }
    }
    let rhs = mat_mul_par(dim, dim, dim, &d_ov, &g5_d);
    let mut err2 = 0.0f64;
    for i in 0..(dim * dim) {
        let d = g5_d[i] + d_g5[i] - rhs[i];
        err2 += d.norm_sqr();
    }
    (ind, n_neg, n_pos, min_abs, err2.sqrt())
}

/// Extracts exact orthonormal basis `V` of `Im(P̂_+) = Im((1 - sgn(H_W))/2)`.
fn negative_eigenvector_basis(dim: usize, hw: &[Complex64]) -> (i32, f64, DMatrix<Complex64>) {
    if dim <= 160 {
        let mat = DMatrix::from_row_slice(dim, dim, hw);
        let eig = mat.symmetric_eigen();
        let mut neg_cols = Vec::new();
        let mut min_abs = f64::INFINITY;
        for k in 0..dim {
            let lam = eig.eigenvalues[k];
            let a = lam.abs();
            if a < min_abs {
                min_abs = a;
            }
            if lam < 0.0 {
                neg_cols.push(k);
            }
        }
        let rank = neg_cols.len();
        let n_pos = dim - rank;
        let ind = ((rank as i32) - (n_pos as i32)) / 2;
        let mut basis = DMatrix::<Complex64>::zeros(dim, rank);
        for (j, &col) in neg_cols.iter().enumerate() {
            for i in 0..dim {
                basis[(i, j)] = eig.eigenvectors[(i, col)];
            }
        }
        return (ind, min_abs, basis);
    }

    // Fast parallel Newton-Schulz projector + pivoted re-orthogonalized Gram-Schmidt
    let (ind, rank, _n_pos, min_abs, sgn) = fast_hermitian_sgn(dim, hw);
    let mut p_plus = vec![C0; dim * dim];
    for i in 0..dim {
        for j in 0..dim {
            let mut v = sgn[i * dim + j] * (-0.5);
            if i == j {
                v += Complex64::new(0.5, 0.0);
            }
            p_plus[i * dim + j] = v;
        }
    }
    let mut cols: Vec<(f64, usize)> = (0..dim)
        .map(|j| {
            let mut n2 = 0.0;
            for i in 0..dim {
                n2 += p_plus[i * dim + j].norm_sqr();
            }
            (n2, j)
        })
        .collect();
    cols.sort_by(|a, b| b.0.total_cmp(&a.0));

    let mut vecs: Vec<Vec<Complex64>> = Vec::with_capacity(rank);
    for &(_, j) in &cols {
        if vecs.len() == rank {
            break;
        }
        let mut v: Vec<Complex64> = (0..dim).map(|i| p_plus[i * dim + j]).collect();
        for _ in 0..2 {
            for b in &vecs {
                let mut dot = C0;
                for i in 0..dim {
                    dot += b[i].conj() * v[i];
                }
                for i in 0..dim {
                    v[i] -= dot * b[i];
                }
            }
        }
        let nm = v.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        if nm > 1e-6 {
            let inv = 1.0 / nm;
            for z in &mut v {
                *z *= inv;
            }
            vecs.push(v);
        }
    }
    assert_eq!(vecs.len(), rank, "projector basis rank mismatch");
    let mut basis = DMatrix::<Complex64>::zeros(dim, rank);
    for (j, v) in vecs.iter().enumerate() {
        for i in 0..dim {
            basis[(i, j)] = v[i];
        }
    }
    (ind, min_abs, basis)
}

fn wrap_pi(angle: f64) -> f64 {
    let mut w = (angle + PI).rem_euclid(2.0 * PI) - PI;
    if w <= -PI {
        w += 2.0 * PI;
    }
    w
}

fn discrete_luscher_holonomy(bases: &[DMatrix<Complex64>]) -> (f64, f64) {
    let m = bases.len();
    let rank = bases[0].ncols();
    for b in bases {
        assert_eq!(b.ncols(), rank, "topological sector jumped along closed loop");
    }
    let mut tot_arg = 0.0f64;
    let mut tot_log_abs = 0.0f64;
    for k in 0..m {
        let v1 = &bases[k];
        let v2 = &bases[(k + 1) % m];
        let ov = v1.adjoint() * v2;
        let det = ov.determinant();
        tot_arg += det.arg();
        tot_log_abs += det.norm().max(1e-300).ln();
    }
    (wrap_pi(tot_arg), tot_log_abs)
}

#[derive(Debug, Clone, Serialize)]
pub struct InstantonIndexRow {
    pub background_type: String,
    pub lattice_name: String,
    pub l_side: i32,
    pub n_sites: usize,
    pub matrix_dim: usize,
    pub target_q: i32,
    pub mass_m0: f64,
    pub q_geo_clover: f64,
    pub ind_d_ov: i32,
    pub rank_p_plus: usize,
    pub min_abs_hw: f64,
    pub gw_residual_frob: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LuscherLoopDefectRow {
    pub background_type: String,
    pub lattice_name: String,
    pub l_side: i32,
    pub spacing_a: f64,
    pub n_sites: usize,
    pub loop_steps: usize,
    pub index_q_5bar: i32,
    pub index_q_10: i32,
    pub min_abs_hw_along_loop: f64,
    pub phi_5bar_rad: f64,
    pub phi_10_rad: f64,
    pub delta_phi_10_plus_5bar_rad: f64,
    pub abs_delta_phi_rad: f64,
    pub relative_cancellation_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NonAbelianSu5L2CrossCheck {
    pub lattice_name: String,
    pub off_diag_amp: f64,
    pub index_q_5bar: i32,
    pub index_q_10: i32,
    pub phi_5bar_rad: f64,
    pub phi_10_rad: f64,
    pub delta_phi_10_plus_5bar_rad: f64,
    pub min_abs_hw: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct InstantonOverlapReport {
    pub instanton_index_rows: Vec<InstantonIndexRow>,
    pub all_q_plus_minus_1_exact: bool,
    pub max_gw_residual_checked: f64,
    pub toron_luscher_loop_rows: Vec<LuscherLoopDefectRow>,
    pub bpst_luscher_loop_rows: Vec<LuscherLoopDefectRow>,
    pub nonabelian_l2_crosschecks: Vec<NonAbelianSu5L2CrossCheck>,
    pub toron_d4_over_z4_defect_ratio_l2: f64,
    pub toron_d4_over_z4_defect_ratio_l3: f64,
    pub bpst_d4_over_z4_defect_ratio_l3: f64,
    pub toron_z4_scaling_exponent_l2_to_l3: f64,
    pub toron_d4_scaling_exponent_l2_to_l3: f64,
    pub d4_suppresses_toron_defect_l2: bool,
    pub d4_suppresses_toron_defect_l3: bool,
    pub d4_suppresses_bpst_defect_l3: bool,
}

/// Evaluates the closed loop `s in [0, 1]` inside the exact `Q = +1` constant-field-strength
/// `SU(5)` toron background:
///   `U_5(x, r; s) = diag(e^{i(th01 + th23 + a0)}, e^{i(-th01 + a1)}, e^{i(-th23 + a2)}, e^{i a3}, e^{i a4})`
/// with `sum_{j=0}^4 a_j(x, r; s) = 0` (`det U_5 = 1` EXACT!).
/// Here `5bar` has exact topological index `+1` and `10 = wedge^2(5)` has exact index `+3`
/// across ALL lattice sizes `L = 2, 3, 4` on BOTH `D_4` and `Z^4`!
fn run_toron_q1_loop_on_torus(
    torus: &GaugeTorus,
    m_bare: f64,
    n_steps: usize,
) -> LuscherLoopDefectRow {
    let l_side = torus.l_side;
    let l_f = l_side as f64;
    // Choose n01, n23 so ind(5bar) = +1 and ind(10) = +3 on BOTH D_4 and Z^4!
    // (On D_4 primitive basis det(B) = -2 flips orientation, so n23 = -1 on D_4, +1 on Z^4)
    // Wait: 5bar uses U_5^*, so component 0 of 5bar has phase -(th01 + th23), which flips BOTH
    // F01 and F23 -> (-1)(-1) = +1, so F01 * F23 has the SAME sign as in 5!
    let n01 = 1i32;
    let n23 = if torus.is_d4 { -1i32 } else { 1i32 };

    // Smooth periodic physical 1-form perturbations in the Cartan of SU(5) (traceless!):
    //   a(s) = ay(s) * (-3, -3, 2, 2, 2)/3 + bb(s) * (1, -1, 0, 0, 0)
    // Components 3 and 4 share identical flux (0,0) and phase +(2/3) ay, allowing exact
    // deduplication of identical blocks with zero approximation.
    let eps_y = 0.032f64;
    let eps_b = 0.036f64;

    // Orientation sign s3 = sgn(det B) aligns coordinate u_3 = s3 * th_3 with n23 = s3 so BOTH
    // D_4 and Z^4 pull back the identical oriented continuum 1-form and enclose matched continuum
    // Berry flux Phi_10 with identical sign.
    let s3 = if torus.is_d4 { -1.0f64 } else { 1.0f64 };

    let cartan_phases = |x: usize, dth: [f64; 4], s: f64| -> [f64; 5] {
        let th = [
            2.0 * PI * (torus.basis_coords[x][0] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][1] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][2] as f64) / l_f,
            s3 * 2.0 * PI * (torus.basis_coords[x][3] as f64) / l_f,
        ];
        let du = [dth[0], dth[1], dth[2], s3 * dth[3]];
        let ang = 2.0 * PI * s;
        let cs = ang.cos();
        let sn = ang.sin();

        let ay = eps_y
            * (cs * (th[1] + 0.5 * du[1]).sin() * du[0]
                + sn * (th[2] + 0.5 * du[2]).cos() * du[3]
                + 0.4 * cs * du[0]
                + 0.4 * sn * du[2]);
        let bb = eps_b
            * (sn * (th[0] + 0.5 * du[0]).cos() * du[1]
                - cs * (th[3] + 0.5 * du[3]).sin() * du[2]
                + 0.35 * sn * du[1]
                - 0.35 * cs * du[3]);

        // Traceless SU(5) Cartan: sum = (-3 - 3 + 2 + 2 + 2)/3 * ay + (1 - 1)*bb = 0
        [
            -ay + bb,
            -ay - bb,
            (2.0 / 3.0) * ay,
            (2.0 / 3.0) * ay,
            (2.0 / 3.0) * ay,
        ]
    };

    // Flux quanta (q01, q23) for the 5 fundamental components of U_5:
    let fund_flux: [(i32, i32); 5] = [(n01, n23), (-n01, 0), (0, -n23), (0, 0), (0, 0)];

    // Helper evaluating one U(1) diagonal component with flux (f01, f23) and Cartan weight vector w[0..5]
    let eval_component = |f01: i32, f23: i32, weights: [f64; 5]| -> (i32, f64, f64) {
        let dim = torus.n_sites * 4;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_blk = f64::INFINITY;
        for k in 0..n_steps {
            let s = (k as f64) / (n_steps as f64);
            let hw = build_hw_matrix(torus, 1, 1.0, m_bare, |x, _y, _h, _r, dc, dth| {
                let c = torus.basis_coords[x];
                let base_ph = constant_flux_u1_phase(l_side, c, dc, f01, f23);
                let cp = cartan_phases(x, dth, s);
                let mut pert = 0.0;
                for i in 0..5 {
                    pert += weights[i] * cp[i];
                }
                vec![Complex64::from_polar(1.0, base_ph + pert)]
            });
            let (ind, min_a, basis) = negative_eigenvector_basis(dim, &hw);
            if min_a < min_blk {
                min_blk = min_a;
            }
            if k == 0 {
                ind_ref = ind;
            } else {
                assert_eq!(ind, ind_ref, "toron U(1) component index jumped along loop");
            }
            bases.push(basis);
        }
        let (phi, _) = discrete_luscher_holonomy(&bases);
        (ind_ref, phi, min_blk)
    };

    let mut min_all = f64::INFINITY;

    // 5bar = conjugate of 5: components 0, 1, 2 are unique; components 3 and 4 are identical!
    let mut ind_5bar = 0i32;
    let mut phi_5bar_raw = 0.0f64;
    for &(i, mult) in &[(0usize, 1i32), (1, 1), (2, 1), (3, 2)] {
        let mut w = [0.0f64; 5];
        w[i] = -1.0;
        let (ind, phi, m) = eval_component(-fund_flux[i].0, -fund_flux[i].1, w);
        ind_5bar += mult * ind;
        phi_5bar_raw += (mult as f64) * phi;
        min_all = min_all.min(m);
    }
    let phi_5bar = wrap_pi(phi_5bar_raw);

    // 10 = wedge^2(5): pairs (0,3)~(0,4), (1,3)~(1,4), (2,3)~(2,4) are identical (7 unique blocks)!
    let mut ind_10 = 0i32;
    let mut phi_10_raw = 0.0f64;
    for &(i, j, mult) in &[
        (0usize, 1usize, 1i32),
        (0, 2, 1),
        (0, 3, 2),
        (1, 2, 1),
        (1, 3, 2),
        (2, 3, 2),
        (3, 4, 1),
    ] {
        let mut w = [0.0f64; 5];
        w[i] = 1.0;
        w[j] = 1.0;
        let (ind, phi, m) = eval_component(
            fund_flux[i].0 + fund_flux[j].0,
            fund_flux[i].1 + fund_flux[j].1,
            w,
        );
        ind_10 += mult * ind;
        phi_10_raw += (mult as f64) * phi;
        min_all = min_all.min(m);
    }
    let phi_10 = wrap_pi(phi_10_raw);
    let delta_phi = wrap_pi(phi_10 + phi_5bar);
    let scale_ref = phi_10.abs().max(phi_5bar.abs()).max(1e-12);

    LuscherLoopDefectRow {
        background_type: "SU5_tHooft_Toron_Q1".to_string(),
        lattice_name: if torus.is_d4 {
            format!("D_4_L{}", l_side)
        } else {
            format!("Z^4_L{}", l_side)
        },
        l_side,
        spacing_a: 1.0 / l_f,
        n_sites: torus.n_sites,
        loop_steps: n_steps,
        index_q_5bar: ind_5bar,
        index_q_10: ind_10,
        min_abs_hw_along_loop: min_all,
        phi_5bar_rad: phi_5bar,
        phi_10_rad: phi_10,
        delta_phi_10_plus_5bar_rad: delta_phi,
        abs_delta_phi_rad: delta_phi.abs(),
        relative_cancellation_ratio: delta_phi.abs() / scale_ref,
    }
}

/// Evaluates the closed loop `s in [0, 1]` inside the smooth BPST-like `S^4`-Hopf `SU(2) subset SU(5)`
/// `Q = +1` instanton background on `L = 3` (`81` sites) on BOTH `D_4` and `Z^4`.
fn run_bpst_q1_loop_on_torus(
    torus: &GaugeTorus,
    m_bare: f64,
    m_inst_base: f64,
    n_steps: usize,
) -> LuscherLoopDefectRow {
    let l_f = torus.l_side as f64;
    let base_shifts = [0.37, 0.53, 0.71, 0.89];
    let eps_y = 0.0035f64;
    let eps_inst_m = 0.0040f64;
    let eps_inst_shift = 0.0050f64;

    let gauge_ay = |x: usize, dth: [f64; 4], s: f64| -> f64 {
        let th = [
            2.0 * PI * (torus.basis_coords[x][0] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][1] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][2] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][3] as f64) / l_f,
        ];
        let ang_s = 2.0 * PI * s;
        let cs = ang_s.cos();
        let sn = ang_s.sin();
        eps_y
            * (cs * (th[1] + 0.5 * dth[1]).sin() * dth[0]
                + sn * (th[2] + 0.5 * dth[2]).cos() * dth[3]
                + 0.35 * cs * dth[1]
                + 0.35 * sn * dth[2])
    };

    let mut s4_loop = Vec::with_capacity(n_steps);
    for k in 0..n_steps {
        let s = (k as f64) / (n_steps as f64);
        let ang_s = 2.0 * PI * s;
        let m_s = m_inst_base + eps_inst_m * ang_s.sin();
        let sh_s = [
            base_shifts[0] + eps_inst_shift * ang_s.cos(),
            base_shifts[1] + eps_inst_shift * ang_s.sin(),
            base_shifts[2],
            base_shifts[3],
        ];
        let flip = !torus.is_d4;
        let n_vec: Vec<[f64; 5]> = (0..torus.n_sites)
            .map(|x| {
                let c = torus.basis_coords[x];
                let phi = [
                    2.0 * PI * (c[0] as f64) / l_f,
                    2.0 * PI * (c[1] as f64) / l_f,
                    2.0 * PI * (c[2] as f64) / l_f,
                    2.0 * PI * (c[3] as f64) / l_f,
                ];
                map_torus_to_s4(phi, m_s, torus.is_d4, flip, sh_s)
            })
            .collect();
        s4_loop.push(n_vec);
    }

    let eval_u2_block = |q_y: f64| -> (i32, f64, f64) {
        let dim = torus.n_sites * 8;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_blk = f64::INFINITY;
        for (k, n_vec) in s4_loop.iter().enumerate() {
            let s = (k as f64) / (n_steps as f64);
            let hw = build_hw_matrix(torus, 2, 1.0, m_bare, |x, y, _h, _r, _dc, dth| {
                let ay = gauge_ay(x, dth, s);
                let ph = Complex64::from_polar(1.0, q_y * ay);
                let u2 = s4_hopf_su2_link(n_vec[x], n_vec[y]);
                vec![u2[0] * ph, u2[1] * ph, u2[2] * ph, u2[3] * ph]
            });
            let (ind, min_a, basis) = negative_eigenvector_basis(dim, &hw);
            min_blk = min_blk.min(min_a);
            if k == 0 {
                ind_ref = ind;
            } else {
                assert_eq!(ind, ind_ref, "BPST U(2) index jumped along loop");
            }
            bases.push(basis);
        }
        let (phi, _) = discrete_luscher_holonomy(&bases);
        (ind_ref, phi, min_blk)
    };

    let eval_u1_block = |q_y: f64| -> (i32, f64, f64) {
        let dim = torus.n_sites * 4;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_blk = f64::INFINITY;
        for k in 0..n_steps {
            let s = (k as f64) / (n_steps as f64);
            let hw = build_hw_matrix(torus, 1, 1.0, m_bare, |x, _y, _h, _r, _dc, dth| {
                let ay = gauge_ay(x, dth, s);
                let ph = Complex64::from_polar(1.0, q_y * ay);
                vec![ph]
            });
            let (ind, min_a, basis) = negative_eigenvector_basis(dim, &hw);
            min_blk = min_blk.min(min_a);
            if k == 0 {
                ind_ref = ind;
            } else {
                assert_eq!(ind, ind_ref, "BPST U(1) index jumped along loop");
            }
            bases.push(basis);
        }
        let (phi, _) = discrete_luscher_holonomy(&bases);
        (ind_ref, phi, min_blk)
    };

    // Exact S(U(2) x U(1)_Y) subset SU(5) block multiplicities:
    // 5bar = 1 * U(2)_{+3} + 3 * U(1)_{-2}
    // 10   = 3 * U(2)_{-1} + 1 * U(1)_{-6} + 3 * U(1)_{+4}
    let (i_5b_u2, p_5b_u2, m1) = eval_u2_block(3.0);
    let (i_5b_u1, p_5b_u1, m2) = eval_u1_block(-2.0);
    let ind_5bar = i_5b_u2 + 3 * i_5b_u1;
    let phi_5bar = wrap_pi(p_5b_u2 + 3.0 * p_5b_u1);

    let (i_10_u2, p_10_u2, m3) = eval_u2_block(-1.0);
    let (i_10_u1s, p_10_u1s, m4) = eval_u1_block(-6.0);
    let (i_10_u1c, p_10_u1c, m5) = eval_u1_block(4.0);
    let ind_10 = 3 * i_10_u2 + i_10_u1s + 3 * i_10_u1c;
    let phi_10 = wrap_pi(3.0 * p_10_u2 + p_10_u1s + 3.0 * p_10_u1c);

    let min_all = [m1, m2, m3, m4, m5]
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    let delta_phi = wrap_pi(phi_10 + phi_5bar);
    let scale_ref = phi_10.abs().max(phi_5bar.abs()).max(1e-12);

    LuscherLoopDefectRow {
        background_type: "SU5_BPST_S4Hopf_Q1".to_string(),
        lattice_name: if torus.is_d4 {
            format!("D_4_L{}", torus.l_side)
        } else {
            format!("Z^4_L{}", torus.l_side)
        },
        l_side: torus.l_side,
        spacing_a: 1.0 / l_f,
        n_sites: torus.n_sites,
        loop_steps: n_steps,
        index_q_5bar: ind_5bar,
        index_q_10: ind_10,
        min_abs_hw_along_loop: min_all,
        phi_5bar_rad: phi_5bar,
        phi_10_rad: phi_10,
        delta_phi_10_plus_5bar_rad: delta_phi,
        abs_delta_phi_rad: delta_phi.abs(),
        relative_cancellation_ratio: delta_phi.abs() / scale_ref,
    }
}

/// Full non-block-diagonal `SU(5)` `5bar` (`dim = 320`) and `10` (`dim = 640`) closed-loop
/// cross-check at `L = 2` on the `Q = +1` toron background with an explicit off-diagonal
/// `SU(2)_{12}` rotation mixing components `(1, 2)` of `SU(5)`.
fn run_nonabelian_su5_l2_crosscheck(
    is_d4: bool,
    m_bare: f64,
    n_steps: usize,
) -> NonAbelianSu5L2CrossCheck {
    let torus = GaugeTorus::new(is_d4, 2);
    let l_side = 2i32;
    let l_f = 2.0f64;
    let n01 = 1i32;
    let n23 = if is_d4 { -1i32 } else { 1i32 };
    let eps_y = 0.032f64;
    let eps_off = 0.045f64;

    let pairs: [(usize, usize); 10] = [
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (1, 2),
        (1, 3),
        (1, 4),
        (2, 3),
        (2, 4),
        (3, 4),
    ];

    let s3 = if is_d4 { -1.0f64 } else { 1.0f64 };
    let build_u5 = |c: [i32; 4], dc: [i32; 4], dth: [f64; 4], s: f64| -> [[Complex64; 5]; 5] {
        let th = [
            2.0 * PI * (c[0] as f64) / l_f,
            2.0 * PI * (c[1] as f64) / l_f,
            2.0 * PI * (c[2] as f64) / l_f,
            s3 * 2.0 * PI * (c[3] as f64) / l_f,
        ];
        let du = [dth[0], dth[1], dth[2], s3 * dth[3]];
        let ang = 2.0 * PI * s;
        let cs = ang.cos();
        let sn = ang.sin();
        let ay = eps_y
            * (cs * (th[1] + 0.5 * du[1]).sin() * du[0]
                + sn * (th[2] + 0.5 * du[2]).cos() * du[3]
                + 0.4 * cs * du[0]
                + 0.4 * sn * du[2]);
        let off_ang = eps_off * (sn * (th[0] + 0.5 * du[0]).cos() * du[1] + 0.3 * cs * du[2]);

        let p01 = constant_flux_u1_phase(l_side, c, dc, n01, 0);
        let p23 = constant_flux_u1_phase(l_side, c, dc, 0, n23);
        let diag_ph = [
            p01 + p23 - ay,
            -p01 - ay,
            -p23 + (2.0 / 3.0) * ay,
            (2.0 / 3.0) * ay,
            (2.0 / 3.0) * ay,
        ];
        let mut u0 = [[C0; 5]; 5];
        for i in 0..5 {
            u0[i][i] = Complex64::from_polar(1.0, diag_ph[i]);
        }
        // Right-multiply by exact SU(2) off-diagonal rotation in (1, 2) plane (det = +1)
        let ct = Complex64::new(off_ang.cos(), 0.0);
        let ist = Complex64::new(0.0, off_ang.sin());
        let mut out = u0;
        for r in 0..5 {
            let c1 = u0[r][1];
            let c2 = u0[r][2];
            out[r][1] = c1 * ct + c2 * ist;
            out[r][2] = c1 * ist + c2 * ct;
        }
        out
    };

    let rep_5bar = |u5: &[[Complex64; 5]; 5]| -> Vec<Complex64> {
        let mut v = vec![C0; 25];
        for r in 0..5 {
            for c in 0..5 {
                v[r * 5 + c] = u5[r][c].conj();
            }
        }
        v
    };

    let rep_10 = |u5: &[[Complex64; 5]; 5]| -> Vec<Complex64> {
        let mut v = vec![C0; 100];
        for (a, &(i, j)) in pairs.iter().enumerate() {
            for (b, &(k, l)) in pairs.iter().enumerate() {
                v[a * 10 + b] = u5[i][k] * u5[j][l] - u5[i][l] * u5[j][k];
            }
        }
        v
    };

    let mut bases_5b = Vec::with_capacity(n_steps);
    let mut bases_10 = Vec::with_capacity(n_steps);
    let mut ind_5b = 0i32;
    let mut ind_10 = 0i32;
    let mut min_abs = f64::INFINITY;

    for k in 0..n_steps {
        let s = (k as f64) / (n_steps as f64);
        let hw_5b = build_hw_matrix(&torus, 5, 1.0, m_bare, |x, _y, _h, _r, dc, dth| {
            let u5 = build_u5(torus.basis_coords[x], dc, dth, s);
            rep_5bar(&u5)
        });
        let (i5, m5, b5) = negative_eigenvector_basis(torus.n_sites * 20, &hw_5b);
        min_abs = min_abs.min(m5);
        if k == 0 {
            ind_5b = i5;
        }
        bases_5b.push(b5);

        let hw_10 = build_hw_matrix(&torus, 10, 1.0, m_bare, |x, _y, _h, _r, dc, dth| {
            let u5 = build_u5(torus.basis_coords[x], dc, dth, s);
            rep_10(&u5)
        });
        let (i10, m10, b10) = negative_eigenvector_basis(torus.n_sites * 40, &hw_10);
        min_abs = min_abs.min(m10);
        if k == 0 {
            ind_10 = i10;
        }
        bases_10.push(b10);
    }

    let (phi_5b, _) = discrete_luscher_holonomy(&bases_5b);
    let (phi_10, _) = discrete_luscher_holonomy(&bases_10);
    let delta = wrap_pi(phi_10 + phi_5b);

    NonAbelianSu5L2CrossCheck {
        lattice_name: if is_d4 {
            "D_4_L2_full_SU5".to_string()
        } else {
            "Z^4_L2_full_SU5".to_string()
        },
        off_diag_amp: eps_off,
        index_q_5bar: ind_5b,
        index_q_10: ind_10,
        phi_5bar_rad: phi_5b,
        phi_10_rad: phi_10,
        delta_phi_10_plus_5bar_rad: delta,
        min_abs_hw: min_abs,
    }
}

pub fn run_instanton_overlap_audit(smoke: bool) -> InstantonOverlapReport {
    let shifts = [0.37, 0.53, 0.71, 0.89];
    let mut index_rows = Vec::new();
    let mut max_gw = 0.0f64;

    // 1A. Constant-field-strength 't Hooft-toron Q = +1 and Q = -1 across L = 2, 3, 4 on BOTH Z^4 and D_4!
    let toron_sizes: &[i32] = if smoke { &[2, 3] } else { &[2, 3, 4] };
    for &l_side in toron_sizes {
        for &(is_d4, m_bare) in &[(false, 1.4), (true, 1.0)] {
            let torus = GaugeTorus::new(is_d4, l_side);
            for &target_q in &[1i32, -1i32] {
                let n01 = 1i32;
                let n23 = if is_d4 { -target_q } else { target_q };
                let q_geo = compute_u1_clover_q_geo(&torus, n01, n23);
                let hw = build_hw_matrix(&torus, 1, 1.0, m_bare, |x, _y, _h, _r, dc, _dth| {
                    let ph = constant_flux_u1_phase(l_side, torus.basis_coords[x], dc, n01, n23);
                    vec![Complex64::from_polar(1.0, ph)]
                });
                let dim = torus.n_sites * 4;
                let gw_check = l_side <= 3;
                let (ind, rank_p_plus, _n_pos, min_abs, gw_err) =
                    exact_overlap_index_and_gw(dim, 1, &hw, gw_check);
                if gw_err > max_gw {
                    max_gw = gw_err;
                }
                index_rows.push(InstantonIndexRow {
                    background_type: "tHooft_Toron_U1_in_SU5".to_string(),
                    lattice_name: if is_d4 {
                        format!("D_4_L{}", l_side)
                    } else {
                        format!("Z^4_L{}", l_side)
                    },
                    l_side,
                    n_sites: torus.n_sites,
                    matrix_dim: dim,
                    target_q,
                    mass_m0: m_bare,
                    q_geo_clover: q_geo,
                    ind_d_ov: ind,
                    rank_p_plus,
                    min_abs_hw: min_abs,
                    gw_residual_frob: gw_err,
                });
            }
        }
    }

    // 1B. Smooth BPST-like S^4-Hopf SU(2) subset SU(5) Q = +1 and Q = -1 on L = 3, 4 (Z^4 and D_4)!
    // Note: on even L = 4, use the unique-pole stereographic w(p) = sum_mu (1 - cos p_mu) so
    // p = (0,0,0,0) and p = (pi,pi,pi,pi) do not double-wrap into Q = +/-2 on D_4.
    let bpst_sizes: &[i32] = if smoke { &[3] } else { &[3, 4] };
    for &l_side in bpst_sizes {
        let use_pair_w = l_side == 3;
        let d4_m_inst = if l_side == 3 { 1.72 } else { 2.2 };
        for &(is_d4, m_bare, m_inst) in &[(false, 1.4, 2.2), (true, 1.0, d4_m_inst)] {
            let torus = GaugeTorus::new(is_d4, l_side);
            let l_f = l_side as f64;
            for &target_q in &[1i32, -1i32] {
                let flip = if is_d4 { target_q < 0 } else { target_q > 0 };
                let n_vec: Vec<[f64; 5]> = (0..torus.n_sites)
                    .map(|x| {
                        let c = torus.basis_coords[x];
                        let phi = [
                            2.0 * PI * (c[0] as f64) / l_f,
                            2.0 * PI * (c[1] as f64) / l_f,
                            2.0 * PI * (c[2] as f64) / l_f,
                            2.0 * PI * (c[3] as f64) / l_f,
                        ];
                        map_torus_to_s4(phi, m_inst, is_d4 && use_pair_w, flip, shifts)
                    })
                    .collect();
                let q_geo = compute_su2_clover_q_geo(&torus, &n_vec);
                let hw = build_hw_matrix(&torus, 2, 1.0, m_bare, |x, y, _h, _r, _dc, _dth| {
                    s4_hopf_su2_link(n_vec[x], n_vec[y]).to_vec()
                });
                let dim = torus.n_sites * 8;
                let gw_check = l_side <= 3;
                let (ind, rank_p_plus, _n_pos, min_abs, gw_err) =
                    exact_overlap_index_and_gw(dim, 2, &hw, gw_check);
                if gw_err > max_gw {
                    max_gw = gw_err;
                }
                index_rows.push(InstantonIndexRow {
                    background_type: "BPST_S4Hopf_SU2_in_SU5".to_string(),
                    lattice_name: if is_d4 {
                        format!("D_4_L{}", l_side)
                    } else {
                        format!("Z^4_L{}", l_side)
                    },
                    l_side,
                    n_sites: torus.n_sites,
                    matrix_dim: dim,
                    target_q,
                    mass_m0: m_bare,
                    q_geo_clover: q_geo,
                    ind_d_ov: ind,
                    rank_p_plus,
                    min_abs_hw: min_abs,
                    gw_residual_frob: gw_err,
                });
            }
        }
    }

    let all_q_exact = index_rows.iter().all(|r| r.ind_d_ov == r.target_q);

    // 2A. Live Q = +1 SU(5) 10 + 5bar closed-loop Lüscher defect on Toron (L = 2 and L = 3, Z^4 vs D_4)
    let steps_l2 = if smoke { 4 } else { 8 };
    let steps_l3 = if smoke { 4 } else { 6 };
    let z4_l2 = GaugeTorus::new(false, 2);
    let d4_l2 = GaugeTorus::new(true, 2);
    let z4_l3 = GaugeTorus::new(false, 3);
    let d4_l3 = GaugeTorus::new(true, 3);

    let t_z4_l2 = run_toron_q1_loop_on_torus(&z4_l2, 1.4, steps_l2);
    let t_d4_l2 = run_toron_q1_loop_on_torus(&d4_l2, 1.0, steps_l2);
    let t_z4_l3 = run_toron_q1_loop_on_torus(&z4_l3, 1.4, steps_l3);
    let t_d4_l3 = run_toron_q1_loop_on_torus(&d4_l3, 1.0, steps_l3);

    let toron_ratio_l2 = t_d4_l2.abs_delta_phi_rad / t_z4_l2.abs_delta_phi_rad.max(1e-15);
    let toron_ratio_l3 = t_d4_l3.abs_delta_phi_rad / t_z4_l3.abs_delta_phi_rad.max(1e-15);

    let log_a_ratio = (3.0f64 / 2.0f64).ln();
    let z4_exp = (t_z4_l2.abs_delta_phi_rad.max(1e-15) / t_z4_l3.abs_delta_phi_rad.max(1e-15)).ln()
        / log_a_ratio;
    let d4_exp = (t_d4_l2.abs_delta_phi_rad.max(1e-15) / t_d4_l3.abs_delta_phi_rad.max(1e-15)).ln()
        / log_a_ratio;

    // 2B. Live Q = +1 SU(5) 10 + 5bar closed-loop Lüscher defect on Smooth BPST S^4-Hopf (L = 3, Z^4 vs D_4)
    let bpst_steps_l3 = 4;
    let b_z4_l3 = run_bpst_q1_loop_on_torus(&z4_l3, 1.4, 2.2, bpst_steps_l3);
    let b_d4_l3 = run_bpst_q1_loop_on_torus(&d4_l3, 1.0, 1.72, bpst_steps_l3);
    let bpst_ratio_l3 = b_d4_l3.abs_delta_phi_rad / b_z4_l3.abs_delta_phi_rad.max(1e-15);

    // 3. Full non-block-diagonal SU(5) off-diagonal perturbation cross-check at L = 2
    let na_steps = if smoke { 4 } else { 6 };
    let na_z4 = run_nonabelian_su5_l2_crosscheck(false, 1.4, na_steps);
    let na_d4 = run_nonabelian_su5_l2_crosscheck(true, 1.0, na_steps);

    InstantonOverlapReport {
        instanton_index_rows: index_rows,
        all_q_plus_minus_1_exact: all_q_exact,
        max_gw_residual_checked: max_gw,
        toron_luscher_loop_rows: vec![
            t_z4_l2.clone(),
            t_d4_l2.clone(),
            t_z4_l3.clone(),
            t_d4_l3.clone(),
        ],
        bpst_luscher_loop_rows: vec![b_z4_l3.clone(), b_d4_l3.clone()],
        nonabelian_l2_crosschecks: vec![na_z4, na_d4],
        toron_d4_over_z4_defect_ratio_l2: toron_ratio_l2,
        toron_d4_over_z4_defect_ratio_l3: toron_ratio_l3,
        bpst_d4_over_z4_defect_ratio_l3: bpst_ratio_l3,
        toron_z4_scaling_exponent_l2_to_l3: z4_exp,
        toron_d4_scaling_exponent_l2_to_l3: d4_exp,
        d4_suppresses_toron_defect_l2: t_d4_l2.abs_delta_phi_rad < t_z4_l2.abs_delta_phi_rad,
        d4_suppresses_toron_defect_l3: t_d4_l3.abs_delta_phi_rad < t_z4_l3.abs_delta_phi_rad,
        d4_suppresses_bpst_defect_l3: b_d4_l3.abs_delta_phi_rad < b_z4_l3.abs_delta_phi_rad,
    }
}
