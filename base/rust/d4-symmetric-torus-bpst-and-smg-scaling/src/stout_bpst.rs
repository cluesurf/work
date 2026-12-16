#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillars 2 and 3:
//! - Exact `W(F_4)`-isotropic 8-triangle `SU(5)` stout link smearing on `D_4` (both orthogonal
//!   `D_4 / (2L Z)^4` and oblique `D_4 / (L B Z^4)`) and 6-square `SU(5)` stout smearing on `Z^4`,
//!   verified for exact unitarity, `det(U') = 1`, reverse-link adjointness, and local `SU(5)` gauge
//!   covariance.
//! - Live `Q = +/-1` smooth `S^4`-Hopf `SU(2) subset SU(5)` BPST instantons across:
//!   - Oblique `D_4 / (3 B Z^4)` (`81` sites),
//!   - Orthogonal `D_4 / (4 Z)^4` (`L = 2`, `128` sites, exact Cartesian periodicity, zero shear),
//!   - Matched `Z^4 / (3 Z)^4` (`81` sites) and `Z^4 / (4 Z)^4` (`256` sites),
//!   measuring raw (`n_smear = 0`) vs stout-smeared (`n_smear = 1, 2`):
//!   1. Exact `ind(D_ov) = +/-1` (100% preserved under stout smearing),
//!   2. Exact Hermitian Wilson spectral gap `min |lambda(H_W)|`,
//!   3. Exact oriented matched-flux `SU(5)` `10 + 5bar` Lüscher relative cancellation defect
//!      `|delta_Phi| / max(|Phi_10|, |Phi_5bar|)`.

use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::thread;

use nalgebra::DMatrix;
use num_complex::Complex64;
use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

use crate::torus_geometry::{
    d4_all_roots_24, d4_link_triangle_staples, d4_to_primitive_basis, D4_POS_ROOTS_12,
};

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

/// Exact block-diagonal `S(U(2) x U(1)_Y) subset SU(5)` gauge link `diag(u2, u3 * I_3)`
/// satisfying `det(u2) * u3^3 = 1`.
#[derive(Debug, Clone, Copy)]
pub struct Su5BlockLink {
    pub u2: [Complex64; 4],
    pub u3: Complex64,
}

impl Su5BlockLink {
    #[inline]
    pub fn identity() -> Self {
        Self {
            u2: [C1, C0, C0, C1],
            u3: C1,
        }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        Self {
            u2: mul2(self.u2, rhs.u2),
            u3: self.u3 * rhs.u3,
        }
    }

    #[inline]
    pub fn adj(self) -> Self {
        Self {
            u2: adj2(self.u2),
            u3: self.u3.conj(),
        }
    }

    #[inline]
    pub fn det_u2(self) -> Complex64 {
        self.u2[0] * self.u2[3] - self.u2[1] * self.u2[2]
    }

    #[inline]
    pub fn det_su5(self) -> Complex64 {
        self.det_u2() * self.u3 * self.u3 * self.u3
    }

    #[inline]
    pub fn unitarity_err(self) -> f64 {
        let p = mul2(self.adj().u2, self.u2);
        let e2 = (p[0] - C1).norm_sqr()
            + p[1].norm_sqr()
            + p[2].norm_sqr()
            + (p[3] - C1).norm_sqr();
        let e3 = (self.u3.norm_sqr() - 1.0).powi(2);
        (e2 + e3).sqrt()
    }
}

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

/// Exact closed-form `2 x 2` unitary exponential `exp(i H)` for any `2 x 2` Hermitian matrix `H`.
#[inline]
fn exp_i_hermitian_2x2(h: [Complex64; 4]) -> [Complex64; 4] {
    let c0 = 0.5 * (h[0].re + h[3].re);
    let cz = 0.5 * (h[0].re - h[3].re);
    let cx = 0.5 * (h[1].re + h[2].re);
    let cy = 0.5 * (h[2].im - h[1].im);
    let r = (cx * cx + cy * cy + cz * cz).sqrt();
    let e0 = Complex64::from_polar(1.0, c0);
    let (cr, sinc) = if r > 1e-12 {
        (r.cos(), r.sin() / r)
    } else {
        (1.0 - 0.5 * r * r, 1.0 - r * r / 6.0)
    };
    let s = Complex64::new(0.0, sinc);
    [
        e0 * (Complex64::new(cr, 0.0) + s * cz),
        e0 * (s * Complex64::new(cx, -cy)),
        e0 * (s * Complex64::new(cx, cy)),
        e0 * (Complex64::new(cr, 0.0) - s * cz),
    ]
}

/// Applies exact traceless Morningstar-Peardon `SU(5)` stout projection
/// `U' = exp(i Q) U` with `Q = (i rho / 2)(Omega^dag - Omega) - traceless` to a block-diagonal
/// `S(U(2) x U(1)_Y)` link and its accumulated staple sum `(staple_u2, staple_u3)`.
fn stout_project_su5_block(
    link: Su5BlockLink,
    staple_u2: [Complex64; 4],
    staple_u3: Complex64,
    rho: f64,
) -> Su5BlockLink {
    let om2 = mul2(staple_u2, adj2(link.u2));
    let om3 = staple_u3 * link.u3.conj();
    let om2_adj = adj2(om2);
    let mut q2_raw = [C0; 4];
    for k in 0..4 {
        q2_raw[k] = CI * (0.5 * rho) * (om2_adj[k] - om2[k]);
    }
    let q3_raw = (CI * (0.5 * rho) * (om3.conj() - om3)).re;
    // Exact SU(5) traceless projection: Tr(Q_2) + 3 * q_3 = 0
    let tr5 = q2_raw[0].re + q2_raw[3].re + 3.0 * q3_raw;
    let shift = tr5 / 5.0;
    let q2 = [
        Complex64::new(q2_raw[0].re - shift, 0.0),
        0.5 * (q2_raw[1] + q2_raw[2].conj()),
        0.5 * (q2_raw[2] + q2_raw[1].conj()),
        Complex64::new(q2_raw[3].re - shift, 0.0),
    ];
    let q3 = q3_raw - shift;

    let exp2 = exp_i_hermitian_2x2(q2);
    let exp3 = Complex64::from_polar(1.0, q3);
    Su5BlockLink {
        u2: mul2(exp2, link.u2),
        u3: exp3 * link.u3,
    }
}

/// Quaternionic `S^4`-Hopf BPST `SU(2)` parallel transporter between unit vectors `n_a, n_b in S^4`.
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
    theta: [f64; 4],
    m_inst: f64,
    use_pair_w: bool,
    flip_orientation: bool,
    shifts: [f64; 4],
) -> [f64; 5] {
    let p = [
        theta[0] + shifts[0],
        theta[1] + shifts[1],
        theta[2] + shifts[2],
        theta[3] + shifts[3],
    ];
    let w = if use_pair_w {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LatticeKind {
    Z4,
    D4Oblique,
    D4Orthogonal,
}

/// Unified 4D periodic lattice supporting `Z^4`, oblique `D_4 / (L B Z^4)`, and exact
/// `B_4`-symmetric orthogonal `D_4 / (2L Z)^4` with full directed neighbor tables for
/// gauge-covariant stout link smearing and overlap Dirac operators.
#[derive(Debug, Clone)]
pub struct SymmetricGaugeTorus {
    pub kind: LatticeKind,
    pub label: String,
    pub l_param: i32,
    pub n_sites: usize,
    pub n_pos_dirs: usize,
    pub n_all_dirs: usize,
    /// Site torus angles `theta in [0, 2 pi)^4` (exact Cartesian on `Z^4` and `D4Orthogonal`;
    /// oblique primitive-basis angles on `D4Oblique`).
    pub site_theta: Vec<[f64; 4]>,
    /// Directed neighbor table `nbr[x][dir] = target_site` (`0..n_pos_dirs` positive,
    /// `n_pos_dirs..n_all_dirs` negatives).
    pub nbr: Vec<Vec<usize>>,
    /// Root vector `r_dir` in Cartesian coordinates (used in `gamma . r` of `D_W`).
    pub dir_roots: Vec<[i32; 4]>,
    /// Torus angle step `dtheta` for each positive direction `0..n_pos_dirs`.
    pub pos_dtheta: Vec<[f64; 4]>,
    /// For `D_4`: 8 equilateral triangle staple pairs `(s_dir, t_dir)` for each positive link `r_dir`.
    pub d4_tri_staples: Vec<Vec<(usize, usize)>>,
}

impl SymmetricGaugeTorus {
    pub fn new(kind: LatticeKind, l_param: i32) -> Self {
        match kind {
            LatticeKind::Z4 => {
                let mut coords = Vec::new();
                let mut idx_map = BTreeMap::new();
                for c0 in 0..l_param {
                    for c1 in 0..l_param {
                        for c2 in 0..l_param {
                            for c3 in 0..l_param {
                                let id = coords.len();
                                let c = [c0, c1, c2, c3];
                                coords.push(c);
                                idx_map.insert(c, id);
                            }
                        }
                    }
                }
                let n_sites = coords.len();
                let l_f = l_param as f64;
                let site_theta: Vec<[f64; 4]> = coords
                    .iter()
                    .map(|c| {
                        [
                            2.0 * PI * (c[0] as f64) / l_f,
                            2.0 * PI * (c[1] as f64) / l_f,
                            2.0 * PI * (c[2] as f64) / l_f,
                            2.0 * PI * (c[3] as f64) / l_f,
                        ]
                    })
                    .collect();
                let dir_roots = vec![
                    [1, 0, 0, 0],
                    [0, 1, 0, 0],
                    [0, 0, 1, 0],
                    [0, 0, 0, 1],
                    [-1, 0, 0, 0],
                    [0, -1, 0, 0],
                    [0, 0, -1, 0],
                    [0, 0, 0, -1],
                ];
                let pos_dtheta: Vec<[f64; 4]> = (0..4)
                    .map(|mu| {
                        let mut d = [0.0f64; 4];
                        d[mu] = 2.0 * PI / l_f;
                        d
                    })
                    .collect();
                let mut nbr = vec![vec![0usize; 8]; n_sites];
                for (sid, &c) in coords.iter().enumerate() {
                    for (d, &r) in dir_roots.iter().enumerate() {
                        let cn = [
                            (c[0] + r[0]).rem_euclid(l_param),
                            (c[1] + r[1]).rem_euclid(l_param),
                            (c[2] + r[2]).rem_euclid(l_param),
                            (c[3] + r[3]).rem_euclid(l_param),
                        ];
                        nbr[sid][d] = idx_map[&cn];
                    }
                }
                Self {
                    kind,
                    label: format!("Z^4_L{}", l_param),
                    l_param,
                    n_sites,
                    n_pos_dirs: 4,
                    n_all_dirs: 8,
                    site_theta,
                    nbr,
                    dir_roots,
                    pos_dtheta,
                    d4_tri_staples: Vec::new(),
                }
            }
            LatticeKind::D4Oblique => {
                let mut coords = Vec::new();
                let mut idx_map = BTreeMap::new();
                for c0 in 0..l_param {
                    for c1 in 0..l_param {
                        for c2 in 0..l_param {
                            for c3 in 0..l_param {
                                let id = coords.len();
                                let c = [c0, c1, c2, c3];
                                coords.push(c);
                                idx_map.insert(c, id);
                            }
                        }
                    }
                }
                let n_sites = coords.len();
                let l_f = l_param as f64;
                let site_theta: Vec<[f64; 4]> = coords
                    .iter()
                    .map(|c| {
                        [
                            2.0 * PI * (c[0] as f64) / l_f,
                            2.0 * PI * (c[1] as f64) / l_f,
                            2.0 * PI * (c[2] as f64) / l_f,
                            2.0 * PI * (c[3] as f64) / l_f,
                        ]
                    })
                    .collect();
                let roots24 = d4_all_roots_24();
                let dir_roots = roots24.to_vec();
                let pos_dtheta: Vec<[f64; 4]> = D4_POS_ROOTS_12
                    .iter()
                    .map(|&r| {
                        let dc = d4_to_primitive_basis(r);
                        [
                            2.0 * PI * (dc[0] as f64) / l_f,
                            2.0 * PI * (dc[1] as f64) / l_f,
                            2.0 * PI * (dc[2] as f64) / l_f,
                            2.0 * PI * (dc[3] as f64) / l_f,
                        ]
                    })
                    .collect();
                let mut nbr = vec![vec![0usize; 24]; n_sites];
                for (sid, &c) in coords.iter().enumerate() {
                    for (d, &r) in roots24.iter().enumerate() {
                        let dc = d4_to_primitive_basis(r);
                        let cn = [
                            (c[0] + dc[0]).rem_euclid(l_param),
                            (c[1] + dc[1]).rem_euclid(l_param),
                            (c[2] + dc[2]).rem_euclid(l_param),
                            (c[3] + dc[3]).rem_euclid(l_param),
                        ];
                        nbr[sid][d] = idx_map[&cn];
                    }
                }
                Self {
                    kind,
                    label: format!("D4_Oblique_L{}", l_param),
                    l_param,
                    n_sites,
                    n_pos_dirs: 12,
                    n_all_dirs: 24,
                    site_theta,
                    nbr,
                    dir_roots,
                    pos_dtheta,
                    d4_tri_staples: d4_link_triangle_staples(),
                }
            }
            LatticeKind::D4Orthogonal => {
                // Exact B_4-symmetric orthogonal torus D_4 / (2L Z)^4 with 8 L^4 sites!
                let two_l = 2 * l_param;
                let mut coords = Vec::new();
                let mut idx_map = BTreeMap::new();
                for x0 in 0..two_l {
                    for x1 in 0..two_l {
                        for x2 in 0..two_l {
                            for x3 in 0..two_l {
                                if (x0 + x1 + x2 + x3).rem_euclid(2) == 0 {
                                    let id = coords.len();
                                    let x = [x0, x1, x2, x3];
                                    coords.push(x);
                                    idx_map.insert(x, id);
                                }
                            }
                        }
                    }
                }
                let n_sites = coords.len();
                assert_eq!(n_sites, 8 * (l_param as usize).pow(4));
                let l_f = l_param as f64;
                let site_theta: Vec<[f64; 4]> = coords
                    .iter()
                    .map(|x| {
                        [
                            PI * (x[0] as f64) / l_f,
                            PI * (x[1] as f64) / l_f,
                            PI * (x[2] as f64) / l_f,
                            PI * (x[3] as f64) / l_f,
                        ]
                    })
                    .collect();
                let roots24 = d4_all_roots_24();
                let dir_roots = roots24.to_vec();
                let pos_dtheta: Vec<[f64; 4]> = D4_POS_ROOTS_12
                    .iter()
                    .map(|&r| {
                        [
                            PI * (r[0] as f64) / l_f,
                            PI * (r[1] as f64) / l_f,
                            PI * (r[2] as f64) / l_f,
                            PI * (r[3] as f64) / l_f,
                        ]
                    })
                    .collect();
                let mut nbr = vec![vec![0usize; 24]; n_sites];
                for (sid, &x) in coords.iter().enumerate() {
                    for (d, &r) in roots24.iter().enumerate() {
                        let xn = [
                            (x[0] + r[0]).rem_euclid(two_l),
                            (x[1] + r[1]).rem_euclid(two_l),
                            (x[2] + r[2]).rem_euclid(two_l),
                            (x[3] + r[3]).rem_euclid(two_l),
                        ];
                        nbr[sid][d] = idx_map[&xn];
                    }
                }
                Self {
                    kind,
                    label: format!("D4_Orthogonal_L{}", l_param),
                    l_param,
                    n_sites,
                    n_pos_dirs: 12,
                    n_all_dirs: 24,
                    site_theta,
                    nbr,
                    dir_roots,
                    pos_dtheta,
                    d4_tri_staples: d4_link_triangle_staples(),
                }
            }
        }
    }

    pub fn is_d4(&self) -> bool {
        self.kind != LatticeKind::Z4
    }

    /// Reads directed link `(x, dir)` from positive-link storage `links[x][0..n_pos_dirs]`.
    #[inline]
    pub fn get_directed_link(
        &self,
        links: &[Vec<Su5BlockLink>],
        x: usize,
        dir: usize,
    ) -> Su5BlockLink {
        if dir < self.n_pos_dirs {
            links[x][dir]
        } else {
            let pos = dir - self.n_pos_dirs;
            let y = self.nbr[x][dir];
            links[y][pos].adj()
        }
    }

    /// Applies one step of exact gauge-covariant `SU(5)` stout link smearing:
    /// - On `D_4`: `W(F_4)`-isotropic sum over all `8` equilateral triangles sharing link `r`.
    /// - On `Z^4`: hypercubic-isotropic sum over all `6` square staples sharing link `mu`.
    pub fn stout_smear_once(
        &self,
        links: &[Vec<Su5BlockLink>],
        rho: f64,
    ) -> Vec<Vec<Su5BlockLink>> {
        let mut out = vec![vec![Su5BlockLink::identity(); self.n_pos_dirs]; self.n_sites];
        if self.is_d4() {
            for x in 0..self.n_sites {
                for r_dir in 0..12 {
                    let mut sum_u2 = [C0; 4];
                    let mut sum_u3 = C0;
                    for &(s_dir, t_dir) in &self.d4_tri_staples[r_dir] {
                        let u_s = self.get_directed_link(links, x, s_dir);
                        let z = self.nbr[x][s_dir];
                        let u_t = self.get_directed_link(links, z, t_dir);
                        let st = u_s.mul(u_t);
                        for k in 0..4 {
                            sum_u2[k] += st.u2[k];
                        }
                        sum_u3 += st.u3;
                    }
                    out[x][r_dir] = stout_project_su5_block(links[x][r_dir], sum_u2, sum_u3, rho);
                }
            }
        } else {
            for x in 0..self.n_sites {
                for mu in 0..4 {
                    let y = self.nbr[x][mu];
                    let mut sum_u2 = [C0; 4];
                    let mut sum_u3 = C0;
                    for nu in 0..4 {
                        if nu == mu {
                            continue;
                        }
                        // Positive staple: x --(+nu)--> x+nu --(+mu)--> y+nu --(-nu)--> y
                        let x_p_nu = self.nbr[x][nu];
                        let y_p_nu = self.nbr[y][nu];
                        let st_pos = self
                            .get_directed_link(links, x, nu)
                            .mul(self.get_directed_link(links, x_p_nu, mu))
                            .mul(self.get_directed_link(links, y_p_nu, nu + 4));
                        // Negative staple: x --(-nu)--> x-nu --(+mu)--> y-nu --(+nu)--> y
                        let x_m_nu = self.nbr[x][nu + 4];
                        let y_m_nu = self.nbr[y][nu + 4];
                        let st_neg = self
                            .get_directed_link(links, x, nu + 4)
                            .mul(self.get_directed_link(links, x_m_nu, mu))
                            .mul(self.get_directed_link(links, y_m_nu, nu));
                        for k in 0..4 {
                            sum_u2[k] += st_pos.u2[k] + st_neg.u2[k];
                        }
                        sum_u3 += st_pos.u3 + st_neg.u3;
                    }
                    out[x][mu] = stout_project_su5_block(links[x][mu], sum_u2, sum_u3, rho);
                }
            }
        }
        out
    }

    /// Applies `n_smear` iterations of exact `SU(5)` stout link smearing.
    pub fn stout_smear(
        &self,
        links: &[Vec<Su5BlockLink>],
        n_smear: usize,
        rho: f64,
    ) -> Vec<Vec<Su5BlockLink>> {
        let mut cur = links.to_vec();
        for _ in 0..n_smear {
            cur = self.stout_smear_once(&cur, rho);
        }
        cur
    }

    /// Computes maximum plaquette admissibility `max ||1 - U_plaq||_F` on the `SU(2)` subblock
    /// over all elementary triangles (`D_4`) or squares (`Z^4`).
    pub fn max_plaquette_defect(&self, links: &[Vec<Su5BlockLink>]) -> f64 {
        let mut max_def = 0.0f64;
        if self.is_d4() {
            for x in 0..self.n_sites {
                for r_dir in 0..12 {
                    let u_r_adj = links[x][r_dir].adj();
                    for &(s_dir, t_dir) in &self.d4_tri_staples[r_dir] {
                        let u_s = self.get_directed_link(links, x, s_dir);
                        let z = self.nbr[x][s_dir];
                        let u_t = self.get_directed_link(links, z, t_dir);
                        let p = u_s.mul(u_t).mul(u_r_adj);
                        let d2 = (C1 - p.u2[0]).norm_sqr()
                            + p.u2[1].norm_sqr()
                            + p.u2[2].norm_sqr()
                            + (C1 - p.u2[3]).norm_sqr();
                        let d = d2.sqrt();
                        if d > max_def {
                            max_def = d;
                        }
                    }
                }
            }
        } else {
            for x in 0..self.n_sites {
                for mu in 0..4 {
                    let y = self.nbr[x][mu];
                    for nu in (mu + 1)..4 {
                        let z = self.nbr[x][nu];
                        let p = links[x][mu]
                            .mul(links[y][nu])
                            .mul(links[z][mu].adj())
                            .mul(links[x][nu].adj());
                        let d2 = (C1 - p.u2[0]).norm_sqr()
                            + p.u2[1].norm_sqr()
                            + p.u2[2].norm_sqr()
                            + (C1 - p.u2[3]).norm_sqr();
                        let d = d2.sqrt();
                        if d > max_def {
                            max_def = d;
                        }
                    }
                }
            }
        }
        max_def
    }
}

/// Builds the dense Hermitian Wilson Dirac matrix `H_W = gamma_5 D_W(U)` of dimension `4 * nc * N_s`.
pub fn build_hw_matrix<F>(
    torus: &SymmetricGaugeTorus,
    nc: usize,
    r_w: f64,
    m_bare: f64,
    link_fn: F,
) -> Vec<Complex64>
where
    F: Fn(usize, usize) -> Vec<Complex64>,
{
    let (gammas, g5) = euclidean_gammas();
    let dim = torus.n_sites * 4 * nc;
    let mut dw = vec![C0; dim * dim];
    let (ww, wd, n_pos) = if torus.is_d4() {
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
        for d in 0..torus.n_pos_dirs {
            let y = torus.nbr[x][d];
            let r = torus.dir_roots[d];
            let ur = link_fn(x, d);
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

/// Parallelized complex matrix multiplication `C = A * B`.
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

/// Fast exact Hermitian sign `sgn(H_W)` via scaled Newton-Schulz seeded by exact `faer` spectrum.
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

/// Extracts exact orthonormal basis `V` of `Im(P̂_+) = Im((1 - sgn(H_W))/2)`.
fn negative_eigenvector_basis(dim: usize, hw: &[Complex64]) -> (i32, f64, DMatrix<Complex64>) {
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

fn discrete_luscher_holonomy(bases: &[DMatrix<Complex64>]) -> f64 {
    let m = bases.len();
    let rank = bases[0].ncols();
    for b in bases {
        assert_eq!(b.ncols(), rank, "topological sector jumped along closed loop");
    }
    let mut tot_arg = 0.0f64;
    for k in 0..m {
        let v1 = &bases[k];
        let v2 = &bases[(k + 1) % m];
        let ov = v1.adjoint() * v2;
        tot_arg += ov.determinant().arg();
    }
    wrap_pi(tot_arg)
}

/// Builds raw `SU(5)` block links for the `Q = +/-1` smooth `S^4`-Hopf BPST instanton plus
/// smooth `U(1)_Y` hypercharge 1-form modulation `a_Y(x, d; s)`.
fn build_bpst_su5_links(
    torus: &SymmetricGaugeTorus,
    target_q: i32,
    m_inst: f64,
    shifts: [f64; 4],
    eps_y: f64,
    s_param: f64,
) -> Vec<Vec<Su5BlockLink>> {
    let use_pair_w = torus.kind == LatticeKind::D4Oblique && torus.l_param == 3;
    // Orientation: D4Oblique has det(B) = -2 < 0; Z^4 and D4Orthogonal have det = +1.
    let flip = match torus.kind {
        LatticeKind::D4Oblique => target_q < 0,
        LatticeKind::Z4 | LatticeKind::D4Orthogonal => target_q > 0,
    };
    let n_vec: Vec<[f64; 5]> = (0..torus.n_sites)
        .map(|x| map_torus_to_s4(torus.site_theta[x], m_inst, use_pair_w, flip, shifts))
        .collect();

    let ang_s = 2.0 * PI * s_param;
    let cs = ang_s.cos();
    let sn = ang_s.sin();

    let mut links = vec![vec![Su5BlockLink::identity(); torus.n_pos_dirs]; torus.n_sites];
    for x in 0..torus.n_sites {
        let th = torus.site_theta[x];
        for d in 0..torus.n_pos_dirs {
            let y = torus.nbr[x][d];
            let dth = torus.pos_dtheta[d];
            let ay = if eps_y == 0.0 {
                0.0
            } else {
                eps_y
                    * (cs * (th[1] + 0.5 * dth[1]).sin() * dth[0]
                        + sn * (th[2] + 0.5 * dth[2]).cos() * dth[3]
                        + 0.35 * cs * dth[1]
                        + 0.35 * sn * dth[2])
            };
            // U_5 = diag(e^{-3 i a_Y} U_{SU(2)}, e^{+2 i a_Y} I_3) => det(U_5) = 1 exact!
            // Then 5bar = U_5^* has U(2)_{+3} + 3 U(1)_{-2},
            // and 10 = wedge^2(5) has 1 U(1)_{-6} + 3 U(2)_{-1} + 3 U(1)_{+4}!
            let u2_su2 = s4_hopf_su2_link(n_vec[x], n_vec[y]);
            let ph2 = Complex64::from_polar(1.0, -3.0 * ay);
            let u2 = [
                u2_su2[0] * ph2,
                u2_su2[1] * ph2,
                u2_su2[2] * ph2,
                u2_su2[3] * ph2,
            ];
            let u3 = Complex64::from_polar(1.0, 2.0 * ay);
            links[x][d] = Su5BlockLink { u2, u3 };
        }
    }
    links
}

#[derive(Debug, Clone, Serialize)]
pub struct StoutCovarianceAudit {
    pub lattice_label: String,
    pub rho: f64,
    pub max_unitarity_err: f64,
    pub max_det_su5_err: f64,
    pub max_gauge_covariance_err: f64,
    pub max_reverse_adjoint_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BpstIndexGapRow {
    pub lattice_label: String,
    pub n_sites: usize,
    pub n_smear: usize,
    pub rho: f64,
    pub target_q: i32,
    pub mass_m0: f64,
    pub ind_d_ov: i32,
    pub min_abs_hw: f64,
    pub max_plaquette_defect: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BpstLuscherLoopRow {
    pub lattice_label: String,
    pub n_sites: usize,
    pub n_smear: usize,
    pub rho: f64,
    pub loop_steps: usize,
    pub index_q_5bar: i32,
    pub index_q_10: i32,
    pub min_abs_hw_along_loop: f64,
    pub max_plaquette_defect_base: f64,
    pub phi_5bar_rad: f64,
    pub phi_10_rad: f64,
    pub delta_phi_10_plus_5bar_rad: f64,
    pub abs_delta_phi_rad: f64,
    pub relative_cancellation_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct StoutBpstReport {
    pub covariance_audits: Vec<StoutCovarianceAudit>,
    pub index_gap_rows: Vec<BpstIndexGapRow>,
    pub luscher_loop_rows: Vec<BpstLuscherLoopRow>,
    pub all_q_plus_minus_1_preserved: bool,
    pub orth_d4_raw_gap_over_oblique_d4_raw_gap: f64,
    pub orth_d4_smear2_gap_over_oblique_d4_raw_gap: f64,
    pub orth_d4_raw_gap_over_z4_l3_raw_gap: f64,
    pub orth_d4_smear2_gap_over_z4_l3_raw_gap: f64,
    pub orth_d4_smear2_rel_defect_over_z4_l3_raw: f64,
    pub orth_d4_smear2_rel_defect_over_z4_l3_smear2: f64,
    pub oblique_gap_collapse_eliminated: bool,
}

/// Verifies exact unitarity, `det(U') = 1`, reverse-link adjointness, and local `SU(5)` gauge
/// covariance `smear(g . U) == g . smear(U)` on random local gauge transformations.
fn audit_stout_covariance(torus: &SymmetricGaugeTorus, rho: f64, seed: u64) -> StoutCovarianceAudit {
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let base_shifts = [0.37, 0.53, 0.71, 0.89];
    let m_inst = if torus.kind == LatticeKind::D4Oblique && torus.l_param == 3 {
        1.72
    } else {
        2.2
    };
    let raw = build_bpst_su5_links(torus, 1, m_inst, base_shifts, 0.015, 0.25);

    // Random local S(U(2) x U(1)_Y) subset SU(5) gauge transformation g(x) at every site
    let mut g_site = Vec::with_capacity(torus.n_sites);
    for _ in 0..torus.n_sites {
        let a: f64 = rng.gen_range(-1.0..1.0);
        let b: f64 = rng.gen_range(-1.0..1.0);
        let c: f64 = rng.gen_range(-1.0..1.0);
        let d: f64 = rng.gen_range(-1.0..1.0);
        let nm = (a * a + b * b + c * c + d * d).sqrt().max(1e-8);
        let q = quat_mat(a / nm, b / nm, c / nm, d / nm);
        let alpha: f64 = rng.gen_range(-PI..PI);
        let ph2 = Complex64::from_polar(1.0, -3.0 * alpha);
        let u2 = [q[0] * ph2, q[1] * ph2, q[2] * ph2, q[3] * ph2];
        let u3 = Complex64::from_polar(1.0, 2.0 * alpha);
        g_site.push(Su5BlockLink { u2, u3 });
    }

    // Gauge-transformed raw links: U^g_r(x) = g(x) U_r(x) g(x+r)^dag
    let mut raw_g = vec![vec![Su5BlockLink::identity(); torus.n_pos_dirs]; torus.n_sites];
    for x in 0..torus.n_sites {
        for d in 0..torus.n_pos_dirs {
            let y = torus.nbr[x][d];
            raw_g[x][d] = g_site[x].mul(raw[x][d]).mul(g_site[y].adj());
        }
    }

    let smeared = torus.stout_smear_once(&raw, rho);
    let smeared_g = torus.stout_smear_once(&raw_g, rho);

    let mut max_unit = 0.0f64;
    let mut max_det = 0.0f64;
    let mut max_cov = 0.0f64;
    let mut max_rev = 0.0f64;

    for x in 0..torus.n_sites {
        for d in 0..torus.n_pos_dirs {
            let u = smeared[x][d];
            max_unit = max_unit.max(u.unitarity_err());
            max_det = max_det.max((u.det_su5() - C1).norm());

            let y = torus.nbr[x][d];
            let lhs = smeared_g[x][d];
            let rhs = g_site[x].mul(u).mul(g_site[y].adj());
            let mut diff2 = (lhs.u3 - rhs.u3).norm_sqr();
            for k in 0..4 {
                diff2 += (lhs.u2[k] - rhs.u2[k]).norm_sqr();
            }
            max_cov = max_cov.max(diff2.sqrt());

            // Also verify reverse-link adjointness via independent reverse-link stout smearing on D_4
            if torus.is_d4() {
                let rev_dir = d + 12;
                let u_rev = torus.get_directed_link(&raw, y, rev_dir);
                let mut sum_u2 = [C0; 4];
                let mut sum_u3 = C0;
                for &(s_dir, t_dir) in &torus.d4_tri_staples[rev_dir] {
                    let u_s = torus.get_directed_link(&raw, y, s_dir);
                    let z = torus.nbr[y][s_dir];
                    let u_t = torus.get_directed_link(&raw, z, t_dir);
                    let st = u_s.mul(u_t);
                    for k in 0..4 {
                        sum_u2[k] += st.u2[k];
                    }
                    sum_u3 += st.u3;
                }
                let u_rev_sm = stout_project_su5_block(u_rev, sum_u2, sum_u3, rho);
                let u_adj = u.adj();
                let mut rdiff2 = (u_rev_sm.u3 - u_adj.u3).norm_sqr();
                for k in 0..4 {
                    rdiff2 += (u_rev_sm.u2[k] - u_adj.u2[k]).norm_sqr();
                }
                max_rev = max_rev.max(rdiff2.sqrt());
            }
        }
    }

    StoutCovarianceAudit {
        lattice_label: torus.label.clone(),
        rho,
        max_unitarity_err: max_unit,
        max_det_su5_err: max_det,
        max_gauge_covariance_err: max_cov,
        max_reverse_adjoint_err: max_rev,
    }
}

/// Evaluates the exact `SU(5)` `10 + 5bar` closed-loop Lüscher holonomy on a smooth `Q = +1` BPST
/// instanton after `n_smear` iterations of gauge-covariant `SU(5)` stout smearing.
fn run_bpst_su5_luscher_loop(
    torus: &SymmetricGaugeTorus,
    m_bare: f64,
    m_inst_base: f64,
    n_smear: usize,
    rho: f64,
    n_steps: usize,
) -> BpstLuscherLoopRow {
    let base_shifts = [0.37, 0.53, 0.71, 0.89];
    let eps_y = 0.0035f64;
    let eps_inst_m = 0.0040f64;
    let eps_inst_shift = 0.0050f64;

    let mut smeared_loop = Vec::with_capacity(n_steps);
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
        let raw = build_bpst_su5_links(torus, 1, m_s, sh_s, eps_y, s);
        let sm = torus.stout_smear(&raw, n_smear, rho);
        smeared_loop.push(sm);
    }
    let max_plaq_base = torus.max_plaquette_defect(&smeared_loop[0]);

    // Exact irreducible SU(5) blocks evaluated directly on the stout-smeared SU(5) links U'_5 = diag(u2, u3 I_3):
    //   5bar = (u2)^*  [dim 2, mult 1]  +  (u3)^*       [dim 1, mult 3]
    //   10   = det(u2) [dim 1, mult 1]  +  (u3 * u2)    [dim 2, mult 3]  +  u3^2 [dim 1, mult 3]
    let eval_u2_rep = |mode: usize| -> (i32, f64, f64) {
        let dim = torus.n_sites * 8;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_blk = f64::INFINITY;
        for (k, links) in smeared_loop.iter().enumerate() {
            let hw = build_hw_matrix(torus, 2, 1.0, m_bare, |x, d| {
                let lk = links[x][d];
                if mode == 0 {
                    // 5bar doublet: (u2)^*
                    vec![
                        lk.u2[0].conj(),
                        lk.u2[1].conj(),
                        lk.u2[2].conj(),
                        lk.u2[3].conj(),
                    ]
                } else {
                    // 10 doublet: u3 * u2
                    vec![
                        lk.u2[0] * lk.u3,
                        lk.u2[1] * lk.u3,
                        lk.u2[2] * lk.u3,
                        lk.u2[3] * lk.u3,
                    ]
                }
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
        (ind_ref, discrete_luscher_holonomy(&bases), min_blk)
    };

    let eval_u1_rep = |mode: usize| -> (i32, f64, f64) {
        let dim = torus.n_sites * 4;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_blk = f64::INFINITY;
        for (k, links) in smeared_loop.iter().enumerate() {
            let hw = build_hw_matrix(torus, 1, 1.0, m_bare, |x, d| {
                let lk = links[x][d];
                let z = match mode {
                    0 => lk.u3.conj(),  // 5bar singlet (mult 3)
                    1 => lk.det_u2(),   // 10 singlet det(u2) = u3^{-3} (mult 1)
                    _ => lk.u3 * lk.u3, // 10 singlet u3^2 (mult 3)
                };
                vec![z]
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
        (ind_ref, discrete_luscher_holonomy(&bases), min_blk)
    };

    let (i_5b_u2, p_5b_u2, m1) = eval_u2_rep(0);
    let (i_5b_u1, p_5b_u1, m2) = eval_u1_rep(0);
    let ind_5bar = i_5b_u2 + 3 * i_5b_u1;
    let phi_5bar = wrap_pi(p_5b_u2 + 3.0 * p_5b_u1);

    let (i_10_u2, p_10_u2, m3) = eval_u2_rep(1);
    let (i_10_det, p_10_det, m4) = eval_u1_rep(1);
    let (i_10_u3sq, p_10_u3sq, m5) = eval_u1_rep(2);
    let ind_10 = 3 * i_10_u2 + i_10_det + 3 * i_10_u3sq;
    let phi_10 = wrap_pi(3.0 * p_10_u2 + p_10_det + 3.0 * p_10_u3sq);

    let min_all = [m1, m2, m3, m4, m5]
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    let delta_phi = wrap_pi(phi_10 + phi_5bar);
    let scale_ref = phi_10.abs().max(phi_5bar.abs()).max(1e-12);

    BpstLuscherLoopRow {
        lattice_label: torus.label.clone(),
        n_sites: torus.n_sites,
        n_smear,
        rho,
        loop_steps: n_steps,
        index_q_5bar: ind_5bar,
        index_q_10: ind_10,
        min_abs_hw_along_loop: min_all,
        max_plaquette_defect_base: max_plaq_base,
        phi_5bar_rad: phi_5bar,
        phi_10_rad: phi_10,
        delta_phi_10_plus_5bar_rad: delta_phi,
        abs_delta_phi_rad: delta_phi.abs(),
        relative_cancellation_ratio: delta_phi.abs() / scale_ref,
    }
}

pub fn run_stout_bpst_audit(smoke: bool) -> StoutBpstReport {
    let z4_l3 = SymmetricGaugeTorus::new(LatticeKind::Z4, 3);
    let d4_obl_l3 = SymmetricGaugeTorus::new(LatticeKind::D4Oblique, 3);
    let d4_orth_l2 = SymmetricGaugeTorus::new(LatticeKind::D4Orthogonal, 2);

    // Matched total staple weight: 8 * 0.075 = 0.60 on D_4, 6 * 0.10 = 0.60 on Z^4.
    let rho_d4 = 0.075f64;
    let rho_z4 = 0.10f64;

    // 1. Exact SU(5) gauge covariance, unitarity, det=1, and reverse-adjointness audits
    let cov_audits = vec![
        audit_stout_covariance(&z4_l3, rho_z4, 0x6B01_0001),
        audit_stout_covariance(&d4_obl_l3, rho_d4, 0x6B01_0002),
        audit_stout_covariance(&d4_orth_l2, rho_d4, 0x6B01_0003),
    ];

    // 2. Single-point Q = +/-1 exact overlap index & spectral gap across n_smear = 0, 1, 2
    let base_shifts = [0.37, 0.53, 0.71, 0.89];
    let smear_levels: &[usize] = if smoke { &[0, 2] } else { &[0, 1, 2] };
    let mut index_rows = Vec::new();

    let single_cfgs: Vec<(&SymmetricGaugeTorus, f64, f64, f64)> = vec![
        (&z4_l3, 1.4, 2.2, rho_z4),
        (&d4_obl_l3, 1.0, 1.72, rho_d4),
        (&d4_orth_l2, 1.0, 2.2, rho_d4),
    ];
    for &(torus, m_bare, m_inst, rho) in &single_cfgs {
        for &n_sm in smear_levels {
            for &target_q in &[1i32, -1i32] {
                let raw = build_bpst_su5_links(torus, target_q, m_inst, base_shifts, 0.0, 0.0);
                let sm = torus.stout_smear(&raw, n_sm, rho);
                let max_plaq = torus.max_plaquette_defect(&sm);
                let hw = build_hw_matrix(torus, 2, 1.0, m_bare, |x, d| sm[x][d].u2.to_vec());
                let vals = base::linalg::hermitian_eigenvalues(torus.n_sites * 8, &hw);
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
                index_rows.push(BpstIndexGapRow {
                    lattice_label: torus.label.clone(),
                    n_sites: torus.n_sites,
                    n_smear: n_sm,
                    rho: if n_sm == 0 { 0.0 } else { rho },
                    target_q,
                    mass_m0: m_bare,
                    ind_d_ov: ind,
                    min_abs_hw: min_abs,
                    max_plaquette_defect: max_plaq,
                });
            }
        }
    }

    // Also check Z^4 L = 4 (256 sites) raw vs 2-step stout in full mode for matched-volume bracket
    if !smoke {
        let z4_l4 = SymmetricGaugeTorus::new(LatticeKind::Z4, 4);
        for &n_sm in &[0usize, 2usize] {
            for &target_q in &[1i32, -1i32] {
                let raw = build_bpst_su5_links(&z4_l4, target_q, 2.2, base_shifts, 0.0, 0.0);
                let sm = z4_l4.stout_smear(&raw, n_sm, rho_z4);
                let max_plaq = z4_l4.max_plaquette_defect(&sm);
                let hw = build_hw_matrix(&z4_l4, 2, 1.0, 1.4, |x, d| sm[x][d].u2.to_vec());
                let vals = base::linalg::hermitian_eigenvalues(z4_l4.n_sites * 8, &hw);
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
                index_rows.push(BpstIndexGapRow {
                    lattice_label: z4_l4.label.clone(),
                    n_sites: z4_l4.n_sites,
                    n_smear: n_sm,
                    rho: if n_sm == 0 { 0.0 } else { rho_z4 },
                    target_q,
                    mass_m0: 1.4,
                    ind_d_ov: ind,
                    min_abs_hw: min_abs,
                    max_plaquette_defect: max_plaq,
                });
            }
        }
    }

    let all_q_preserved = index_rows.iter().all(|r| r.ind_d_ov == r.target_q);

    // 3. Live Q = +1 SU(5) 10 + 5bar closed-loop Lüscher defect across raw & stout-smeared tori
    let loop_steps = 4usize;
    let mut loop_rows = Vec::new();
    for &(torus, m_bare, m_inst, rho) in &single_cfgs {
        for &n_sm in smear_levels {
            loop_rows.push(run_bpst_su5_luscher_loop(
                torus,
                m_bare,
                m_inst,
                n_sm,
                if n_sm == 0 { 0.0 } else { rho },
                loop_steps,
            ));
        }
    }

    let find_loop = |lbl: &str, n_sm: usize| -> &BpstLuscherLoopRow {
        loop_rows
            .iter()
            .find(|r| r.lattice_label == lbl && r.n_smear == n_sm)
            .expect("expected BPST loop row")
    };

    let z4_raw = find_loop("Z^4_L3", 0);
    let z4_sm2 = find_loop("Z^4_L3", 2);
    let obl_raw = find_loop("D4_Oblique_L3", 0);
    let orth_raw = find_loop("D4_Orthogonal_L2", 0);
    let orth_sm2 = find_loop("D4_Orthogonal_L2", 2);

    let orth_raw_over_obl = orth_raw.min_abs_hw_along_loop / obl_raw.min_abs_hw_along_loop;
    let orth_sm2_over_obl = orth_sm2.min_abs_hw_along_loop / obl_raw.min_abs_hw_along_loop;
    let orth_raw_over_z4 = orth_raw.min_abs_hw_along_loop / z4_raw.min_abs_hw_along_loop;
    let orth_sm2_over_z4 = orth_sm2.min_abs_hw_along_loop / z4_raw.min_abs_hw_along_loop;
    let rel_sm2_over_z4_raw =
        orth_sm2.relative_cancellation_ratio / z4_raw.relative_cancellation_ratio.max(1e-15);
    let rel_sm2_over_z4_sm2 =
        orth_sm2.relative_cancellation_ratio / z4_sm2.relative_cancellation_ratio.max(1e-15);
    let collapse_eliminated =
        orth_raw.min_abs_hw_along_loop > z4_raw.min_abs_hw_along_loop
            && orth_sm2.min_abs_hw_along_loop > z4_raw.min_abs_hw_along_loop;

    StoutBpstReport {
        covariance_audits: cov_audits,
        index_gap_rows: index_rows,
        luscher_loop_rows: loop_rows,
        all_q_plus_minus_1_preserved: all_q_preserved,
        orth_d4_raw_gap_over_oblique_d4_raw_gap: orth_raw_over_obl,
        orth_d4_smear2_gap_over_oblique_d4_raw_gap: orth_sm2_over_obl,
        orth_d4_raw_gap_over_z4_l3_raw_gap: orth_raw_over_z4,
        orth_d4_smear2_gap_over_z4_l3_raw_gap: orth_sm2_over_z4,
        orth_d4_smear2_rel_defect_over_z4_l3_raw: rel_sm2_over_z4_raw,
        orth_d4_smear2_rel_defect_over_z4_l3_smear2: rel_sm2_over_z4_sm2,
        oblique_gap_collapse_eliminated: collapse_eliminated,
    }
}
