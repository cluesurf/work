//! Exact Ward-conserved 12-link / 32-triangle `D_4`, 6-link pure Null-Cone QCA, and 4-link `Z^4`
//! four-dimensional lattice QED evaluator (vacuum polarization `Pi_{rs}(k)` and electron
//! self-energy `Sigma_mu(p)` with tadpole vs sunset decomposition, on-grid Ward-Takahashi checks,
//! gauge-parameter `xi_gf` cancellation checks, continuum log-slope calibration, and null-cone
//! redundant-mode gap spectrum).

use std::collections::BTreeSet;
use std::f64::consts::PI;

use base::d4::d4_pos_roots_12;
use serde::Serialize;

/// Physical low-energy electromagnetic fine-structure constant (`1 / 137.035999`).
pub const ALPHA_EM_LOW: f64 = 1.0 / 137.035999;

/// Observational astrophysical Crab Nebula radiative speed-difference bound.
pub const CRAB_SPEED_BOUND: f64 = 1.0e-15;

#[inline]
pub(crate) fn clean_zero(x: f64) -> f64 {
    if x == 0.0 { 0.0 } else { x }
}

#[derive(Clone, Copy, Debug, Default)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    const I: C64 = C64 { re: 0.0, im: 1.0 };

    #[inline]
    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    fn cis(theta: f64) -> Self {
        Self {
            re: theta.cos(),
            im: theta.sin(),
        }
    }

    #[inline]
    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    fn norm2(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    fn abs(self) -> f64 {
        self.norm2().sqrt()
    }

    #[inline]
    fn add(self, other: Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    #[inline]
    fn sub(self, other: Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    #[inline]
    fn mul(self, other: Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    #[inline]
    fn scale(self, factor: f64) -> Self {
        Self {
            re: self.re * factor,
            im: self.im * factor,
        }
    }

    #[inline]
    fn div(self, other: Self) -> Self {
        let denom = other.norm2();
        Self {
            re: (self.re * other.re + self.im * other.im) / denom,
            im: (self.im * other.re - self.re * other.im) / denom,
        }
    }
}

/// Explicit 4x4 Hermitian Euclidean Weyl/chiral Dirac matrices satisfying `{g_mu, g_nu} = 2 delta_{mu nu}`.
fn gamma_matrices() -> [[[C64; 4]; 4]; 4] {
    let z = C64::ZERO;
    let o = C64::ONE;
    let m = C64::new(-1.0, 0.0);
    let i = C64::I;
    let mi = C64::new(0.0, -1.0);
    let g0 = [[z, z, o, z], [z, z, z, o], [o, z, z, z], [z, o, z, z]];
    let g1 = [[z, z, z, mi], [z, z, mi, z], [z, i, z, z], [i, z, z, z]];
    let g2 = [[z, z, z, m], [z, z, o, z], [z, o, z, z], [m, z, z, z]];
    let g3 = [[z, z, mi, z], [z, z, z, i], [i, z, z, z], [z, mi, z, z]];
    [g0, g1, g2, g3]
}

fn mat4_mul(a: &[[C64; 4]; 4], b: &[[C64; 4]; 4]) -> [[C64; 4]; 4] {
    let mut c = [[C64::ZERO; 4]; 4];
    for r in 0..4 {
        for col in 0..4 {
            let mut sum = C64::ZERO;
            for k in 0..4 {
                sum = sum.add(a[r][k].mul(b[k][col]));
            }
            c[r][col] = sum;
        }
    }
    c
}

fn mat4_tr(a: &[[C64; 4]; 4]) -> C64 {
    a[0][0].add(a[1][1]).add(a[2][2]).add(a[3][3])
}

fn dirac_mat(v: [f64; 4], s: f64, imag_vec: bool, gammas: &[[[C64; 4]; 4]; 4]) -> [[C64; 4]; 4] {
    let mut m = [[C64::ZERO; 4]; 4];
    for r in 0..4 {
        m[r][r] = C64::new(s, 0.0);
    }
    for mu in 0..4 {
        let coef = if imag_vec {
            C64::new(0.0, v[mu])
        } else {
            C64::new(v[mu], 0.0)
        };
        for r in 0..4 {
            for c in 0..4 {
                m[r][c] = m[r][c].add(gammas[mu][r][c].mul(coef));
            }
        }
    }
    m
}

/// Exact Gauss-Jordan inversion with partial pivoting for Hermitian positive-definite complex matrices.
fn invert_complex(n: usize, mat: &[C64]) -> Vec<C64> {
    let mut a = vec![C64::ZERO; n * 2 * n];
    for i in 0..n {
        for j in 0..n {
            a[i * 2 * n + j] = mat[i * n + j];
        }
        a[i * 2 * n + n + i] = C64::ONE;
    }
    for col in 0..n {
        let mut piv = col;
        let mut best = a[col * 2 * n + col].norm2();
        for row in (col + 1)..n {
            let val = a[row * 2 * n + col].norm2();
            if val > best {
                best = val;
                piv = row;
            }
        }
        assert!(best > 1e-26, "singular gauge Hessian in invert_complex: best={best:e}");
        if piv != col {
            for j in 0..(2 * n) {
                a.swap(col * 2 * n + j, piv * 2 * n + j);
            }
        }
        let diag = a[col * 2 * n + col];
        for j in col..(2 * n) {
            a[col * 2 * n + j] = a[col * 2 * n + j].div(diag);
        }
        for row in 0..n {
            if row == col {
                continue;
            }
            let factor = a[row * 2 * n + col];
            if factor.norm2() == 0.0 {
                continue;
            }
            for j in col..(2 * n) {
                let sub = factor.mul(a[col * 2 * n + j]);
                a[row * 2 * n + j] = a[row * 2 * n + j].sub(sub);
            }
        }
    }
    let mut inv = vec![C64::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            inv[i * n + j] = a[i * 2 * n + n + j];
        }
    }
    inv
}

/// Oriented cellular 2-cell (triangle or 4-edge plaquette) with doubled integer midpoint shifts.
struct Plaquette {
    terms: Vec<(usize, f64, [i32; 4])>,
    weight: f64,
}

/// General Ward-conserved cellular lattice QED model with `n_links` links per site.
pub struct LatticeQedModel {
    pub name: String,
    pub n_links: usize,
    roots_int: Vec<[i32; 4]>,
    roots_phys: Vec<[f64; 4]>,
    w_link: Vec<f64>,
    rho_link: Vec<f64>,
    m_bare: f64,
    xi: f64,
    bz_index: f64,
    plaquettes: Vec<Plaquette>,
}

impl LatticeQedModel {
    fn find_root(roots: &[[i32; 4]], v: [i32; 4]) -> Option<(usize, f64)> {
        for (idx, r) in roots.iter().enumerate() {
            if *r == v {
                return Some((idx, 1.0));
            }
            if r[0] == -v[0] && r[1] == -v[1] && r[2] == -v[2] && r[3] == -v[3] {
                return Some((idx, -1.0));
            }
        }
        None
    }

    /// Builds exact 12-link / 32-triangle 4D `D_4` cellular lattice QED with aspect ratio `xi = a_t / a_s`
    /// and exact tree-level light-cone matching `c_{e,0} = c_{gamma,0} = 1`.
    pub fn build_d4(
        name: &str,
        xi: f64,
        m_bare: f64,
        r_w: f64,
        custom_wilson: Option<(f64, f64)>,
    ) -> Self {
        let roots = d4_pos_roots_12();
        let w_m = 1.0 / (6.0 * xi * xi);
        let w_s = 0.25 * (1.0 - 1.0 / (3.0 * xi * xi));
        let (rho_m, rho_s) = custom_wilson.unwrap_or((r_w * w_m, r_w * w_s));

        let mut roots_int = Vec::with_capacity(12);
        let mut roots_phys = Vec::with_capacity(12);
        let mut w_link = Vec::with_capacity(12);
        let mut rho_link = Vec::with_capacity(12);
        for (i, r) in roots.iter().enumerate() {
            roots_int.push(*r);
            roots_phys.push([xi * r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64]);
            if i < 6 {
                w_link.push(w_m);
                rho_link.push(rho_m);
            } else {
                w_link.push(w_s);
                rho_link.push(rho_s);
            }
        }

        // Enumerate all 32 translation-inequivalent triangles per site in D_4.
        let mut all24 = Vec::with_capacity(24);
        for r in &roots {
            all24.push(*r);
            all24.push([-r[0], -r[1], -r[2], -r[3]]);
        }
        let mut seen: BTreeSet<([i32; 4], [i32; 4])> = BTreeSet::new();
        let mut tris: Vec<([i32; 4], [i32; 4])> = Vec::new();
        for &u in &all24 {
            for &v in &all24 {
                let dot = u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];
                if dot == 1 {
                    let cands = [
                        (u, v),
                        (
                            [-u[0], -u[1], -u[2], -u[3]],
                            [v[0] - u[0], v[1] - u[1], v[2] - u[2], v[3] - u[3]],
                        ),
                        (
                            [-v[0], -v[1], -v[2], -v[3]],
                            [u[0] - v[0], u[1] - v[1], u[2] - v[2], u[3] - v[3]],
                        ),
                    ];
                    let mut best = ([99; 4], [99; 4]);
                    for (a, b) in cands {
                        let pair = if a < b { (a, b) } else { (b, a) };
                        if pair < best {
                            best = pair;
                        }
                    }
                    if seen.insert(best) {
                        tris.push(best);
                    }
                }
            }
        }
        assert_eq!(tris.len(), 32, "D_4 cellular complex must have 32 triangles per site");

        let beta_m = 1.0 / (4.0 * xi * xi);
        let beta_s = 0.5 * (1.0 - 1.0 / (2.0 * xi * xi));
        let mut plaquettes = Vec::with_capacity(32);
        let mut n_spatial = 0usize;
        let mut n_mixed = 0usize;
        for (u, v) in tris {
            let weight = if u[0] == 0 && v[0] == 0 {
                n_spatial += 1;
                beta_s
            } else {
                n_mixed += 1;
                beta_m
            };
            let e1 = Self::find_root(&roots, u).expect("root u exists");
            let vu = [v[0] - u[0], v[1] - u[1], v[2] - u[2], v[3] - u[3]];
            let e2 = Self::find_root(&roots, vu).expect("root v - u exists");
            let e3 = Self::find_root(&roots, v).expect("root v exists");
            plaquettes.push(Plaquette {
                terms: vec![
                    (e1.0, e1.1, u),
                    (
                        e2.0,
                        e2.1,
                        [u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3]],
                    ),
                    (e3.0, -e3.1, v),
                ],
                weight,
            });
        }
        assert_eq!(n_spatial, 8);
        assert_eq!(n_mixed, 24);

        Self {
            name: name.to_string(),
            n_links: 12,
            roots_int,
            roots_phys,
            w_link,
            rho_link,
            m_bare,
            xi,
            bz_index: 2.0,
            plaquettes,
        }
    }

    /// Builds the pure 12-root (6-link) Null-Cone QCA stencil on `D_4` at exact unification ratio
    /// `xi = 1 / sqrt(3)` with zero spatial links, 15 parallelograms, and 12 `O_h`-symmetric
    /// inter-axis vertical diamonds controlled by `lambda_vert in [0, 1]`.
    pub fn build_null_cone_qca(name: &str, m_bare: f64, r_w: f64, lambda_vert: f64) -> Self {
        let xi = 1.0 / 3.0_f64.sqrt();
        let all_roots = d4_pos_roots_12();
        let roots: Vec<[i32; 4]> = all_roots[0..6].to_vec();
        let w_m = 0.5;
        let rho_m = r_w * w_m;
        let roots_phys: Vec<[f64; 4]> = roots
            .iter()
            .map(|r| [xi * r[0] as f64, r[1] as f64, r[2] as f64, r[3] as f64])
            .collect();

        let beta_a = 0.25;
        let beta_c = 0.125 * lambda_vert;
        let beta_b = 0.25 * (1.0 - lambda_vert);

        let mut plaquettes = Vec::new();
        // Class A (12 mixed-axis) and Class B (3 same-axis) parallelograms.
        for a in 0..6 {
            for b in (a + 1)..6 {
                let u = roots[a];
                let v = roots[b];
                let weight = if (a / 2) == (b / 2) { beta_b } else { beta_a };
                if weight <= 0.0 {
                    continue;
                }
                plaquettes.push(Plaquette {
                    terms: vec![
                        (a, 1.0, u),
                        (
                            b,
                            1.0,
                            [
                                2 * u[0] + v[0],
                                2 * u[1] + v[1],
                                2 * u[2] + v[2],
                                2 * u[3] + v[3],
                            ],
                        ),
                        (
                            a,
                            -1.0,
                            [
                                u[0] + 2 * v[0],
                                u[1] + 2 * v[1],
                                u[2] + 2 * v[2],
                                u[3] + 2 * v[3],
                            ],
                        ),
                        (b, -1.0, v),
                    ],
                    weight,
                });
            }
        }
        // Class C: 12 O_h-symmetric inter-axis vertical diamonds.
        if beta_c > 0.0 {
            for j in 0..3 {
                for k in (j + 1)..3 {
                    for sj in 0..2 {
                        for sk in 0..2 {
                            let u1_idx = 2 * j + sj;
                            let u2_idx = 2 * j + (1 - sj);
                            let v1_idx = 2 * k + sk;
                            let v2_idx = 2 * k + (1 - sk);
                            let u1 = roots[u1_idx];
                            let u2 = roots[u2_idx];
                            let v1 = roots[v1_idx];
                            let v2 = roots[v2_idx];
                            plaquettes.push(Plaquette {
                                terms: vec![
                                    (u1_idx, 1.0, u1),
                                    (
                                        u2_idx,
                                        1.0,
                                        [
                                            2 * u1[0] + u2[0],
                                            2 * u1[1] + u2[1],
                                            2 * u1[2] + u2[2],
                                            2 * u1[3] + u2[3],
                                        ],
                                    ),
                                    (
                                        v2_idx,
                                        -1.0,
                                        [
                                            2 * v1[0] + v2[0],
                                            2 * v1[1] + v2[1],
                                            2 * v1[2] + v2[2],
                                            2 * v1[3] + v2[3],
                                        ],
                                    ),
                                    (v1_idx, -1.0, v1),
                                ],
                                weight: beta_c,
                            });
                        }
                    }
                }
            }
        }

        Self {
            name: name.to_string(),
            n_links: 6,
            roots_int: roots,
            roots_phys,
            w_link: vec![w_m; 6],
            rho_link: vec![rho_m; 6],
            m_bare,
            xi,
            bz_index: 2.0,
            plaquettes,
        }
    }

    /// Builds standard 4-link hypercubic `Z^4` lattice QED for matched comparison.
    pub fn build_z4(
        name: &str,
        xi: f64,
        m_bare: f64,
        r_w: f64,
        custom_wilson: Option<(f64, f64)>,
    ) -> Self {
        let roots = vec![[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
        let w_0 = 1.0 / (xi * xi);
        let w_s = 1.0;
        let (rho_0, rho_s) = custom_wilson.unwrap_or((r_w * w_0, r_w * w_s));
        let roots_phys = vec![
            [xi, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ];
        let mut plaquettes = Vec::new();
        for a in 0..4 {
            for b in (a + 1)..4 {
                let u = roots[a];
                let v = roots[b];
                let weight = if a == 0 { 1.0 / (xi * xi) } else { 1.0 };
                plaquettes.push(Plaquette {
                    terms: vec![
                        (a, 1.0, u),
                        (
                            b,
                            1.0,
                            [
                                2 * u[0] + v[0],
                                2 * u[1] + v[1],
                                2 * u[2] + v[2],
                                2 * u[3] + v[3],
                            ],
                        ),
                        (
                            a,
                            -1.0,
                            [
                                u[0] + 2 * v[0],
                                u[1] + 2 * v[1],
                                u[2] + 2 * v[2],
                                u[3] + 2 * v[3],
                            ],
                        ),
                        (b, -1.0, v),
                    ],
                    weight,
                });
            }
        }
        Self {
            name: name.to_string(),
            n_links: 4,
            roots_int: roots,
            roots_phys,
            w_link: vec![w_0, w_s, w_s, w_s],
            rho_link: vec![rho_0, rho_s, rho_s, rho_s],
            m_bare,
            xi,
            bz_index: 1.0,
            plaquettes,
        }
    }

    #[inline]
    fn p_to_q(&self, p: [f64; 4]) -> [f64; 4] {
        [self.xi * p[0], p[1], p[2], p[3]]
    }

    #[inline]
    fn q_dot_r(&self, q: [f64; 4], idx: usize) -> f64 {
        let r = self.roots_int[idx];
        q[0] * r[0] as f64 + q[1] * r[1] as f64 + q[2] * r[2] as f64 + q[3] * r[3] as f64
    }

    #[inline]
    fn fermion_prop(&self, q: [f64; 4]) -> ([f64; 4], f64) {
        let mut k = [0.0; 4];
        let mut m = self.m_bare;
        for r in 0..self.n_links {
            let theta = self.q_dot_r(q, r);
            let s = theta.sin();
            let c = theta.cos();
            let wr = self.w_link[r];
            let rp = self.roots_phys[r];
            k[0] += wr * rp[0] * s;
            k[1] += wr * rp[1] * s;
            k[2] += wr * rp[2] * s;
            k[3] += wr * rp[3] * s;
            m += self.rho_link[r] * (1.0 - c);
        }
        let denom = k[0] * k[0] + k[1] * k[1] + k[2] * k[2] + k[3] * k[3] + m * m;
        (
            [k[0] / denom, k[1] / denom, k[2] / denom, k[3] / denom],
            m / denom,
        )
    }

    #[inline]
    fn vertex1(&self, qbar: [f64; 4], r: usize) -> ([f64; 4], f64) {
        let theta = self.q_dot_r(qbar, r);
        let c = theta.cos();
        let s = theta.sin();
        let wr = self.w_link[r];
        let rp = self.roots_phys[r];
        (
            [wr * rp[0] * c, wr * rp[1] * c, wr * rp[2] * c, wr * rp[3] * c],
            self.rho_link[r] * s,
        )
    }

    #[inline]
    fn vertex2(&self, q: [f64; 4], r: usize) -> ([f64; 4], f64) {
        let theta = self.q_dot_r(q, r);
        let s = theta.sin();
        let c = theta.cos();
        let wr = self.w_link[r];
        let rp = self.roots_phys[r];
        (
            [
                -wr * rp[0] * s,
                -wr * rp[1] * s,
                -wr * rp[2] * s,
                -wr * rp[3] * s,
            ],
            self.rho_link[r] * c,
        )
    }

    fn gauge_hessian(&self, q: [f64; 4], xi_gf: f64, include_gf: bool) -> Vec<C64> {
        let n = self.n_links;
        let mut g = vec![C64::ZERO; n * n];
        for pl in &self.plaquettes {
            let mut row = vec![C64::ZERO; n];
            for &(link, sign, m2) in &pl.terms {
                let phase = 0.5
                    * (q[0] * m2[0] as f64
                        + q[1] * m2[1] as f64
                        + q[2] * m2[2] as f64
                        + q[3] * m2[3] as f64);
                row[link] = row[link].add(C64::cis(phase).scale(sign));
            }
            for r in 0..n {
                if row[r].norm2() == 0.0 {
                    continue;
                }
                let rc = row[r].conj().scale(pl.weight);
                for s in 0..n {
                    if row[s].norm2() == 0.0 {
                        continue;
                    }
                    g[r * n + s] = g[r * n + s].add(rc.mul(row[s]));
                }
            }
        }
        if include_gf {
            let mut dgf = vec![0.0; n];
            for r in 0..n {
                dgf[r] = self.w_link[r] * 2.0 * (0.5 * self.q_dot_r(q, r)).sin();
            }
            let inv_xi = 1.0 / xi_gf;
            for r in 0..n {
                for s in 0..n {
                    g[r * n + s].re += inv_xi * dgf[r] * dgf[s];
                }
            }
        }
        g
    }

    /// Real symmetric `q = 0` gauge Hessian eigenvalues (sorted ascending), proving that redundant
    /// internal link modes are gapped (`> 0`) on 12-link `D_4` and vertical-diamond Null-Cone QCA,
    /// while remaining gapless (`= 0`) on parallelogram-only Null-Cone QCA (`lambda_vert = 0`).
    pub fn zero_momentum_gauge_eigenvalues(&self) -> Vec<f64> {
        let n = self.n_links;
        let g = self.gauge_hessian([0.0; 4], 1.0, false);
        let mut mat = nalgebra::DMatrix::<f64>::zeros(n, n);
        for r in 0..n {
            for s in 0..n {
                mat[(r, s)] = g[r * n + s].re;
            }
        }
        let eig = mat.symmetric_eigen();
        let mut vals: Vec<f64> = eig.eigenvalues.iter().copied().map(clean_zero).collect();
        vals.sort_by(|a, b| a.total_cmp(b));
        vals
    }

    fn project_4x4(&self, mat: &[C64]) -> [[f64; 4]; 4] {
        let n = self.n_links;
        let mut out = [[0.0; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                let mut sum = 0.0;
                for r in 0..n {
                    let rm = self.roots_phys[r][mu];
                    if rm == 0.0 {
                        continue;
                    }
                    for s in 0..n {
                        let sn = self.roots_phys[s][nu];
                        if sn == 0.0 {
                            continue;
                        }
                        sum += rm * mat[r * n + s].re * sn;
                    }
                }
                out[mu][nu] = sum;
            }
        }
        out
    }

    fn vacuum_polarization_q(&self, k_q: [f64; 4], n_q: usize) -> Vec<f64> {
        let n = self.n_links;
        let mut pi = vec![0.0; n * n];
        let step = 2.0 * PI / (n_q as f64);
        let weight = 1.0 / (self.bz_index * self.xi * (n_q as f64).powi(4));

        let mut v_arr = vec![([0.0; 4], 0.0); n];
        let mut a1v = [0.0; 12];
        let mut a2v = [0.0; 12];
        for i0 in 0..n_q {
            let q0 = -PI + (i0 as f64 + 0.5) * step;
            for i1 in 0..n_q {
                let q1 = -PI + (i1 as f64 + 0.5) * step;
                for i2 in 0..n_q {
                    let q2 = -PI + (i2 as f64 + 0.5) * step;
                    for i3 in 0..n_q {
                        let q3 = -PI + (i3 as f64 + 0.5) * step;
                        let q = [q0, q1, q2, q3];
                        let qk = [q0 + k_q[0], q1 + k_q[1], q2 + k_q[2], q3 + k_q[3]];
                        let qbar = [
                            q0 + 0.5 * k_q[0],
                            q1 + 0.5 * k_q[1],
                            q2 + 0.5 * k_q[2],
                            q3 + 0.5 * k_q[3],
                        ];
                        let (a1, b1) = self.fermion_prop(q);
                        let (a2, b2) = self.fermion_prop(qk);
                        let a1a2 = a1[0] * a2[0] + a1[1] * a2[1] + a1[2] * a2[2] + a1[3] * a2[3];
                        let b1b2 = b1 * b2;

                        for r in 0..n {
                            let (vr, ur) = self.vertex1(qbar, r);
                            v_arr[r] = (vr, ur);
                            a1v[r] = a1[0] * vr[0] + a1[1] * vr[1] + a1[2] * vr[2] + a1[3] * vr[3];
                            a2v[r] = a2[0] * vr[0] + a2[1] * vr[1] + a2[2] * vr[2] + a2[3] * vr[3];
                        }
                        for r in 0..n {
                            let (vr, ur) = v_arr[r];
                            let a1vr = a1v[r];
                            let a2vr = a2v[r];
                            for s in r..n {
                                let (vs, us) = v_arr[s];
                                let a1vs = a1v[s];
                                let a2vs = a2v[s];
                                let vrvs =
                                    vr[0] * vs[0] + vr[1] * vs[1] + vr[2] * vs[2] + vr[3] * vs[3];
                                let tr4 = a1vr * a2vs
                                    - a1a2 * vrvs
                                    + a1vs * a2vr
                                    + a1vr * b2 * us
                                    - a1a2 * ur * us
                                    + a1vs * ur * b2
                                    + a2vr * b1 * us
                                    - vrvs * b1b2
                                    + a2vs * b1 * ur
                                    + b1b2 * ur * us;
                                let val = 4.0 * tr4;
                                pi[r * n + s] += val;
                                if s != r {
                                    pi[s * n + r] += val;
                                }
                            }
                            let (tvr, tur) = self.vertex2(q, r);
                            let tad = 4.0
                                * (a1[0] * tvr[0]
                                    + a1[1] * tvr[1]
                                    + a1[2] * tvr[2]
                                    + a1[3] * tvr[3]
                                    + b1 * tur);
                            pi[r * n + r] -= tad;
                        }
                    }
                }
            }
        }
        for val in &mut pi {
            *val *= weight;
        }
        pi
    }

    /// Evaluates the exact on-grid torus Ward-Takahashi residual `max_s |sum_r k_hat_r Pi_{rs}(k)|`
    /// at allowed torus wavevector `k_q = (2 pi / n_q) (1, -2, 1, 3)`.
    pub fn on_grid_ward_residual(&self, n_q: usize) -> f64 {
        let step = 2.0 * PI / (n_q as f64);
        let k_q = [step, -2.0 * step, step, 3.0 * step];
        let pi = self.vacuum_polarization_q(k_q, n_q);
        let n = self.n_links;
        let mut max_err = 0.0_f64;
        for s in 0..n {
            let mut acc = 0.0;
            for r in 0..n {
                let khat = 2.0 * (0.5 * self.q_dot_r(k_q, r)).sin();
                acc += khat * pi[r * n + s];
            }
            max_err = max_err.max(acc.abs());
        }
        clean_zero(max_err)
    }

    /// Evaluates the electron self-energy decomposed into exact tadpole and sunset components.
    pub fn electron_self_energy_decomp(
        &self,
        n_q: usize,
        e2: f64,
        xi_gf: f64,
    ) -> (f64, f64, f64, f64, f64, f64) {
        let n = self.n_links;
        let h = 2.0e-3;
        let pts_q = [
            [self.xi * h, 0.0, 0.0, 0.0],
            [self.xi * 2.0 * h, 0.0, 0.0, 0.0],
            [0.0, h, 0.0, 0.0],
            [0.0, 2.0 * h, 0.0, 0.0],
        ];
        let mut tad_sig = [[0.0; 4]; 4];
        let mut sun_sig = [[0.0; 4]; 4];
        let step = 2.0 * PI / (n_q as f64);
        let weight = 1.0 / (self.bz_index * self.xi * (n_q as f64).powi(4));

        let mut w_ext = vec![vec![([0.0; 4], 0.0); n]; 4];
        for (ip, &pq) in pts_q.iter().enumerate() {
            for r in 0..n {
                w_ext[ip][r] = self.vertex2(pq, r);
            }
        }
        let mut v_arr = vec![([0.0; 4], 0.0); n];
        let mut a2v = [0.0; 12];
        for i0 in 0..n_q {
            let q0 = -PI + (i0 as f64 + 0.5) * step;
            for i1 in 0..n_q {
                let q1 = -PI + (i1 as f64 + 0.5) * step;
                for i2 in 0..n_q {
                    let q2 = -PI + (i2 as f64 + 0.5) * step;
                    for i3 in 0..n_q {
                        let q3 = -PI + (i3 as f64 + 0.5) * step;
                        let q = [q0, q1, q2, q3];
                        let d_inv = invert_complex(n, &self.gauge_hessian(q, xi_gf, true));
                        for (ip, &pq) in pts_q.iter().enumerate() {
                            for r in 0..n {
                                let drr = d_inv[r * n + r].re;
                                let tvr = w_ext[ip][r].0;
                                for mu in 0..4 {
                                    tad_sig[ip][mu] += 0.5 * drr * tvr[mu];
                                }
                            }
                            let pmq = [pq[0] - q[0], pq[1] - q[1], pq[2] - q[2], pq[3] - q[3]];
                            let qbar = [
                                pq[0] - 0.5 * q[0],
                                pq[1] - 0.5 * q[1],
                                pq[2] - 0.5 * q[2],
                                pq[3] - 0.5 * q[3],
                            ];
                            let (a2, b2) = self.fermion_prop(pmq);
                            for r in 0..n {
                                let (vr, ur) = self.vertex1(qbar, r);
                                v_arr[r] = (vr, ur);
                                a2v[r] =
                                    a2[0] * vr[0] + a2[1] * vr[1] + a2[2] * vr[2] + a2[3] * vr[3];
                            }
                            for r in 0..n {
                                let (vr, ur) = v_arr[r];
                                let a2vr = a2v[r];
                                for s in r..n {
                                    let drs = d_inv[r * n + s].re;
                                    let mult = if s == r { -drs } else { -2.0 * drs };
                                    let (vs, us) = v_arr[s];
                                    let vrvs = vr[0] * vs[0]
                                        + vr[1] * vs[1]
                                        + vr[2] * vs[2]
                                        + vr[3] * vs[3];
                                    let cr = a2v[s] + b2 * us;
                                    let cs = a2vr + b2 * ur;
                                    let ca = -(vrvs + ur * us);
                                    for mu in 0..4 {
                                        sun_sig[ip][mu] +=
                                            mult * (vr[mu] * cr + vs[mu] * cs + a2[mu] * ca);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let s_tad_0 = e2 * weight * (8.0 * tad_sig[0][0] - tad_sig[1][0]) / (6.0 * h);
        let s_tad_1 = e2 * weight * (8.0 * tad_sig[2][1] - tad_sig[3][1]) / (6.0 * h);
        let s_sun_0 = e2 * weight * (8.0 * sun_sig[0][0] - sun_sig[1][0]) / (6.0 * h);
        let s_sun_1 = e2 * weight * (8.0 * sun_sig[2][1] - sun_sig[3][1]) / (6.0 * h);
        let sigma_0 = s_tad_0 + s_sun_0;
        let sigma_1 = s_tad_1 + s_sun_1;
        let dc_tad = s_tad_1 - s_tad_0;
        let dc_sun = s_sun_1 - s_sun_0;
        (
            clean_zero(sigma_0),
            clean_zero(sigma_1),
            clean_zero(dc_tad),
            clean_zero(dc_sun),
            clean_zero(dc_tad + dc_sun),
            clean_zero(s_tad_0),
        )
    }

    /// Verifies exact vertex Ward identity, 4x4 matrix traces, tree-level Maxwell `G_E = G_B = 1`,
    /// and exact `d_1(q) d_0(q) = 0` gauge coboundary closure.
    pub fn verify_algebra(&self) -> AlgebraCheck {
        let gammas = gamma_matrices();
        let q1 = [0.37, -0.51, 0.83, -0.19];
        let q2 = [-0.22, 0.64, -0.41, 0.77];
        let k_q = [q1[0] - q2[0], q1[1] - q2[1], q1[2] - q2[2], q1[3] - q2[3]];
        let qbar = [
            0.5 * (q1[0] + q2[0]),
            0.5 * (q1[1] + q2[1]),
            0.5 * (q1[2] + q2[2]),
            0.5 * (q1[3] + q2[3]),
        ];

        // 1. Exact vertex Ward identity: sum_r k_hat_r V_r(q1, q2) = D(q1) - D(q2).
        let mut lhs_v = [0.0; 4];
        let mut lhs_u = 0.0;
        for r in 0..self.n_links {
            let khat = 2.0 * (0.5 * self.q_dot_r(k_q, r)).sin();
            let (vr, ur) = self.vertex1(qbar, r);
            for mu in 0..4 {
                lhs_v[mu] += khat * vr[mu];
            }
            lhs_u += khat * ur;
        }
        let d_eval = |q: [f64; 4]| -> ([f64; 4], f64) {
            let mut k = [0.0; 4];
            let mut m = self.m_bare;
            for r in 0..self.n_links {
                let th = self.q_dot_r(q, r);
                for mu in 0..4 {
                    k[mu] += self.w_link[r] * self.roots_phys[r][mu] * th.sin();
                }
                m += self.rho_link[r] * (1.0 - th.cos());
            }
            (k, m)
        };
        let (k1, m1) = d_eval(q1);
        let (k2, m2) = d_eval(q2);
        let mut vertex_ward_err = (lhs_u - (m1 - m2)).abs();
        for mu in 0..4 {
            vertex_ward_err = vertex_ward_err.max((lhs_v[mu] - (k1[mu] - k2[mu])).abs());
        }
        assert!(vertex_ward_err < 1e-14, "{}: vertex Ward err {vertex_ward_err:e}", self.name);

        // 2. Explicit 4x4 matrix trace cross-check for bubble and sunset.
        let (a1, b1) = self.fermion_prop(q1);
        let (a2, b2) = self.fermion_prop(q2);
        let s1_mat = dirac_mat([-a1[0], -a1[1], -a1[2], -a1[3]], b1, true, &gammas);
        let s2_mat = dirac_mat([-a2[0], -a2[1], -a2[2], -a2[3]], b2, true, &gammas);
        let (vr, ur) = self.vertex1(qbar, 0);
        let (vs, us) = self.vertex1(qbar, 1.min(self.n_links - 1));
        let vr_mat = dirac_mat(vr, ur, true, &gammas);
        let vs_mat = dirac_mat(vs, us, true, &gammas);
        let tr_mat = mat4_tr(&mat4_mul(&mat4_mul(&s1_mat, &vr_mat), &mat4_mul(&s2_mat, &vs_mat)));
        let a1vr = a1[0] * vr[0] + a1[1] * vr[1] + a1[2] * vr[2] + a1[3] * vr[3];
        let a2vr = a2[0] * vr[0] + a2[1] * vr[1] + a2[2] * vr[2] + a2[3] * vr[3];
        let a1vs = a1[0] * vs[0] + a1[1] * vs[1] + a1[2] * vs[2] + a1[3] * vs[3];
        let a2vs = a2[0] * vs[0] + a2[1] * vs[1] + a2[2] * vs[2] + a2[3] * vs[3];
        let a1a2 = a1[0] * a2[0] + a1[1] * a2[1] + a1[2] * a2[2] + a1[3] * a2[3];
        let vrvs = vr[0] * vs[0] + vr[1] * vs[1] + vr[2] * vs[2] + vr[3] * vs[3];
        let fast_tr = 4.0
            * (a1vr * a2vs - a1a2 * vrvs + a1vs * a2vr
                + a1vr * b2 * us
                - a1a2 * ur * us
                + a1vs * ur * b2
                + a2vr * b1 * us
                - vrvs * b1 * b2
                + a2vs * b1 * ur
                + b1 * b2 * ur * us);
        let trace_err = (tr_mat.re - fast_tr).abs().max(tr_mat.im.abs());
        assert!(trace_err < 1e-14);

        let vsv = mat4_mul(&mat4_mul(&vr_mat, &s2_mat), &vs_mat);
        for mu in 0..4 {
            let mut neg_i_g = [[C64::ZERO; 4]; 4];
            for r in 0..4 {
                for c in 0..4 {
                    neg_i_g[r][c] = gammas[mu][r][c].mul(C64::new(0.0, -1.0));
                }
            }
            let exact = mat4_tr(&mat4_mul(&neg_i_g, &vsv)).scale(0.25);
            let fast =
                vr[mu] * (a2vs + b2 * us) + vs[mu] * (a2vr + b2 * ur) - a2[mu] * (vrvs + ur * us);
            assert!((exact.re - fast).abs() < 1e-14 && exact.im.abs() < 1e-14);
        }

        // 3. Tree-level Maxwell G_E = G_B = 1 and exact coboundary d_1(q) d_0(q) = 0.
        let h = 1e-4;
        let g_t = self.project_4x4(&self.gauge_hessian(self.p_to_q([h, 0.0, 0.0, 0.0]), 1.0, false));
        let g_s = self.project_4x4(&self.gauge_hessian(self.p_to_q([0.0, h, 0.0, 0.0]), 1.0, false));
        let ge1 = g_t[1][1] / (h * h);
        let ge2 = g_s[0][0] / (h * h);
        let gb = g_s[2][2] / (h * h);
        let maxwell_tree_err = (ge1 - 1.0)
            .abs()
            .max((ge2 - 1.0).abs())
            .max((gb - 1.0).abs());
        assert!(maxwell_tree_err < 1e-6, "{}: tree Maxwell err {maxwell_tree_err:e}", self.name);

        let g_gen = self.gauge_hessian(q1, 1.0, false);
        let mut d1_d0_err = 0.0_f64;
        for s in 0..self.n_links {
            let mut sum = C64::ZERO;
            for r in 0..self.n_links {
                let qhat = 2.0 * (0.5 * self.q_dot_r(q1, r)).sin();
                sum = sum.add(g_gen[r * self.n_links + s].scale(qhat));
            }
            d1_d0_err = d1_d0_err.max(sum.abs());
        }
        assert!(d1_d0_err < 1e-13, "{}: d1 d0 err {d1_d0_err:e}", self.name);

        AlgebraCheck {
            vertex_ward_err: clean_zero(vertex_ward_err),
            trace_err: clean_zero(trace_err),
            maxwell_tree_err: clean_zero(maxwell_tree_err),
            d1_d0_err: clean_zero(d1_d0_err),
        }
    }

    /// Measures exact 1-loop photon and electron speed renormalizations and Ward checks.
    pub fn measure_all(&self, n_q: usize, e2: f64, xi_gf: f64) -> QedMeasurement {
        let on_grid_ward = self.on_grid_ward_residual(n_q.min(8));
        let proj = |pi: &[f64]| -> [[f64; 4]; 4] {
            let mut mat = vec![C64::ZERO; self.n_links * self.n_links];
            for (i, &v) in pi.iter().enumerate() {
                mat[i].re = v;
            }
            self.project_4x4(&mat)
        };
        let h = 2.0e-3;
        let p0 = proj(&self.vacuum_polarization_q([0.0; 4], n_q));
        let pt1 = proj(&self.vacuum_polarization_q(self.p_to_q([h, 0.0, 0.0, 0.0]), n_q));
        let pt2 = proj(&self.vacuum_polarization_q(self.p_to_q([2.0 * h, 0.0, 0.0, 0.0]), n_q));
        let ps1 = proj(&self.vacuum_polarization_q(self.p_to_q([0.0, h, 0.0, 0.0]), n_q));
        let ps2 = proj(&self.vacuum_polarization_q(self.p_to_q([0.0, 2.0 * h, 0.0, 0.0]), n_q));

        let mut pi0_max = 0.0_f64;
        for row in &p0 {
            for &v in row {
                pi0_max = pi0_max.max(v.abs());
            }
        }
        let fd2 = |f0: f64, f1: f64, f2: f64| -> f64 { (-f2 + 16.0 * f1 - 15.0 * f0) / (12.0 * h * h) };
        let pi_e = e2 * fd2(p0[1][1], pt1[1][1], pt2[1][1]);
        let pi_e_00 = e2 * fd2(p0[0][0], ps1[0][0], ps2[0][0]);
        let pi_b = e2 * fd2(p0[2][2], ps1[2][2], ps2[2][2]);
        let pi_e_ward_diff = (pi_e - pi_e_00).abs();
        let dc_gamma = 0.5 * (pi_b - pi_e);

        let (sigma_0, sigma_1, dc_e_tadpole, dc_e_sunset, dc_e, _) =
            self.electron_self_energy_decomp(n_q, e2, xi_gf);

        let dc_diff = dc_e - dc_gamma;
        QedMeasurement {
            model: self.name.clone(),
            xi: clean_zero(self.xi),
            n_q,
            on_grid_ward_residual: on_grid_ward,
            pi0_max: clean_zero(e2 * pi0_max),
            pi_e: clean_zero(pi_e),
            pi_b: clean_zero(pi_b),
            pi_e_ward_diff: clean_zero(pi_e_ward_diff),
            dc_gamma: clean_zero(dc_gamma),
            sigma_0,
            sigma_1,
            dc_e_tadpole,
            dc_e_sunset,
            dc_e,
            c_e_minus_c_gamma: clean_zero(dc_diff),
            crab_violation_factor: clean_zero(dc_diff.abs() / CRAB_SPEED_BOUND),
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct AlgebraCheck {
    pub vertex_ward_err: f64,
    pub trace_err: f64,
    pub maxwell_tree_err: f64,
    pub d1_d0_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QedMeasurement {
    pub model: String,
    pub xi: f64,
    pub n_q: usize,
    pub on_grid_ward_residual: f64,
    pub pi0_max: f64,
    pub pi_e: f64,
    pub pi_b: f64,
    pub pi_e_ward_diff: f64,
    pub dc_gamma: f64,
    pub sigma_0: f64,
    pub sigma_1: f64,
    pub dc_e_tadpole: f64,
    pub dc_e_sunset: f64,
    pub dc_e: f64,
    pub c_e_minus_c_gamma: f64,
    pub crab_violation_factor: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GaugeParamRow {
    pub bare_mass: f64,
    pub dc_e_xi05: f64,
    pub dc_e_xi10: f64,
    pub dc_e_xi20: f64,
    pub sigma0_xi05: f64,
    pub sigma0_xi20: f64,
    pub relative_spread_percent: f64,
    pub cancellation_percent: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NullConeSpectrumCheck {
    pub parallelogram_only_zero_modes: usize,
    pub parallelogram_only_eigs: Vec<f64>,
    pub vertical_diamond_lv05_zero_modes: usize,
    pub vertical_diamond_lv05_eigs: Vec<f64>,
    pub d4_12link_zero_modes: usize,
    pub d4_12link_min_redundant_eig: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar1CellularQed {
    pub alpha_em: f64,
    pub e_squared: f64,
    pub bare_mass: f64,
    pub main_n_q: usize,
    pub continuum_pi_slope: f64,
    pub continuum_pi_target: f64,
    pub continuum_sigma_slope: f64,
    pub continuum_sigma_target: f64,
    pub d4_iso_algebra: AlgebraCheck,
    pub d4_iso_control: QedMeasurement,
    pub d4_anisotropic_scan: Vec<QedMeasurement>,
    pub slope_dc_gamma_dxi: f64,
    pub slope_dc_e_dxi: f64,
    pub slope_diff_dxi: f64,
    pub tadpole_to_photon_ratio_xi09: f64,
    pub gauge_param_rows: Vec<GaugeParamRow>,
    pub sync_comparison: Vec<QedMeasurement>,
    pub null_cone_lambda_scan: Vec<QedMeasurement>,
    pub null_cone_convergence: Vec<QedMeasurement>,
    pub null_cone_spectrum: NullConeSpectrumCheck,
}

pub fn run_pillar1_cellular_qed(smoke: bool) -> Pillar1CellularQed {
    let e2 = 4.0 * PI * ALPHA_EM_LOW;
    let m_bare = 0.50;
    let main_n_q = if smoke { 12 } else { 16 };

    // Continuum log-slope calibration on isotropic D_4 (m = 0.40 -> 0.20).
    let d4_m1 = LatticeQedModel::build_d4("D4-iso-m0.4", 1.0, 0.40, 1.0, None);
    let d4_m2 = LatticeQedModel::build_d4("D4-iso-m0.2", 1.0, 0.20, 1.0, None);
    let r_m1 = d4_m1.measure_all(main_n_q, e2, 1.0);
    let r_m2 = d4_m2.measure_all(main_n_q, e2, 1.0);
    let dln = (0.40_f64 / 0.20).ln() * 2.0;
    let continuum_pi_slope = clean_zero((r_m2.pi_e - r_m1.pi_e) / (e2 * dln));
    let continuum_sigma_slope = clean_zero((r_m2.sigma_0 - r_m1.sigma_0) / (e2 * dln));

    // Exact W(F_4) isotropic control.
    let d4_iso = LatticeQedModel::build_d4("D4-iso", 1.0, m_bare, 1.0, None);
    let d4_iso_algebra = d4_iso.verify_algebra();
    let d4_iso_control = d4_iso.measure_all(main_n_q, e2, 1.0);

    // Anisotropic 24-root D_4 scan.
    let xis: &[f64] = if smoke {
        &[0.90, 0.95, 1.00, 1.05]
    } else {
        &[0.75, 0.80, 0.90, 0.95, 1.00, 1.05, 1.10, 1.20]
    };
    let mut d4_anisotropic_scan = Vec::with_capacity(xis.len());
    for &xi in xis {
        let model = LatticeQedModel::build_d4(&format!("D4-xi{xi:.2}"), xi, m_bare, 1.0, None);
        model.verify_algebra();
        d4_anisotropic_scan.push(model.measure_all(main_n_q, e2, 1.0));
    }
    let r_lo = d4_anisotropic_scan
        .iter()
        .find(|r| (r.xi - 0.95).abs() < 1e-9)
        .expect("xi=0.95 present");
    let r_hi = d4_anisotropic_scan
        .iter()
        .find(|r| (r.xi - 1.05).abs() < 1e-9)
        .expect("xi=1.05 present");
    let slope_dc_gamma_dxi = clean_zero((r_hi.dc_gamma - r_lo.dc_gamma) / 0.10);
    let slope_dc_e_dxi = clean_zero((r_hi.dc_e - r_lo.dc_e) / 0.10);
    let slope_diff_dxi = clean_zero((r_hi.c_e_minus_c_gamma - r_lo.c_e_minus_c_gamma) / 0.10);

    let r_xi09 = d4_anisotropic_scan
        .iter()
        .find(|r| (r.xi - 0.90).abs() < 1e-9)
        .expect("xi=0.90 present");
    let tadpole_to_photon_ratio_xi09 =
        clean_zero(r_xi09.dc_e_tadpole.abs() / r_xi09.dc_gamma.abs());

    // Gauge-parameter xi_gf check on D4-xi0.90.
    let masses_gf: &[f64] = if smoke { &[0.50] } else { &[0.50, 0.30, 0.15] };
    let mut gauge_param_rows = Vec::with_capacity(masses_gf.len());
    for &mb in masses_gf {
        let m_mod = LatticeQedModel::build_d4("D4-xi0.90", 0.90, mb, 1.0, None);
        let (s0_05, _, _, _, d05, _) = m_mod.electron_self_energy_decomp(main_n_q, e2, 0.5);
        let (_, _, _, _, d10, _) = m_mod.electron_self_energy_decomp(main_n_q, e2, 1.0);
        let (s0_20, _, _, _, d20, _) = m_mod.electron_self_energy_decomp(main_n_q, e2, 2.0);
        let spread_pct = 100.0 * (d20 - d05).abs() / d10.abs();
        let cancel_pct = 100.0 * (1.0 - (d20 - d05).abs() / (s0_20 - s0_05).abs());
        gauge_param_rows.push(GaugeParamRow {
            bare_mass: mb,
            dc_e_xi05: d05,
            dc_e_xi10: d10,
            dc_e_xi20: d20,
            sigma0_xi05: s0_05,
            sigma0_xi20: s0_20,
            relative_spread_percent: clean_zero(spread_pct),
            cancellation_percent: clean_zero(cancel_pct),
        });
    }

    // Matched synchronous Wilson foliation (r_0 = 1/2, r_s = 1, xi = 1.0): D_4 vs Z^4.
    let d4_sync =
        LatticeQedModel::build_d4("D4-sync", 1.0, m_bare, 1.0, Some((1.0 / 12.0, 5.0 / 24.0)));
    let z4_sync = LatticeQedModel::build_z4("Z4-sync", 1.0, m_bare, 1.0, Some((0.5, 1.0)));
    let z4_iso = LatticeQedModel::build_z4("Z4-iso", 1.0, m_bare, 1.0, None);
    let z4_09 = LatticeQedModel::build_z4("Z4-xi0.90", 0.90, m_bare, 1.0, None);
    let mut sync_comparison = Vec::with_capacity(4);
    for m in [&d4_sync, &z4_sync, &z4_iso, &z4_09] {
        m.verify_algebra();
        sync_comparison.push(m.measure_all(main_n_q, e2, 1.0));
    }

    // Pure 12-root Null-Cone QCA stencil scan over lambda_vert.
    let lams: &[f64] = if smoke {
        &[0.50]
    } else {
        &[0.25, 0.50, 0.75, 1.00]
    };
    let mut null_cone_lambda_scan = Vec::with_capacity(lams.len());
    for &lv in lams {
        let qca =
            LatticeQedModel::build_null_cone_qca(&format!("NullQCA-lv{lv:.2}"), m_bare, 1.0, lv);
        qca.verify_algebra();
        null_cone_lambda_scan.push(qca.measure_all(main_n_q, e2, 1.0));
    }

    // Null-Cone QCA quadrature convergence (up to n_q = 24 in full mode).
    let conv_nqs: &[usize] = if smoke { &[8, 12] } else { &[16, 20, 24] };
    let qca_mid = LatticeQedModel::build_null_cone_qca("NullQCA-lv0.50", m_bare, 1.0, 0.50);
    let mut null_cone_convergence = Vec::with_capacity(conv_nqs.len());
    for &nq in conv_nqs {
        null_cone_convergence.push(qca_mid.measure_all(nq, e2, 1.0));
    }

    // Zero-momentum Hessian spectrum proving the 2-mode linear-dependence gauge obstruction.
    let qca_no_vert = LatticeQedModel::build_null_cone_qca("NullQCA-lv0.00", m_bare, 1.0, 0.0);
    let para_eigs = qca_no_vert.zero_momentum_gauge_eigenvalues();
    let vert_eigs = qca_mid.zero_momentum_gauge_eigenvalues();
    let d4_eigs = d4_iso.zero_momentum_gauge_eigenvalues();
    let count_zeros = |v: &[f64]| v.iter().filter(|&&x| x.abs() < 1e-12).count();
    let null_cone_spectrum = NullConeSpectrumCheck {
        parallelogram_only_zero_modes: count_zeros(&para_eigs),
        parallelogram_only_eigs: para_eigs,
        vertical_diamond_lv05_zero_modes: count_zeros(&vert_eigs),
        vertical_diamond_lv05_eigs: vert_eigs,
        d4_12link_zero_modes: count_zeros(&d4_eigs),
        d4_12link_min_redundant_eig: d4_eigs[4],
    };

    Pillar1CellularQed {
        alpha_em: ALPHA_EM_LOW,
        e_squared: clean_zero(e2),
        bare_mass: m_bare,
        main_n_q,
        continuum_pi_slope,
        continuum_pi_target: clean_zero(1.0 / (12.0 * PI * PI)),
        continuum_sigma_slope,
        continuum_sigma_target: clean_zero(1.0 / (16.0 * PI * PI)),
        d4_iso_algebra,
        d4_iso_control,
        d4_anisotropic_scan,
        slope_dc_gamma_dxi,
        slope_dc_e_dxi,
        slope_diff_dxi,
        tadpole_to_photon_ratio_xi09,
        gauge_param_rows,
        sync_comparison,
        null_cone_lambda_scan,
        null_cone_convergence,
        null_cone_spectrum,
    }
}
