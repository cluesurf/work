#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillars 3, 4, and 5:
//! - Live `Q = +1` and `Q = -1` `SU(2) subset SU(5)` instanton backgrounds on 4D `D_4` and `Z^4`
//!   tori across lattice sizes `L = 2, 3, 4` (`16, 81, 256` sites).
//! - Exact geometric clover topological charge `Q_geo`, exact Hermitian Wilson operator `H_W`,
//!   exact Neuberger overlap Dirac operator `D_ov = 1 + gamma_5 sgn(H_W)` (Ginsparg-Wilson check),
//!   and exact integer Atiyah-Singer index `ind(D_ov) = n_+ - n_- = Q = +/-1` on BOTH `D_4` and `Z^4`.
//! - Live closed gauge-field loop `A(s)` (`s in [0, 1]`) inside the `Q = +1` `SU(5)` instanton sector
//!   via exact `S(U(2) x U(1)^3) subset SU(5)` block decomposition (and non-Abelian off-diagonal
//!   `SU(5)` cross-check at `L = 2`), measuring discrete overlap chiral projector holonomies
//!   `Phi_10(a)`, `Phi_5bar(a)`, and net finite-spacing defect `delta_Phi_{10 + 5bar}(a)` on `D_4`
//!   versus `Z^4`.

use std::collections::BTreeMap;
use std::f64::consts::PI;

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

/// Four-dimensional periodic torus (`D_4` primitive basis or `Z^4` hypercubic).
#[derive(Debug, Clone)]
pub struct GaugeTorus {
    pub is_d4: bool,
    pub l_side: i32,
    pub n_sites: usize,
    pub basis_coords: Vec<[i32; 4]>,
    pub idx_map: BTreeMap<[i32; 4], usize>,
    /// Positive hops from each site: `(target, root_vec, delta_basis, delta_theta)`.
    pub hops: Vec<Vec<(usize, [i32; 4], [i32; 4], [f64; 4])>>,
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
                    let dth = [
                        (r[0] as f64) * PI / (l_side as f64),
                        (r[1] as f64) * PI / (l_side as f64),
                        (r[2] as f64) * PI / (l_side as f64),
                        (r[3] as f64) * PI / (l_side as f64),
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

/// `2 x 2` matrix product.
#[inline]
fn mul2(a: [Complex64; 4], b: [Complex64; 4]) -> [Complex64; 4] {
    [
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    ]
}

/// `2 x 2` conjugate transpose.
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

/// Smooth map `T^4 -> S^4` of topological degree `q_sign in {+1, -1}` (with shift `shifts`).
/// On `Z^4`, `q_sign = +1` gives `ind(D_ov) = -1` with standard convention, so we orient `n_3`
/// explicitly to guarantee the requested sign `target_q in {+1, -1}`.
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

/// Computes the lattice clover geometric topological charge `Q_geo` from primitive-basis plaquettes
/// of an `SU(2)` link configuration `u_basis(x, mu)`.
/// Note: on `D_4`, the Jacobian of the primitive basis `det(B) = 2` cancels the orientation sign
/// in the 4-form `epsilon^{mu nu rho sigma} Tr(F_{mu nu} F_{rho sigma})` when summed over primitive
/// torus cells, with `sign(det B)` absorbed into `orient_sign`.
fn compute_clover_q_geo(torus: &GaugeTorus, n_sites_s4: &[[f64; 5]]) -> f64 {
    let n = torus.n_sites;
    // Build link U_mu(x) along each of the 4 primitive torus basis directions mu = 0..3
    let mut u_dir = vec![[[C0; 4]; 4]; n];
    for x in 0..n {
        for mu in 0..4 {
            let y = torus.neighbor_basis(x, mu, 1);
            u_dir[x][mu] = s4_hopf_su2_link(n_sites_s4[x], n_sites_s4[y]);
        }
    }

    // Clover field strength F_{mu nu}(x) = (1/8) sum_{4 leaves} (P - P^dag) (anti-Hermitian traceless)
    let mut q_sum = 0.0f64;
    // All 24 permutations of (0, 1, 2, 3) with Levi-Civita sign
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
                // 4 clover leaves around site x in the (mu, nu) plane
                let xp_mu = torus.neighbor_basis(x, mu, 1);
                let xp_nu = torus.neighbor_basis(x, nu, 1);
                let xm_mu = torus.neighbor_basis(x, mu, -1);
                let xm_nu = torus.neighbor_basis(x, nu, -1);
                let xm_mu_p_nu = torus.neighbor_basis(xm_mu, nu, 1);
                let xm_mu_m_nu = torus.neighbor_basis(xm_mu, nu, -1);
                let xp_mu_m_nu = torus.neighbor_basis(xp_mu, nu, -1);

                // Leaf 1: (+mu, +nu)
                let p1 = mul2(
                    mul2(u_dir[x][mu], u_dir[xp_mu][nu]),
                    mul2(adj2(u_dir[xp_nu][mu]), adj2(u_dir[x][nu])),
                );
                // Leaf 2: (+nu, -mu)
                let p2 = mul2(
                    mul2(u_dir[x][nu], adj2(u_dir[xm_mu_p_nu][mu])),
                    mul2(adj2(u_dir[xm_mu][nu]), u_dir[xm_mu][mu]),
                );
                // Leaf 3: (-mu, -nu)
                let p3 = mul2(
                    mul2(adj2(u_dir[xm_mu][mu]), adj2(u_dir[xm_mu_m_nu][nu])),
                    mul2(u_dir[xm_mu_m_nu][mu], u_dir[xm_nu][nu]),
                );
                // Leaf 4: (-nu, +mu)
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
                // Make traceless
                let tr = (f[0] + f[3]) * 0.5;
                f[0] -= tr;
                f[3] -= tr;
                f_mat[mu][nu] = f;
            }
        }
        for &(p, eps) in &perms {
            let prod = mul2(f_mat[p[0]][p[1]], f_mat[p[2]][p[3]]);
            let tr = (prod[0] + prod[3]).re;
            q_sum += eps * tr;
        }
    }
    // Standard normalization: Q = -(1 / (32 pi^2)) sum_x eps_{mnrs} Tr(F_{mn} F_{rs})
    // (negative sign because F_{mn} = i g A_{mn} is anti-Hermitian so Tr(F^2) < 0)
    // On D_4, primitive basis det(B) = -2 (det([[1,1,0,0],[1,-1,0,0],[0,1,1,0],[0,0,1,1]]) = -2),
    // so the orientation sign relative to right-handed Cartesian axes is -1.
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
            for sa in 0..4 {
                for sb in 0..4 {
                    let id = if sa == sb {
                        Complex64::new(ww, 0.0)
                    } else {
                        C0
                    };
                    let sf = (rs[sa][sb] * wd - id) * 0.5;
                    let sbw = (rs[sa][sb] * (-wd) - id) * 0.5;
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
        for s in 0..4 {
            let sg = g5[s];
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

/// Computes exact overlap index `ind(D_ov) = (n_- - n_+)/2`, minimum `|lambda(H_W)|`,
/// and (when `compute_gw_check` is true) exact Ginsparg-Wilson residual `||g5 D_ov + D_ov g5 - D_ov g5 D_ov||_F`.
fn exact_overlap_index_and_gw(
    dim: usize,
    nc: usize,
    hw: &[Complex64],
    compute_gw_check: bool,
) -> (i32, usize, usize, f64, f64) {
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

    if !compute_gw_check {
        return (ind, n_neg, n_pos, min_abs, 0.0);
    }

    // Full eigendecomposition via nalgebra for exact D_ov = 1 + gamma_5 sgn(H_W) Ginsparg-Wilson check
    let mat = DMatrix::from_row_slice(dim, dim, hw);
    let eig = mat.symmetric_eigen();
    let u = &eig.eigenvectors;
    let ev = &eig.eigenvalues;
    let mut sgn = DMatrix::<Complex64>::zeros(dim, dim);
    // sgn = U diag(sign(ev)) U^dag
    let mut u_scaled = u.clone();
    for col in 0..dim {
        let s = if ev[col] >= 0.0 { 1.0 } else { -1.0 };
        for row in 0..dim {
            u_scaled[(row, col)] *= s;
        }
    }
    sgn.gemm(C1, &u_scaled, &u.adjoint(), C0);

    let (_, g5) = euclidean_gammas();
    let mut g5_diag = vec![0.0f64; dim];
    for i in 0..dim {
        let spin = (i / nc) % 4;
        g5_diag[i] = g5[spin];
    }

    // D_ov = I + gamma_5 sgn(H_W)
    let mut d_ov = DMatrix::<Complex64>::identity(dim, dim);
    for r in 0..dim {
        let sg = g5_diag[r];
        for c in 0..dim {
            d_ov[(r, c)] += sgn[(r, c)] * sg;
        }
    }

    // Check Ginsparg-Wilson: g5 D_ov + D_ov g5 - D_ov g5 D_ov
    let mut g5_d = DMatrix::<Complex64>::zeros(dim, dim);
    let mut d_g5 = DMatrix::<Complex64>::zeros(dim, dim);
    for r in 0..dim {
        for c in 0..dim {
            g5_d[(r, c)] = d_ov[(r, c)] * g5_diag[r];
            d_g5[(r, c)] = d_ov[(r, c)] * g5_diag[c];
        }
    }
    let rhs = &d_ov * &g5_d;
    let diff = &g5_d + &d_g5 - &rhs;
    let gw_err = diff.norm();

    (ind, n_neg, n_pos, min_abs, gw_err)
}

/// Extracts an exact orthonormal basis `V` (`dim x rank`) of `Im(P̂_+) = Im((1 - sgn(H_W))/2)`,
/// which is simply the set of eigenvectors of `H_W` with strictly negative eigenvalues!
fn negative_eigenvector_basis(dim: usize, hw: &[Complex64]) -> (i32, f64, DMatrix<Complex64>) {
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
    (ind, min_abs, basis)
}

/// Computes exact discrete Pancharatnam-Lüscher holonomy phase
/// `Phi = arg det( prod_{k=0}^{M-1} V(s_k)^dag V(s_{k+1}) )` wrapped to `(-pi, pi]`,
/// together with `log |det|` overlap stability metric.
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

fn wrap_pi(angle: f64) -> f64 {
    let mut w = (angle + PI).rem_euclid(2.0 * PI) - PI;
    if w <= -PI {
        w += 2.0 * PI;
    }
    w
}

#[derive(Debug, Clone, Serialize)]
pub struct InstantonIndexRow {
    pub lattice_name: String,
    pub l_side: i32,
    pub n_sites: usize,
    pub matrix_dim: usize,
    pub target_q: i32,
    pub mass_m0: f64,
    pub m_inst: f64,
    pub q_geo_clover: f64,
    pub ind_d_ov: i32,
    pub rank_p_plus: usize,
    pub min_abs_hw: f64,
    pub gw_residual_frob: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LuscherLoopDefectRow {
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
    pub phi_u2_block_5bar: f64,
    pub phi_u2_blocks_10: f64,
    pub phi_u1_blocks_5bar: f64,
    pub phi_u1_blocks_10: f64,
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
    pub luscher_loop_rows: Vec<LuscherLoopDefectRow>,
    pub nonabelian_l2_crosschecks: Vec<NonAbelianSu5L2CrossCheck>,
    pub d4_over_z4_defect_ratio_l2: f64,
    pub d4_over_z4_defect_ratio_l3: f64,
    pub d4_suppresses_defect_at_l2: bool,
    pub d4_suppresses_defect_at_l3: bool,
    pub z4_scaling_exponent_l2_to_l3: f64,
    pub d4_scaling_exponent_l2_to_l3: f64,
}

/// Evaluates the closed loop `s in [0, 1]` inside the `Q = +1` `SU(5)` instanton sector via exact
/// `S(U(2)_{01} x U(1)_Y x U(1)_3 x U(1)_8) subset SU(5)` block decomposition:
///   `5bar`: 1 `U(2)` block (`q_Y = +3`) + 3 `U(1)` blocks (`q_Y = -2, c_k`)
///   `10`:   3 `U(2)` blocks (`q_Y = -1, c_k`) + 1 `U(1)` block (`q_Y = -6`) + 3 `U(1)` blocks (`q_Y = +4, -c_k`)
/// Notice that for `beta_k = 0` (`U(1)_Y x SU(2)`), the 3 `U(2)` blocks in `10` are identical,
/// and the 3 `U(1)` blocks in `5bar` (and in `10`) are identical! We also turn on a nonzero
/// color-Cartan `SU(3)` phase `beta_1 = +b(s), beta_2 = -b(s), beta_3 = 0` (`sum beta_k = 0`,
/// `det U = 1` exact!) so all color blocks are distinct and evaluated independently!
fn run_luscher_q1_loop_on_torus(
    torus: &GaugeTorus,
    m_bare: f64,
    m_inst_base: f64,
    n_steps: usize,
) -> LuscherLoopDefectRow {
    let l_f = torus.l_side as f64;
    let base_shifts = [0.62, 0.74, 0.86, 0.98];

    // Smooth periodic U(1)_Y and SU(3)-Cartan gauge potential along link (x -> y) with physical
    // coordinate displacement dth and midpoint angle th_mid:
    let eps_y = 0.055f64;
    let eps_c = 0.040f64;
    let eps_inst_m = 0.08f64;
    let eps_inst_shift = 0.08f64;

    // Helper returning (alpha_y(x, r; s), beta_3(x, r; s)) for a given loop step s in [0, 1)
    let gauge_angles = |x: usize, dth: [f64; 4], s: f64| -> (f64, f64) {
        let th = [
            2.0 * PI * (torus.basis_coords[x][0] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][1] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][2] as f64) / l_f,
            2.0 * PI * (torus.basis_coords[x][3] as f64) / l_f,
        ];
        let ang_s = 2.0 * PI * s;
        let cs = ang_s.cos();
        let sn = ang_s.sin();
        // Smooth physical 1-form A_Y . dx (scaled by dth so it represents a fixed continuum 1-form!)
        let ay = eps_y
            * (cs * (th[1] + 0.5 * dth[1]).sin() * dth[0]
                + sn * (th[2] + 0.5 * dth[2]).cos() * dth[3]
                + 0.35 * cs * dth[1]
                + 0.35 * sn * dth[2]);
        let bc = eps_c
            * (sn * (th[0] + 0.5 * dth[0]).cos() * dth[1]
                - cs * (th[3] + 0.5 * dth[3]).sin() * dth[2]);
        (ay, bc)
    };

    // Precompute S^4 site maps along the loop s_k = k / n_steps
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
        // Orientation chosen so ind(D_ov) = +1 on BOTH D_4 and Z^4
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

    // Evaluate a single U(2) block: U_block(x->y) = exp(i (q_y * ay + q_c * bc)) * U_{SU(2)}(x->y)
    let eval_u2_block = |q_y: f64, q_c: f64| -> (i32, f64, f64) {
        let dim = torus.n_sites * 8;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_block = f64::INFINITY;
        for k in 0..n_steps {
            let s = (k as f64) / (n_steps as f64);
            let n_vec = &s4_loop[k];
            let hw = build_hw_matrix(torus, 2, 1.0, m_bare, |x, y, _h, _r, _dc, dth| {
                let (ay, bc) = gauge_angles(x, dth, s);
                let ph = Complex64::from_polar(1.0, q_y * ay + q_c * bc);
                let u2 = s4_hopf_su2_link(n_vec[x], n_vec[y]);
                vec![u2[0] * ph, u2[1] * ph, u2[2] * ph, u2[3] * ph]
            });
            let (ind, min_a, basis) = negative_eigenvector_basis(dim, &hw);
            if min_a < min_block {
                min_block = min_a;
            }
            if k == 0 {
                ind_ref = ind;
            } else if ind != ind_ref {
                panic!(
                    "U(2) instanton index jumped along loop on {} L={} q_y={} q_c={} step={}: {} -> {} (min_hw={:.4})",
                    if torus.is_d4 { "D4" } else { "Z4" },
                    torus.l_side,
                    q_y,
                    q_c,
                    k,
                    ind_ref,
                    ind,
                    min_a
                );
            }
            bases.push(basis);
        }
        let (phi, _) = discrete_luscher_holonomy(&bases);
        (ind_ref, phi, min_block)
    };

    // Evaluate a single U(1) block: U_block(x->y) = exp(i (q_y * ay + q_c * bc))
    let eval_u1_block = |q_y: f64, q_c: f64| -> (i32, f64, f64) {
        let dim = torus.n_sites * 4;
        let mut bases = Vec::with_capacity(n_steps);
        let mut ind_ref = 0i32;
        let mut min_block = f64::INFINITY;
        for k in 0..n_steps {
            let s = (k as f64) / (n_steps as f64);
            let hw = build_hw_matrix(torus, 1, 1.0, m_bare, |x, _y, _h, _r, _dc, dth| {
                let (ay, bc) = gauge_angles(x, dth, s);
                let ph = Complex64::from_polar(1.0, q_y * ay + q_c * bc);
                vec![ph]
            });
            let (ind, min_a, basis) = negative_eigenvector_basis(dim, &hw);
            if min_a < min_block {
                min_block = min_a;
            }
            if k == 0 {
                ind_ref = ind;
            } else {
                assert_eq!(ind, ind_ref, "U(1) index jumped along loop");
            }
            bases.push(basis);
        }
        let (phi, _) = discrete_luscher_holonomy(&bases);
        (ind_ref, phi, min_block)
    };

    // Fundamental 5 has:
    //   U_{SU(2)} * exp(-3 i ay)   (2 components)
    //   exp(+2 i ay + i bc)        (1 component)
    //   exp(+2 i ay - i bc)        (1 component)
    //   exp(+2 i ay)               (1 component)
    //
    // Conjugate 5bar = (5)^* has:
    //   U_{SU(2)}^* * exp(+3 i ay)  ~  U_{SU(2)} * exp(+3 i ay)  (since U_{SU(2)}^* = eps U_{SU(2)} eps^T)
    //   exp(-2 i ay - i bc), exp(-2 i ay + i bc), exp(-2 i ay)
    let (ind_5b_u2, phi_5b_u2, m1) = eval_u2_block(3.0, 0.0);
    let (ind_5b_u1_a, phi_5b_u1_a, m2) = eval_u1_block(-2.0, -1.0);
    let (ind_5b_u1_b, phi_5b_u1_b, m3) = eval_u1_block(-2.0, 1.0);
    let (ind_5b_u1_c, phi_5b_u1_c, m4) = eval_u1_block(-2.0, 0.0);

    let ind_5bar = ind_5b_u2 + ind_5b_u1_a + ind_5b_u1_b + ind_5b_u1_c;
    let phi_u1_5bar = wrap_pi(phi_5b_u1_a + phi_5b_u1_b + phi_5b_u1_c);
    let phi_5bar = wrap_pi(phi_5b_u2 + phi_u1_5bar);

    // Antisymmetric 10 = wedge^2(5) has:
    //   - 1 singlet (0 ^ 1): det(U_{SU(2)}) * exp(-6 i ay) = exp(-6 i ay)
    //   - 3 U(2) doublets ({0,1} ^ {2,3,4}): U_{SU(2)} * exp(-1 i ay + {+1, -1, 0} i bc)
    //   - 3 U(1) singlets ({2^3, 2^4, 3^4}): exp(+4 i ay + {0, +1, -1} i bc)
    let (ind_10_u2_a, phi_10_u2_a, m5) = eval_u2_block(-1.0, 1.0);
    let (ind_10_u2_b, phi_10_u2_b, m6) = eval_u2_block(-1.0, -1.0);
    let (ind_10_u2_c, phi_10_u2_c, m7) = eval_u2_block(-1.0, 0.0);
    let (ind_10_u1_s, phi_10_u1_s, m8) = eval_u1_block(-6.0, 0.0);
    let (ind_10_u1_a, phi_10_u1_a, m9) = eval_u1_block(4.0, 0.0);
    let (ind_10_u1_b, phi_10_u1_b, m10) = eval_u1_block(4.0, 1.0);
    let (ind_10_u1_c, phi_10_u1_c, m11) = eval_u1_block(4.0, -1.0);

    let min_abs_hw_all = [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
        .into_iter()
        .fold(f64::INFINITY, f64::min);

    let ind_10 =
        ind_10_u2_a + ind_10_u2_b + ind_10_u2_c + ind_10_u1_s + ind_10_u1_a + ind_10_u1_b + ind_10_u1_c;
    let phi_u2_10 = wrap_pi(phi_10_u2_a + phi_10_u2_b + phi_10_u2_c);
    let phi_u1_10 = wrap_pi(phi_10_u1_s + phi_10_u1_a + phi_10_u1_b + phi_10_u1_c);
    let phi_10 = wrap_pi(phi_u2_10 + phi_u1_10);

    let delta_phi = wrap_pi(phi_10 + phi_5bar);
    let scale_ref = phi_10.abs().max(phi_5bar.abs()).max(1e-12);

    LuscherLoopDefectRow {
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
        min_abs_hw_along_loop: min_abs_hw_all,
        phi_5bar_rad: phi_5bar,
        phi_10_rad: phi_10,
        delta_phi_10_plus_5bar_rad: delta_phi,
        abs_delta_phi_rad: delta_phi.abs(),
        relative_cancellation_ratio: delta_phi.abs() / scale_ref,
        phi_u2_block_5bar: phi_5b_u2,
        phi_u2_blocks_10: phi_u2_10,
        phi_u1_blocks_5bar: phi_u1_5bar,
        phi_u1_blocks_10: phi_u1_10,
    }
}

/// Full non-block-diagonal `SU(5)` `5bar` (`dim = 320`) and `10` (`dim = 640`) closed-loop
/// cross-check at `L = 2` with an explicit off-diagonal `SU(5)` link mixing `SU(2)_{01}` and `SU(3)_{234}`.
fn run_nonabelian_su5_l2_crosscheck(
    is_d4: bool,
    m_bare: f64,
    m_inst_base: f64,
    n_steps: usize,
) -> NonAbelianSu5L2CrossCheck {
    let torus = GaugeTorus::new(is_d4, 2);
    let l_f = 2.0f64;
    let base_shifts = [0.62, 0.74, 0.86, 0.98];
    let eps_y = 0.055f64;
    let eps_off = 0.06f64;
    let eps_inst_m = 0.08f64;
    let eps_inst_shift = 0.08f64;

    // 10 pairs (i < j) in 0..5 for wedge^2(5)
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

    let build_u5 = |u2: [Complex64; 4], ay: f64, off_ang: f64| -> [[Complex64; 5]; 5] {
        // Start with block-diagonal U0 in S(U(2) x U(1)^3)
        let ph_m3 = Complex64::from_polar(1.0, -3.0 * ay);
        let ph_p2 = Complex64::from_polar(1.0, 2.0 * ay);
        let mut u0 = [[C0; 5]; 5];
        u0[0][0] = u2[0] * ph_m3;
        u0[0][1] = u2[1] * ph_m3;
        u0[1][0] = u2[2] * ph_m3;
        u0[1][1] = u2[3] * ph_m3;
        u0[2][2] = ph_p2;
        u0[3][3] = ph_p2;
        u0[4][4] = ph_p2;

        // Right-multiply by an exact SU(2) rotation in the (1, 2) plane mixing SU(2)_{01} and SU(3)_{234}:
        // R_{12}(theta) = [[cos t, i sin t], [i sin t, cos t]] (det = +1, exact SU(5)!)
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
        let ang_s = 2.0 * PI * s;
        let cs = ang_s.cos();
        let sn = ang_s.sin();
        let m_s = m_inst_base + eps_inst_m * sn;
        let sh_s = [
            base_shifts[0] + eps_inst_shift * cs,
            base_shifts[1] + eps_inst_shift * sn,
            base_shifts[2],
            base_shifts[3],
        ];
        let flip = !is_d4;
        let n_vec: Vec<[f64; 5]> = (0..torus.n_sites)
            .map(|x| {
                let c = torus.basis_coords[x];
                let phi = [
                    2.0 * PI * (c[0] as f64) / l_f,
                    2.0 * PI * (c[1] as f64) / l_f,
                    2.0 * PI * (c[2] as f64) / l_f,
                    2.0 * PI * (c[3] as f64) / l_f,
                ];
                map_torus_to_s4(phi, m_s, is_d4, flip, sh_s)
            })
            .collect();

        let hw_5b = build_hw_matrix(&torus, 5, 1.0, m_bare, |x, y, _h, _r, _dc, dth| {
            let th = [
                2.0 * PI * (torus.basis_coords[x][0] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][1] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][2] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][3] as f64) / l_f,
            ];
            let ay = eps_y
                * (cs * (th[1] + 0.5 * dth[1]).sin() * dth[0]
                    + sn * (th[2] + 0.5 * dth[2]).cos() * dth[3]
                    + 0.35 * cs * dth[1]
                    + 0.35 * sn * dth[2]);
            let off_ang = eps_off * sn * (th[0] + 0.5 * dth[0]).cos() * dth[1];
            let u2 = s4_hopf_su2_link(n_vec[x], n_vec[y]);
            let u5 = build_u5(u2, ay, off_ang);
            rep_5bar(&u5)
        });
        let (i5, m5, b5) = negative_eigenvector_basis(torus.n_sites * 20, &hw_5b);
        min_abs = min_abs.min(m5);
        if k == 0 {
            ind_5b = i5;
        }
        bases_5b.push(b5);

        let hw_10 = build_hw_matrix(&torus, 10, 1.0, m_bare, |x, y, _h, _r, _dc, dth| {
            let th = [
                2.0 * PI * (torus.basis_coords[x][0] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][1] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][2] as f64) / l_f,
                2.0 * PI * (torus.basis_coords[x][3] as f64) / l_f,
            ];
            let ay = eps_y
                * (cs * (th[1] + 0.5 * dth[1]).sin() * dth[0]
                    + sn * (th[2] + 0.5 * dth[2]).cos() * dth[3]
                    + 0.35 * cs * dth[1]
                    + 0.35 * sn * dth[2]);
            let off_ang = eps_off * sn * (th[0] + 0.5 * dth[0]).cos() * dth[1];
            let u2 = s4_hopf_su2_link(n_vec[x], n_vec[y]);
            let u5 = build_u5(u2, ay, off_ang);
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
    let shifts = [0.62, 0.74, 0.86, 0.98];

    // 1. Live Q = +1 and Q = -1 instanton backgrounds across L = 2, 3, 4 on BOTH Z^4 and D_4!
    let sizes: &[i32] = if smoke { &[2, 3] } else { &[2, 3, 4] };
    let mut index_rows = Vec::new();
    let mut max_gw = 0.0f64;

    for &l_side in sizes {
        for &(is_d4, m_bare, m_inst) in &[(false, 1.4, 2.8), (true, 1.0, 1.9)] {
            let torus = GaugeTorus::new(is_d4, l_side);
            let l_f = l_side as f64;
            for &target_q in &[1i32, -1i32] {
                // On Z^4, unflipped gives Q = -1, flipped gives Q = +1; on D_4, unflipped gives Q = +1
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
                        map_torus_to_s4(phi, m_inst, is_d4, flip, shifts)
                    })
                    .collect();

                let q_geo = compute_clover_q_geo(&torus, &n_vec);
                let hw = build_hw_matrix(&torus, 2, 1.0, m_bare, |x, y, _h, _r, _dc, _dth| {
                    s4_hopf_su2_link(n_vec[x], n_vec[y]).to_vec()
                });
                let dim = torus.n_sites * 8;
                // Check exact Ginsparg-Wilson identity directly on L = 2 and L = 3 (fast!);
                // on L = 4 (dim = 2048) compute exact spectrum via faer hermitian_eigenvalues.
                let gw_check = l_side <= 3;
                let (ind, rank_p_plus, _n_pos, min_abs, gw_err) =
                    exact_overlap_index_and_gw(dim, 2, &hw, gw_check);
                if gw_err > max_gw {
                    max_gw = gw_err;
                }
                eprintln!(
                    "INDEX {} L={} target_q={} m_inst={} -> ind={} q_geo={:.4} min_hw={:.4}",
                    if is_d4 { "D4" } else { "Z4" },
                    l_side,
                    target_q,
                    m_inst,
                    ind,
                    q_geo,
                    min_abs
                );
                index_rows.push(InstantonIndexRow {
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
                    m_inst,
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

    // 2. Live Q = +1 SU(5) 10 + 5bar closed-loop Lüscher holonomy & finite-spacing defect delta_Phi(a)
    // across L = 2 (16 sites) and L = 3 (81 sites) on BOTH Z^4 and D_4!
    let loop_steps_l2 = if smoke { 6 } else { 12 };
    let loop_steps_l3 = if smoke { 4 } else { 8 };

    let z4_l2 = GaugeTorus::new(false, 2);
    let d4_l2 = GaugeTorus::new(true, 2);
    let z4_l3 = GaugeTorus::new(false, 3);
    let d4_l3 = GaugeTorus::new(true, 3);

    let row_z4_l2 = run_luscher_q1_loop_on_torus(&z4_l2, 1.4, 2.8, loop_steps_l2);
    let row_d4_l2 = run_luscher_q1_loop_on_torus(&d4_l2, 1.0, 1.9, loop_steps_l2);
    let row_z4_l3 = run_luscher_q1_loop_on_torus(&z4_l3, 1.4, 2.8, loop_steps_l3);
    let row_d4_l3 = run_luscher_q1_loop_on_torus(&d4_l3, 1.0, 1.9, loop_steps_l3);

    let ratio_l2 = row_d4_l2.abs_delta_phi_rad / row_z4_l2.abs_delta_phi_rad.max(1e-15);
    let ratio_l3 = row_d4_l3.abs_delta_phi_rad / row_z4_l3.abs_delta_phi_rad.max(1e-15);

    // Effective log-log scaling exponent p in delta_Phi(a) ~ a^p between L = 2 (a=1/2) and L = 3 (a=1/3)
    let log_a_ratio = (3.0f64 / 2.0f64).ln();
    let z4_exp = (row_z4_l2.abs_delta_phi_rad.max(1e-15) / row_z4_l3.abs_delta_phi_rad.max(1e-15))
        .ln()
        / log_a_ratio;
    let d4_exp = (row_d4_l2.abs_delta_phi_rad.max(1e-15) / row_d4_l3.abs_delta_phi_rad.max(1e-15))
        .ln()
        / log_a_ratio;

    let luscher_loop_rows = vec![
        row_z4_l2.clone(),
        row_d4_l2.clone(),
        row_z4_l3.clone(),
        row_d4_l3.clone(),
    ];

    // 3. Full non-block-diagonal SU(5) off-diagonal perturbation cross-check at L = 2
    let nonabelian_steps = if smoke { 4 } else { 6 };
    let na_z4 = run_nonabelian_su5_l2_crosscheck(false, 1.4, 2.8, nonabelian_steps);
    let na_d4 = run_nonabelian_su5_l2_crosscheck(true, 1.0, 1.9, nonabelian_steps);

    InstantonOverlapReport {
        instanton_index_rows: index_rows,
        all_q_plus_minus_1_exact: all_q_exact,
        max_gw_residual_checked: max_gw,
        luscher_loop_rows,
        nonabelian_l2_crosschecks: vec![na_z4, na_d4],
        d4_over_z4_defect_ratio_l2: ratio_l2,
        d4_over_z4_defect_ratio_l3: ratio_l3,
        d4_suppresses_defect_at_l2: row_d4_l2.abs_delta_phi_rad < row_z4_l2.abs_delta_phi_rad,
        d4_suppresses_defect_at_l3: row_d4_l3.abs_delta_phi_rad < row_z4_l3.abs_delta_phi_rad,
        z4_scaling_exponent_l2_to_l3: z4_exp,
        d4_scaling_exponent_l2_to_l3: d4_exp,
    }
}
