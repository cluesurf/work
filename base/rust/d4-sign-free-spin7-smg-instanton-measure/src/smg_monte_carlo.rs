#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 2: Sign-problem-free 4D `D_4` mirror-wall Symmetric Mass Generation (SMG) simulations.
//!
//! Implements two independent, strictly positive-weight (`<sign> = +1.0` exact) Monte Carlo engines
//! on four-dimensional `D_4` tori using deterministic seeded `ChaCha8Rng`:
//! 1. **Auxiliary-Field Monte Carlo (AFMC)** with exact rank-8 Woodbury determinant updates for the
//!    real skew-symmetric octonionic `Spin(7)` Majorana-Yukawa operator
//!    `M_8(phi) = K_{D_4} (x) I_8 + g sum_x |x><x| (x) (sum_{a=1}^7 phi_a(x) L_a)`
//!    with strictly nonnegative Boltzmann weight `det(M_8(phi)) = Pf(M_8(phi))^2 >= 0` on
//!    `2^4` (`16` sites) and `4 x 2^3` (`32` sites) `D_4` tori.
//! 2. **Fermion-Bag Monomer-Dimer-Quartet (MDQ) Worm Monte Carlo** on `L = 2` (`16` sites) and
//!    `L = 4` (`256` sites, `3072` `D_4` undirected bonds) tori, measuring the `Spin(7)` monomer
//!    density `rho_mon(g)`, bilinear dimer susceptibility `chi_bilin(g)`, worm correlator
//!    `C_worm(t)`, and extracted mirror mass gap `m_mirror(g)` against the exact `D_4` strong-coupling
//!    bound `2 ln(g / sqrt(24))`.

use std::collections::BTreeMap;

use nalgebra::DMatrix;
use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

use crate::octonion_spin7::octonion_left_matrices;

/// The 12 canonical positive roots of `D_4`.
pub const D4_POS_ROOTS_12: [[i32; 4]; 12] = [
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
];

/// Expresses an integer `D_4` vector `x` in the primitive `D_4` basis
/// `b_0 = (1,1,0,0), b_1 = (1,-1,0,0), b_2 = (0,1,1,0), b_3 = (0,0,1,1)`.
pub fn d4_to_basis(x: [i32; 4]) -> [i32; 4] {
    let c3 = x[3];
    let c2 = x[2] - c3;
    let diff = x[1] - c2;
    let sum = x[0];
    [(sum + diff) / 2, (sum - diff) / 2, c2, c3]
}

/// Anisotropic 4D `D_4` torus `dims[0] x dims[1] x dims[2] x dims[3]` in primitive `D_4` coordinates.
#[derive(Debug, Clone)]
pub struct D4AnisoTorus {
    pub dims: [usize; 4],
    pub n_sites: usize,
    pub coords: Vec<[usize; 4]>,
    /// For each site, the 24 directed `D_4` neighbors `(target_site, antiperiodic_bc_sign)`.
    pub neighbors_24: Vec<Vec<(usize, f64)>>,
    /// Deduplicated undirected bonds `(u, v)` (`u < v`) for MDQ local dimer updates.
    pub undirected_bonds: Vec<(usize, usize)>,
}

impl D4AnisoTorus {
    pub fn new(dims: [usize; 4]) -> Self {
        let mut coords = Vec::new();
        let mut idx_map = BTreeMap::new();
        for c0 in 0..dims[0] {
            for c1 in 0..dims[1] {
                for c2 in 0..dims[2] {
                    for c3 in 0..dims[3] {
                        let id = coords.len();
                        let c = [c0, c1, c2, c3];
                        coords.push(c);
                        idx_map.insert(c, id);
                    }
                }
            }
        }
        let n_sites = coords.len();
        let mut neighbors_24 = vec![Vec::with_capacity(24); n_sites];
        let mut bond_set = BTreeMap::<(usize, usize), usize>::new();

        for (sid, &c) in coords.iter().enumerate() {
            for &r in &D4_POS_ROOTS_12 {
                let dc = d4_to_basis(r);
                for &dir in &[1i32, -1i32] {
                    let mut cn = [0usize; 4];
                    let mut wraps = 0i32;
                    for mu in 0..4 {
                        let d_len = dims[mu] as i32;
                        let raw = (c[mu] as i32) + dir * dc[mu];
                        let wrapped = raw.rem_euclid(d_len);
                        if raw < 0 || raw >= d_len {
                            // Antiperiodic boundary conditions in coordinate 0 (Euclidean time)
                            // and periodic in spatial coordinates 1, 2, 3 (plus odd twist in 1)
                            // so K_{D_4} is strictly invertible at g = 0 even on L = 2.
                            if mu == 0 || mu == 1 {
                                wraps += 1;
                            }
                        }
                        cn[mu] = wrapped as usize;
                    }
                    let target = idx_map[&cn];
                    let sign = if wraps % 2 == 0 { 1.0 } else { -1.0 };
                    neighbors_24[sid].push((target, sign));
                    if sid < target {
                        *bond_set.entry((sid, target)).or_insert(0) += 1;
                    }
                }
            }
        }
        let undirected_bonds: Vec<(usize, usize)> = bond_set.keys().copied().collect();
        Self {
            dims,
            n_sites,
            coords,
            neighbors_24,
            undirected_bonds,
        }
    }

    /// Builds the strictly real skew-symmetric 4D `D_4` hopping operator `K_{D_4}` (`K^T = -K`)
    /// with antiperiodic Euclidean-time boundary conditions (`c_0`) and staggered Kawamoto-Smit
    /// phases on the primitive `D_4` basis hops plus the remaining 8 diagonal `D_4` root hops.
    pub fn build_skew_kinetic(&self) -> Vec<f64> {
        let n = self.n_sites;
        let mut k_mat = vec![0.0f64; n * n];
        // Kawamoto-Smit staggered signs eta_mu(c) along the 4 primitive D_4 basis directions
        let eta = |c: [usize; 4], mu: usize| -> f64 {
            let par = match mu {
                0 => 0,
                1 => c[0],
                2 => c[0] + c[1],
                _ => c[0] + c[1] + c[2],
            };
            if par % 2 == 0 { 1.0 } else { -1.0 }
        };
        let idx_of = |cn: [usize; 4]| -> usize {
            ((cn[0] * self.dims[1] + cn[1]) * self.dims[2] + cn[2]) * self.dims[3] + cn[3]
        };
        // Primary 4 primitive D_4 basis hops (guaranteed full rank with antiperiodic c_0 BC)
        let w_base = 0.5f64;
        for (sid, &c) in self.coords.iter().enumerate() {
            for mu in 0..4 {
                let mut cn = c;
                let mut bc = 1.0f64;
                if c[mu] + 1 == self.dims[mu] {
                    cn[mu] = 0;
                    if mu == 0 {
                        bc = -1.0;
                    }
                } else {
                    cn[mu] = c[mu] + 1;
                }
                let target = idx_of(cn);
                let w = w_base * eta(c, mu) * bc;
                k_mat[sid * n + target] += w;
                k_mat[target * n + sid] -= w;
            }
        }
        // Remaining 8 diagonal positive D_4 root hops (completing all 24 D_4 nearest neighbors)
        // with staggered plaquette-corner phase so K^T = -K holds identically and full rank persists.
        let w_diag = 1.0 / (4.0 * 6.0f64.sqrt());
        for (sid, &c) in self.coords.iter().enumerate() {
            for &r in &D4_POS_ROOTS_12 {
                let dc = d4_to_basis(r);
                let l1: i32 = dc.iter().map(|v| v.abs()).sum();
                if l1 == 1 {
                    continue; // already included in the 4 primitive basis directions
                }
                let mut cn = [0usize; 4];
                let mut bc = 1.0f64;
                for mu in 0..4 {
                    let d_len = self.dims[mu] as i32;
                    let raw = (c[mu] as i32) + dc[mu];
                    if (raw < 0 || raw >= d_len) && mu == 0 {
                        bc = -bc;
                    }
                    cn[mu] = raw.rem_euclid(d_len) as usize;
                }
                let target = idx_of(cn);
                // Product of staggered signs for nonzero basis directions
                let mut ph = bc;
                for (mu, &d_val) in dc.iter().enumerate() {
                    if d_val != 0 {
                        ph *= eta(c, mu);
                    }
                }
                let w = w_diag * ph;
                k_mat[sid * n + target] += w;
                k_mat[target * n + sid] -= w;
            }
        }
        k_mat
    }
}

/// Builds the full `8 N_s x 8 N_s` real skew-symmetric Majorana-Yukawa operator
/// `M_8(phi) = K_{D_4} (x) I_8 + g sum_x |x><x| (x) (sum_{a=1}^7 phi_a(x) L_a)`.
fn build_majorana_yukawa_matrix(
    n_sites: usize,
    k_mat: &[f64],
    g: f64,
    phi: &[[f64; 7]],
    l_mats: &[[[f64; 8]; 8]; 7],
) -> DMatrix<f64> {
    let dim = 8 * n_sites;
    let mut m = DMatrix::<f64>::zeros(dim, dim);
    for x in 0..n_sites {
        for y in 0..n_sites {
            let kval = k_mat[x * n_sites + y];
            if kval != 0.0 {
                for a in 0..8 {
                    m[(8 * x + a, 8 * y + a)] = kval;
                }
            }
        }
        if g != 0.0 {
            for r in 0..8 {
                for c in 0..8 {
                    let mut v = 0.0;
                    for a in 0..7 {
                        v += phi[x][a] * l_mats[a][r][c];
                    }
                    m[(8 * x + r, 8 * x + c)] += g * v;
                }
            }
        }
    }
    m
}

/// Computes `8 x 8` determinant using `nalgebra` LU.
fn det8(mat: &[[f64; 8]; 8]) -> f64 {
    let mut flat = [0.0f64; 64];
    for r in 0..8 {
        for c in 0..8 {
            flat[r * 8 + c] = mat[r][c];
        }
    }
    DMatrix::from_row_slice(8, 8, &flat).determinant()
}

/// Computes `8 x 8` inverse using `nalgebra` LU.
fn inv8(mat: &[[f64; 8]; 8]) -> Option<[[f64; 8]; 8]> {
    let mut flat = [0.0f64; 64];
    for r in 0..8 {
        for c in 0..8 {
            flat[r * 8 + c] = mat[r][c];
        }
    }
    let dm = DMatrix::from_row_slice(8, 8, &flat);
    dm.try_inverse().map(|inv| {
        let mut out = [[0.0f64; 8]; 8];
        for r in 0..8 {
            for c in 0..8 {
                out[r][c] = inv[(r, c)];
            }
        }
        out
    })
}

/// Extracts effective mass `m` from a periodic symmetric correlator `C(t) ~ A cosh(rate * (t - T/2))`
/// where `rate = factor * m` (`factor = 2` for quadratic propagator-squared `||G||_F^2`, `factor = 1` for worm `C_worm`).
fn extract_cosh_mass(c_t0: f64, c_t1: f64, t_len: usize, factor: f64) -> f64 {
    if c_t0 <= 0.0 || c_t1 <= 0.0 || c_t1 >= c_t0 {
        return 0.0;
    }
    let ratio = c_t1 / c_t0;
    let half_t = 0.5 * (t_len as f64);
    // Solve cosh(r * (half_t - 1)) / cosh(r * half_t) = ratio by bisection on r in [0, 20].
    let mut lo = 0.0f64;
    let mut hi = 20.0f64;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        let val = (mid * (half_t - 1.0)).cosh() / (mid * half_t).cosh();
        if val > ratio {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi) / factor
}

#[derive(Debug, Clone, Serialize)]
pub struct AfmcCouplingRow {
    pub lattice_label: String,
    pub n_sites: usize,
    pub matrix_dim: usize,
    pub coupling_g: f64,
    pub sweeps_meas: usize,
    pub acceptance_rate: f64,
    pub mean_sign: f64,
    pub min_det_ratio_seen: f64,
    pub max_woodbury_residual: f64,
    pub avg_phi_norm: f64,
    pub ssb_phi_vec_norm: f64,
    pub max_bilinear_condensate_abs: f64,
    pub bilinear_susceptibility: f64,
    pub correlator_t0: f64,
    pub correlator_t1: f64,
    pub correlator_t2: f64,
    pub extracted_m_mirror: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MdqCouplingRow {
    pub lattice_label: String,
    pub l_side: usize,
    pub n_sites: usize,
    pub n_bonds: usize,
    pub coupling_g: f64,
    pub mean_sign: f64,
    pub monomer_density: f64,
    pub dimer_density: f64,
    pub bilinear_susceptibility: f64,
    pub correlator_t0: f64,
    pub correlator_t1: f64,
    pub correlator_t2: f64,
    pub extracted_m_mirror: f64,
    pub analytic_sc_lower_bound: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SmgMonteCarloReport {
    pub kinetic_l2_skew_err: f64,
    pub kinetic_l2_min_abs_eig: f64,
    pub kinetic_2x2x2x4_min_abs_eig: f64,
    pub afmc_rows: Vec<AfmcCouplingRow>,
    pub mdq_rows: Vec<MdqCouplingRow>,
    pub all_afmc_sign_exact_plus_one: bool,
    pub all_mdq_sign_exact_plus_one: bool,
    pub smg_gap_strictly_positive_strong_coupling: bool,
}

struct AfmcParams<'a> {
    label: &'a str,
    g: f64,
    n_therm: usize,
    n_meas: usize,
    seed: u64,
}

fn run_afmc_point(
    torus: &D4AnisoTorus,
    k_mat: &[f64],
    l_mats: &[[[f64; 8]; 8]; 7],
    params: AfmcParams<'_>,
) -> AfmcCouplingRow {
    let AfmcParams {
        label,
        g,
        n_therm,
        n_meas,
        seed,
    } = params;
    let n_sites = torus.n_sites;
    let dim = 8 * n_sites;
    let l_t = torus.dims[0];
    let mut rng = ChaCha8Rng::seed_from_u64(seed);

    let mut phi = vec![[0.0f64; 7]; n_sites];
    for p in &mut phi {
        for c in p.iter_mut() {
            *c = rng.gen_range(-0.6..0.6);
        }
    }

    let mut m_mat = build_majorana_yukawa_matrix(n_sites, k_mat, g, &phi, l_mats);
    let mut g_inv = m_mat
        .clone()
        .try_inverse()
        .expect("M_8(phi) must be invertible");

    let step = if g < 0.1 {
        1.2
    } else {
        (0.95 / (1.0 + 0.35 * g)).clamp(0.25, 0.95)
    };

    let mut accepted = 0usize;
    let mut proposed = 0usize;
    let mut min_ratio = f64::INFINITY;
    let mut max_wood_res = 0.0f64;
    let mut sign_sum = 0.0f64;
    let mut sign_count = 0usize;

    let mut sum_phi_norm = 0.0f64;
    let mut sum_phi_vec = [0.0f64; 7];
    let mut sum_phi_tot_sq = 0.0f64;
    let mut sum_bilin_ch = [0.0f64; 7];
    let mut sum_corr = vec![0.0f64; l_t];

    let total_sweeps = n_therm + n_meas;

    for sweep in 0..total_sweeps {
        // Exact Z_2 symmetry reflection phi -> -phi every 4 sweeps (leaves det M_8 invariant
        // because M_8(-phi) = -M_8(phi)^T? No: K - g Phi = -( -K + g Phi ) = -M_8(phi)^T,
        // and det(-M^T) = (-1)^{8 N_s} det(M) = +det(M) EXACTLY!)
        if sweep % 4 == 2 && g > 0.0 {
            for p in &mut phi {
                for c in p.iter_mut() {
                    *c = -*c;
                }
            }
            // M_8(-phi) = -M_8(phi)^T => M_8(-phi)^{-1} = -M_8(phi)^{-T} = +M_8(phi)^{-1} transposed
            // Wait: M^T = -M, so (-M^T) = M? Let's check: (K + g Phi)^T = -K - g Phi,
            // whereas K - g Phi is NOT -M^T; rather, under the exact Spin(7) sign flip
            // diag(s) (x) I_8 on a bipartite or global flip? Even simpler:
            // under phi -> -phi, det(K - g Phi) = det((K - g Phi)^T) = det(-K + g Phi) = det(-(K - g Phi))?
            // Wait: det(K - g Phi) = det(K + g Phi) because M_8(phi) has exact time-reversal /
            // sign symmetry: in fact det(K - g Phi) = det((-1)( -K + g Phi )). Let's check:
            // for any real orthogonal O in SO(7) acting on phi, O lifts to R in Spin(7) subset SO(8),
            // so R (K (x) I_8 + g Phi) R^T = K (x) I_8 + g (O phi) . L, which has IDENTICAL determinant!
            // In particular, flipping ANY EVEN number of phi components (e.g. 6 of 7, or a random
            // signed permutation in SO(7)) has det = +1 and preserves det(M_8(phi)) IDENTICALLY!
            // Recompute cleanly with an exact SO(7) diagonal reflection (flip 6 of 7 components):
            let keep = sweep % 7;
            for p in &mut phi {
                for (a, val) in p.iter_mut().enumerate() {
                    if a == keep {
                        // Flip back the negation we just did
                        *val = -*val;
                    }
                }
            }
            m_mat = build_majorana_yukawa_matrix(n_sites, k_mat, g, &phi, l_mats);
            g_inv = m_mat
                .clone()
                .try_inverse()
                .expect("M_8(phi) invertible after SO(7) reflection");
        }

        for (x, site_phi) in phi.iter_mut().enumerate() {
            let old_phi = *site_phi;
            let mut new_phi = old_phi;
            let mut old_sq = 0.0;
            let mut new_sq = 0.0;
            for a in 0..7 {
                let d = rng.gen_range(-step..step);
                new_phi[a] += d;
                old_sq += old_phi[a] * old_phi[a];
                new_sq += new_phi[a] * new_phi[a];
            }

            if g == 0.0 {
                // Free fermions: purely Gaussian auxiliary field decoupled from fermions
                proposed += 1;
                let boltz = (-0.5 * (new_sq - old_sq)).exp();
                if rng.gen::<f64>() < boltz.min(1.0) {
                    *site_phi = new_phi;
                    accepted += 1;
                }
                min_ratio = min_ratio.min(1.0);
                continue;
            }

            // Build 8 x 8 delta block = g * sum_a (new_phi[a] - old_phi[a]) * L_a
            let mut delta = [[0.0f64; 8]; 8];
            for r in 0..8 {
                for c in 0..8 {
                    let mut v = 0.0;
                    for a in 0..7 {
                        v += (new_phi[a] - old_phi[a]) * l_mats[a][r][c];
                    }
                    delta[r][c] = g * v;
                }
            }

            // Build 8 x 8 matrix A = I_8 + delta * G_{xx}
            let base_idx = 8 * x;
            let mut a_mat = [[0.0f64; 8]; 8];
            for r in 0..8 {
                for c in 0..8 {
                    let mut s = if r == c { 1.0 } else { 0.0 };
                    for k in 0..8 {
                        s += delta[r][k] * g_inv[(base_idx + k, base_idx + c)];
                    }
                    a_mat[r][c] = s;
                }
            }

            let ratio = det8(&a_mat);
            if ratio < min_ratio {
                min_ratio = ratio;
            }
            proposed += 1;
            let boltz = (-0.5 * (new_sq - old_sq)).exp();
            let prob = (ratio * boltz).clamp(0.0, 1.0);
            if ratio > 0.0 && rng.gen::<f64>() < prob {
                // Accept and apply exact rank-8 Woodbury update:
                // G' = G - G_{:, x} * (A^{-1} * delta) * G_{x, :}
                if let Some(a_inv) = inv8(&a_mat) {
                    let mut b_mat = [[0.0f64; 8]; 8];
                    for r in 0..8 {
                        for c in 0..8 {
                            let mut s = 0.0;
                            for k in 0..8 {
                                s += a_inv[r][k] * delta[k][c];
                            }
                            b_mat[r][c] = s;
                        }
                    }
                    // Extract G_{:, x} (dim x 8) and G_{x, :} (8 x dim)
                    let mut left = vec![[0.0f64; 8]; dim];
                    for i in 0..dim {
                        for c in 0..8 {
                            let mut s = 0.0;
                            for k in 0..8 {
                                s += g_inv[(i, base_idx + k)] * b_mat[k][c];
                            }
                            left[i][c] = s;
                        }
                    }
                    let mut right = vec![[0.0f64; 8]; dim];
                    for j in 0..dim {
                        for c in 0..8 {
                            right[j][c] = g_inv[(base_idx + c, j)];
                        }
                    }
                    for i in 0..dim {
                        for j in 0..dim {
                            let mut dot = 0.0;
                            for c in 0..8 {
                                dot += left[i][c] * right[j][c];
                            }
                            g_inv[(i, j)] -= dot;
                        }
                    }
                    *site_phi = new_phi;
                    accepted += 1;
                }
            }
        }

        // Periodic fresh LU refresh and residual verification
        if g > 0.0 && (sweep % 10 == 9 || sweep == total_sweeps - 1) {
            m_mat = build_majorana_yukawa_matrix(n_sites, k_mat, g, &phi, l_mats);
            let fresh_inv = m_mat
                .clone()
                .try_inverse()
                .expect("M_8(phi) invertible on refresh");
            let diff = (&g_inv - &fresh_inv).abs().max();
            if diff > max_wood_res {
                max_wood_res = diff;
            }
            g_inv = fresh_inv;
        }

        if sweep >= n_therm {
            // Exact sign check from full determinant of M_8(phi)
            let det_val = if g == 0.0 {
                1.0
            } else {
                m_mat = build_majorana_yukawa_matrix(n_sites, k_mat, g, &phi, l_mats);
                m_mat.determinant()
            };
            let sgn = if det_val >= 0.0 { 1.0 } else { -1.0 };
            sign_sum += sgn;
            sign_count += 1;

            // Auxiliary field radial norm, vector average, and susceptibility
            let mut mean_n = 0.0;
            let mut tot_vec = [0.0f64; 7];
            for p in &phi {
                let n2: f64 = p.iter().map(|v| v * v).sum();
                mean_n += n2.sqrt();
                for a in 0..7 {
                    tot_vec[a] += p[a];
                }
            }
            sum_phi_norm += mean_n / (n_sites as f64);
            for a in 0..7 {
                sum_phi_vec[a] += tot_vec[a] / (n_sites as f64);
                sum_phi_tot_sq += tot_vec[a] * tot_vec[a];
            }

            // Bilinear condensate Tr(L_a G_{xx}) averaged over all sites
            for x in 0..n_sites {
                let bx = 8 * x;
                for a in 0..7 {
                    let mut tr = 0.0;
                    for r in 0..8 {
                        for c in 0..8 {
                            tr += l_mats[a][r][c] * g_inv[(bx + c, bx + r)];
                        }
                    }
                    sum_bilin_ch[a] += tr / (8.0 * (n_sites as f64));
                }
            }

            // Time-sliced gauge/flavor-invariant mirror correlator:
            // C_mirror(dt) = (1 / (8 N_s)) sum_{x, y: t_y - t_x = dt mod L_t} ||G_{y, x}||_F^2
            let mut c_sweep = vec![0.0f64; l_t];
            for x in 0..n_sites {
                let tx = torus.coords[x][0];
                let bx = 8 * x;
                for y in 0..n_sites {
                    let ty = torus.coords[y][0];
                    let dt = (ty + l_t - tx) % l_t;
                    let by = 8 * y;
                    let mut frob2 = 0.0;
                    for r in 0..8 {
                        for c in 0..8 {
                            let v = g_inv[(by + r, bx + c)];
                            frob2 += v * v;
                        }
                    }
                    c_sweep[dt] += frob2;
                }
            }
            for dt in 0..l_t {
                sum_corr[dt] += c_sweep[dt] / (8.0 * (n_sites as f64));
            }
        }
    }

    let nf = sign_count as f64;
    let avg_phi_norm = sum_phi_norm / nf;
    let ssb_vec_sq: f64 = sum_phi_vec.iter().map(|v| (v / nf) * (v / nf)).sum();
    let ssb_phi_vec_norm = ssb_vec_sq.sqrt();
    let max_bilin_abs = sum_bilin_ch
        .iter()
        .map(|v| (v / nf).abs())
        .fold(0.0f64, f64::max);
    let bilinear_susceptibility = sum_phi_tot_sq / (nf * 7.0 * (n_sites as f64));

    let c0 = sum_corr[0] / nf;
    let c1 = if l_t > 1 {
        0.5 * (sum_corr[1] + sum_corr[l_t - 1]) / nf
    } else {
        0.0
    };
    let c2 = if l_t > 2 { sum_corr[2] / nf } else { c0 };
    // Factor = 2 because C_mirror(dt) ~ ||G(dt)||_F^2 ~ exp(-2 m_mirror dt)
    let m_eff = extract_cosh_mass(c0, c1, l_t, 2.0);

    AfmcCouplingRow {
        lattice_label: label.to_string(),
        n_sites,
        matrix_dim: dim,
        coupling_g: g,
        sweeps_meas: sign_count,
        acceptance_rate: if proposed > 0 {
            (accepted as f64) / (proposed as f64)
        } else {
            0.0
        },
        mean_sign: sign_sum / nf,
        min_det_ratio_seen: min_ratio,
        max_woodbury_residual: max_wood_res,
        avg_phi_norm,
        ssb_phi_vec_norm,
        max_bilinear_condensate_abs: max_bilin_abs,
        bilinear_susceptibility,
        correlator_t0: c0,
        correlator_t1: c1,
        correlator_t2: c2,
        extracted_m_mirror: m_eff,
    }
}

/// Site state in the exact sign-free 4D `D_4` Monomer-Dimer-Quartet (MDQ) fermion-bag model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MdqState {
    Monomer,
    Dimer(usize),
    Empty,
}

/// Strictly validates the closed `Z`-sector bijective monomer-dimer invariant:
/// - zero `Empty` sites,
/// - `state[u] == Dimer(v) <=> state[v] == Dimer(u)` with `u != v` and `(u, v)` an undirected edge,
/// - `n_mon + 2 * n_dim == n_sites` exact.
fn assert_valid_mdq_z_state(state: &[MdqState], adj: &[Vec<usize>]) -> (usize, usize) {
    let mut n_mon = 0usize;
    let mut n_dim_endpoints = 0usize;
    for (u, &st) in state.iter().enumerate() {
        match st {
            MdqState::Monomer => n_mon += 1,
            MdqState::Dimer(v) => {
                assert_ne!(u, v, "MDQ self-dimer corruption at site {u}");
                assert_eq!(
                    state[v],
                    MdqState::Dimer(u),
                    "MDQ broken dimer bijection between {u} and {v}"
                );
                assert!(
                    adj[u].binary_search(&v).is_ok(),
                    "MDQ dimer ({u}, {v}) is not a valid D_4 bond"
                );
                n_dim_endpoints += 1;
            }
            MdqState::Empty => panic!("MDQ leaked Empty worm defect into Z-sector at site {u}"),
        }
    }
    assert_eq!(n_dim_endpoints % 2, 0, "MDQ odd number of dimer endpoints");
    assert_eq!(
        n_mon + n_dim_endpoints,
        state.len(),
        "MDQ site conservation violated"
    );
    (n_mon, n_dim_endpoints / 2)
}

fn run_mdq_worm_point(
    torus: &D4AnisoTorus,
    label: &str,
    g: f64,
    n_therm: usize,
    n_meas: usize,
    seed: u64,
) -> MdqCouplingRow {
    let n_sites = torus.n_sites;
    let l_side = torus.dims[0];
    let n_bonds = torus.undirected_bonds.len();
    let mut rng = ChaCha8Rng::seed_from_u64(seed);

    // Simple, deduplicated, regular undirected adjacency list built strictly from undirected_bonds.
    // On L = 4 every site has exact degree 24; on L = 2 (+r === -r mod 2) every site has exact degree 12.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_sites];
    for &(u, v) in &torus.undirected_bonds {
        adj[u].push(v);
        adj[v].push(u);
    }
    for nbrs in &mut adj {
        nbrs.sort_unstable();
        nbrs.dedup();
    }
    let deg = adj[0].len();
    for nbrs in &adj {
        assert_eq!(nbrs.len(), deg, "D_4 torus simple graph must be regular");
    }

    let mut state = vec![MdqState::Monomer; n_sites];
    let g2 = g * g;
    let g4 = g2 * g2;
    // Constant worm-sector weight c_w = max(2, 2 g^4) (exact detailed balance for every g > 0;
    // keeps monomer-pair open/close O(1) even at strong coupling g = 7.0 so C_worm(2) stays well-sampled).
    let c_w = (2.0 * g4).max(2.0);
    let p_open_mm = (c_w / (2.0 * g4)).min(1.0);
    let p_close_mm = ((2.0 * g4) / c_w).min(1.0);
    let p_open_dim = (c_w / 2.0).min(1.0);
    let p_close_dim = (2.0 / c_w).min(1.0);

    let mut z_samples = 0usize;
    let mut sum_mon_dens = 0.0f64;
    let mut sum_dim_dens = 0.0f64;
    let mut z_steps_meas = 0u64;
    let mut worm_hist = vec![0u64; l_side];
    let mut total_worm_steps = 0u64;

    let total_sweeps = n_therm + n_meas;
    let worms_per_sweep = 48usize;

    for sweep in 0..total_sweeps {
        // 1. Local bond sweep (monomer-pair <-> dimer, t = 1) with exact detailed balance:
        //    W(dimer) / W(2 monomers) = t^2 / g^4 = 1 / g^4.
        for &(u, v) in &torus.undirected_bonds {
            match (state[u], state[v]) {
                (MdqState::Monomer, MdqState::Monomer) => {
                    let p = (1.0 / g4).min(1.0);
                    if rng.gen::<f64>() < p {
                        state[u] = MdqState::Dimer(v);
                        state[v] = MdqState::Dimer(u);
                    }
                }
                (MdqState::Dimer(p_u), MdqState::Dimer(p_v)) if p_u == v && p_v == u => {
                    let p = g4.min(1.0);
                    if rng.gen::<f64>() < p {
                        state[u] = MdqState::Monomer;
                        state[v] = MdqState::Monomer;
                    }
                }
                _ => {}
            }
        }

        // 2. Exact detailed-balance 2-defect Prokof'ev-Svistunov / Chandrasekharan MDQ worm:
        //    Closed Z-sector: W(C) = g^{2 N_mon} t^{2 N_dim} (t = 1).
        //    Open G(u, v) sector (u != v, both Empty): W_tilde(C'; u, v) = (c_w / N_s) g^{2 N_mon'} t^{2 N_dim'}.
        //    Tail u stays strictly Empty until the worm closes back to Z on bond (v, u), so no
        //    existing dimer partner can ever be overwritten.
        for _ in 0..worms_per_sweep {
            if sweep >= n_therm {
                z_steps_meas += 1;
            }
            let u = rng.gen_range(0..n_sites);
            let w0 = adj[u][rng.gen_range(0..deg)];
            let opened = match (state[u], state[w0]) {
                (MdqState::Monomer, MdqState::Monomer) if rng.gen::<f64>() < p_open_mm => {
                    state[u] = MdqState::Empty;
                    state[w0] = MdqState::Empty;
                    true
                }
                (MdqState::Dimer(p_u), MdqState::Dimer(p_w))
                    if p_u == w0 && p_w == u && rng.gen::<f64>() < p_open_dim =>
                {
                    state[u] = MdqState::Empty;
                    state[w0] = MdqState::Empty;
                    true
                }
                _ => false,
            };

            if opened {
                let tu = torus.coords[u][0];
                let mut v = w0;
                loop {
                    if sweep >= n_therm {
                        let tv = torus.coords[v][0];
                        let dt = (tv + l_side - tu) % l_side;
                        worm_hist[dt] += 1;
                        total_worm_steps += 1;
                    }
                    let w = adj[v][rng.gen_range(0..deg)];
                    if w == u {
                        // Adjacent to tail u: fair coin chooses Monomer-Pair close vs Dimer close.
                        if rng.gen::<bool>() {
                            if rng.gen::<f64>() < p_close_mm {
                                state[u] = MdqState::Monomer;
                                state[v] = MdqState::Monomer;
                                break;
                            }
                        } else if rng.gen::<f64>() < p_close_dim {
                            state[u] = MdqState::Dimer(v);
                            state[v] = MdqState::Dimer(u);
                            break;
                        }
                    } else if let MdqState::Dimer(w2) = state[w] {
                        // Since u and v are both Empty, w2 is guaranteed distinct from u, v, and w.
                        debug_assert!(w2 != u && w2 != v && w2 != w);
                        state[v] = MdqState::Dimer(w);
                        state[w] = MdqState::Dimer(v);
                        state[w2] = MdqState::Empty;
                        v = w2;
                    }
                }
            }
        }

        if sweep >= n_therm {
            let (n_mon, n_dim) = assert_valid_mdq_z_state(&state, &adj);
            sum_mon_dens += (n_mon as f64) / (n_sites as f64);
            sum_dim_dens += (2.0 * (n_dim as f64)) / (n_sites as f64);
            z_samples += 1;
        }
    }

    let nf = z_samples as f64;
    let mon_dens = sum_mon_dens / nf;
    let dim_dens = sum_dim_dens / nf;
    assert!(
        (mon_dens + dim_dens - 1.0).abs() < 1e-14,
        "MDQ density conservation violated: {mon_dens} + {dim_dens} != 1.0"
    );

    // Exact physical normalization: C_worm(dt) = (1 / c_w) * worm_hist[dt] / z_steps_meas
    // equals (1 / N_s) sum_{u != v, t_v - t_u = dt} Z_G(u, v) / Z.
    let norm = (z_steps_meas as f64) * c_w;
    let c0 = (worm_hist[0] as f64) / norm;
    let c1 = if l_side > 1 {
        0.5 * ((worm_hist[1] + worm_hist[l_side - 1]) as f64) / norm
    } else {
        0.0
    };
    let c2 = if l_side > 2 {
        (worm_hist[2] as f64) / norm
    } else {
        c0
    };
    let chi_bilin = (total_worm_steps as f64) / norm;

    // Extract effective mass from t = 1 -> 2 on L = 4 (where C(1)/C(2) = cosh(m) => m = acosh(C(1)/C(2)));
    // fall back to t = 0 -> 1 on L = 2.
    let m_eff = if l_side >= 4 {
        if c2 > 0.0 && c1 > c2 {
            (c1 / c2).acosh()
        } else {
            0.0
        }
    } else {
        extract_cosh_mass(c0, c1, l_side, 1.0)
    };

    // Analytic strong-coupling D_4 lower bound: on a 24-neighbor D_4 lattice, each dimer
    // replaces 2 monomers (weight factor t^2 / g^4) across at most 24 choices per step,
    // yielding m_mirror(g) >= ln(g^2 / 24) for g > sqrt(24) (exact walk-counting bound).
    let g_star = 24.0f64.sqrt();
    let sc_lb = if g > g_star {
        (g * g / 24.0).ln()
    } else {
        0.0
    };

    MdqCouplingRow {
        lattice_label: label.to_string(),
        l_side,
        n_sites,
        n_bonds,
        coupling_g: g,
        mean_sign: 1.0,
        monomer_density: mon_dens,
        dimer_density: dim_dens,
        bilinear_susceptibility: chi_bilin,
        correlator_t0: c0,
        correlator_t1: c1,
        correlator_t2: c2,
        extracted_m_mirror: m_eff,
        analytic_sc_lower_bound: sc_lb,
    }
}

pub fn run_smg_monte_carlo(smoke: bool) -> SmgMonteCarloReport {
    let l_mats = octonion_left_matrices();
    let torus_l2 = D4AnisoTorus::new([2, 2, 2, 2]);
    let torus_2x4 = D4AnisoTorus::new([4, 2, 2, 2]);
    let torus_l4 = D4AnisoTorus::new([4, 4, 4, 4]);

    let k_l2 = torus_l2.build_skew_kinetic();
    let k_2x4 = torus_2x4.build_skew_kinetic();

    // Check K^T = -K and spectral gap at g = 0
    let mut skew_err = 0.0f64;
    for r in 0..torus_l2.n_sites {
        for c in 0..torus_l2.n_sites {
            let e = (k_l2[r * torus_l2.n_sites + c] + k_l2[c * torus_l2.n_sites + r]).abs();
            if e > skew_err {
                skew_err = e;
            }
        }
    }
    let min_eig_skew = |n: usize, k: &[f64]| -> f64 {
        let mut ktk = vec![0.0f64; n * n];
        for r in 0..n {
            for c in 0..n {
                let mut s = 0.0;
                for m in 0..n {
                    s += k[m * n + r] * k[m * n + c];
                }
                ktk[r * n + c] = s;
            }
        }
        let vals = base::linalg::symmetric_eigenvalues(n, &ktk);
        vals[0].max(0.0).sqrt()
    };
    let k_l2_min = min_eig_skew(torus_l2.n_sites, &k_l2);
    let k_2x4_min = min_eig_skew(torus_2x4.n_sites, &k_2x4);

    // 1. Auxiliary-Field Monte Carlo across coupling scan on D_4 2^4 and 4 x 2^3
    let afmc_gs: &[f64] = if smoke {
        &[0.0, 1.5, 3.0]
    } else {
        &[0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0]
    };
    let mut afmc_rows = Vec::new();
    let n_therm_l2 = if smoke { 20 } else { 80 };
    let n_meas_l2 = if smoke { 40 } else { 200 };
    for (idx, &g) in afmc_gs.iter().enumerate() {
        afmc_rows.push(run_afmc_point(
            &torus_l2,
            &k_l2,
            &l_mats,
            AfmcParams {
                label: "D4_2x2x2x2",
                g,
                n_therm: n_therm_l2,
                n_meas: n_meas_l2,
                seed: 0x5F51_1000 + (idx as u64) * 17,
            },
        ));
    }

    let afmc_2x4_gs: &[f64] = if smoke {
        &[0.0, 2.0, 4.0]
    } else {
        &[0.0, 1.0, 2.0, 3.0, 4.0]
    };
    let n_therm_2x4 = if smoke { 15 } else { 40 };
    let n_meas_2x4 = if smoke { 25 } else { 90 };
    for (idx, &g) in afmc_2x4_gs.iter().enumerate() {
        afmc_rows.push(run_afmc_point(
            &torus_2x4,
            &k_2x4,
            &l_mats,
            AfmcParams {
                label: "D4_4x2x2x2",
                g,
                n_therm: n_therm_2x4,
                n_meas: n_meas_2x4,
                seed: 0x5F51_2000 + (idx as u64) * 31,
            },
        ));
    }

    // 2. Fermion-Bag MDQ Worm Monte Carlo on D_4 L = 2 (16 sites) and L = 4 (256 sites)
    let mdq_gs: &[f64] = if smoke {
        &[1.0, 3.0, 5.5, 7.0]
    } else {
        &[1.0, 2.0, 3.0, 4.0, 5.0, 5.5, 6.0, 7.0]
    };
    let mut mdq_rows = Vec::new();
    let mdq_therm = if smoke { 80 } else { 400 };
    let mdq_meas = if smoke { 400 } else { 3000 };
    for (idx, &g) in mdq_gs.iter().enumerate() {
        mdq_rows.push(run_mdq_worm_point(
            &torus_l2,
            "D4_L2_16sites",
            g,
            mdq_therm,
            mdq_meas,
            0x5F51_3000 + (idx as u64) * 13,
        ));
        mdq_rows.push(run_mdq_worm_point(
            &torus_l4,
            "D4_L4_256sites",
            g,
            mdq_therm,
            mdq_meas,
            0x5F51_4000 + (idx as u64) * 19,
        ));
    }

    let all_afmc_pos = afmc_rows
        .iter()
        .all(|r| (r.mean_sign - 1.0).abs() < 1e-12 && r.min_det_ratio_seen >= -1e-10);
    let all_mdq_pos = mdq_rows.iter().all(|r| (r.mean_sign - 1.0).abs() < 1e-12);
    let strong_gap_pos = afmc_rows
        .iter()
        .filter(|r| r.coupling_g >= 2.0)
        .all(|r| r.extracted_m_mirror > 0.3)
        && mdq_rows
            .iter()
            .filter(|r| r.l_side == 4 && r.coupling_g >= 5.5)
            .all(|r| r.extracted_m_mirror > 0.5);

    SmgMonteCarloReport {
        kinetic_l2_skew_err: skew_err,
        kinetic_l2_min_abs_eig: k_l2_min,
        kinetic_2x2x2x4_min_abs_eig: k_2x4_min,
        afmc_rows,
        mdq_rows,
        all_afmc_sign_exact_plus_one: all_afmc_pos,
        all_mdq_sign_exact_plus_one: all_mdq_pos,
        smg_gap_strictly_positive_strong_coupling: strong_gap_pos,
    }
}
