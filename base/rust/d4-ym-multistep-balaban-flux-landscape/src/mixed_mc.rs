#![forbid(unsafe_code)]
#![deny(warnings)]

use std::collections::BTreeMap;
use std::f64::consts::PI;

use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

/// Unit quaternion representing an SU(2) element `q = (a0, a1, a2, a3)` with `|q| = 1`.
/// Trace in the fundamental 2x2 representation is `Tr(U) = 2 * a0`.
#[derive(Debug, Clone, Copy)]
struct Su2([f64; 4]);

impl Su2 {
    const ID: Self = Self([1.0, 0.0, 0.0, 0.0]);

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = rhs.0;
        Self([
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ])
    }

    #[inline]
    fn dag(self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        Self([a0, -a1, -a2, -a3])
    }

    #[inline]
    fn half_trace(self) -> f64 {
        self.0[0]
    }

    #[inline]
    fn normalize(self) -> Self {
        let n = (self.0[0] * self.0[0]
            + self.0[1] * self.0[1]
            + self.0[2] * self.0[2]
            + self.0[3] * self.0[3])
            .sqrt();
        if n > 0.0 {
            Self([self.0[0] / n, self.0[1] / n, self.0[2] / n, self.0[3] / n])
        } else {
            Self::ID
        }
    }

    /// Generate a Haar-uniform SU(2) element (Marsaglia / 4D Gaussian normalization).
    fn random_haar(rng: &mut ChaCha8Rng) -> Self {
        loop {
            let mut v = [0.0_f64; 4];
            let mut r2 = 0.0_f64;
            for x in &mut v {
                let u: f64 = rng.gen_range(-1.0..1.0);
                *x = u;
                r2 += u * u;
            }
            if r2 > 1e-12 && r2 <= 1.0 {
                let inv = 1.0 / r2.sqrt();
                return Self([v[0] * inv, v[1] * inv, v[2] * inv, v[3] * inv]);
            }
        }
    }

    /// Small symmetric SU(2) Metropolis perturbation around identity with half-angle scale `eps`,
    /// using unit-ball rejection for exact SO(3)-isotropic proposal axes.
    fn random_small(rng: &mut ChaCha8Rng, eps: f64) -> Self {
        let (u1, u2, u3, inv) = loop {
            let x1: f64 = rng.gen_range(-1.0..1.0);
            let x2: f64 = rng.gen_range(-1.0..1.0);
            let x3: f64 = rng.gen_range(-1.0..1.0);
            let r2 = x1 * x1 + x2 * x2 + x3 * x3;
            if r2 > 1e-12 && r2 <= 1.0 {
                break (x1, x2, x3, 1.0 / r2.sqrt());
            }
        };
        let theta: f64 = rng.gen_range(0.0..eps);
        let s = theta.sin() * inv;
        Self([theta.cos(), u1 * s, u2 * s, u3 * s]).normalize()
    }
}

/// Exact Kennedy-Pendleton heat-bath sampler for `dU exp(alpha * a0)` on SU(2).
fn sample_kp_a0(rng: &mut ChaCha8Rng, alpha: f64) -> f64 {
    if alpha < 1e-9 {
        // Uniform on S^3: a0 has density (2/pi) sqrt(1 - a0^2)
        loop {
            let a0: f64 = rng.gen_range(-1.0..1.0);
            let y: f64 = rng.gen_range(0.0..1.0);
            if y * y <= 1.0 - a0 * a0 {
                return a0;
            }
        }
    }
    if alpha < 0.8 {
        // Direct rejection sampling for small alpha (very fast, near-1 acceptance).
        loop {
            let a0: f64 = rng.gen_range(-1.0..1.0);
            let y: f64 = rng.gen_range(0.0..1.0);
            let prob = (1.0 - a0 * a0).sqrt() * (alpha * (a0 - 1.0)).exp();
            if y <= prob {
                return a0;
            }
        }
    }
    // Kennedy-Pendleton (1985) exact algorithm for moderate/large alpha.
    loop {
        let r1: f64 = rng.gen_range(1e-15_f64..1.0);
        let r2: f64 = rng.gen_range(1e-15_f64..1.0);
        let r3: f64 = rng.gen_range(0.0_f64..1.0);
        let c = (2.0 * PI * r3).cos();
        let lam2 = -(r1.ln() + c * c * r2.ln()) / (2.0 * alpha);
        if lam2 >= 1.0 {
            continue;
        }
        let r4: f64 = rng.gen_range(0.0_f64..1.0);
        if r4 * r4 <= 1.0 - lam2 {
            return 1.0 - 2.0 * lam2;
        }
    }
}

fn sample_su2_heatbath(rng: &mut ChaCha8Rng, staple_sum: [f64; 4], beta_f: f64) -> Su2 {
    let norm = (staple_sum[0] * staple_sum[0]
        + staple_sum[1] * staple_sum[1]
        + staple_sum[2] * staple_sum[2]
        + staple_sum[3] * staple_sum[3])
        .sqrt();
    if norm < 1e-12 || beta_f.abs() < 1e-12 {
        return Su2::random_haar(rng);
    }
    let alpha = beta_f * norm;
    let a0 = if alpha >= 0.0 {
        sample_kp_a0(rng, alpha)
    } else {
        -sample_kp_a0(rng, -alpha)
    };
    let r = (1.0 - a0 * a0).max(0.0).sqrt();
    // Uniform direction on S^2
    let z: f64 = rng.gen_range(-1.0..1.0);
    let phi: f64 = rng.gen_range(0.0..(2.0 * PI));
    let xy = (1.0 - z * z).max(0.0).sqrt();
    let x = Su2([a0, r * xy * phi.cos(), r * xy * phi.sin(), r * z]);
    let v_hat = Su2([
        staple_sum[0] / norm,
        staple_sum[1] / norm,
        staple_sum[2] / norm,
        staple_sum[3] / norm,
    ]);
    // U * V_hat = X  =>  U = X * V_hat^\dagger
    x.mul(v_hat.dag()).normalize()
}

/// D_4 lattice basis in Z^4:
///   b0 = (1, 1, 0, 0), b1 = (1, -1, 0, 0), b2 = (0, 1, -1, 0), b3 = (0, 0, 1, -1).
/// Every site is indexed by `(n0, n1, n2, n3) in (Z/L Z)^4` (so `L^4` sites).
const D4_BASIS: [[i32; 4]; 4] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 1, -1, 0],
    [0, 0, 1, -1],
];

/// Positive 12 D_4 roots expressed in D_4 basis integer coordinates!
/// Verified against `b0*c0 + b1*c1 + b2*c2 + b3*c3 = root` with `|root|^2 = 2`.
fn positive_d4_roots_in_basis() -> Vec<([i32; 4], [i32; 4])> {
    // Enumerate all 12 positive roots `e_mu +/- e_nu` (mu < nu) and solve `B * c = r` exactly.
    // Basis matrix B (columns b0, b1, b2, b3):
    //   x0 = c0 + c1
    //   x1 = c0 - c1 + c2
    //   x2 = -c2 + c3
    //   x3 = -c3
    // Exact inverse:
    //   c3 = -x3
    //   c2 = -x2 - x3
    //   c0 = (x0 + x1 + x2 + x3) / 2
    //   c1 = (x0 - x1 - x2 - x3) / 2
    let mut out = Vec::with_capacity(12);
    for mu in 0..4 {
        for nu in (mu + 1)..4 {
            for sign in [1_i32, -1_i32] {
                let mut r = [0_i32; 4];
                r[mu] = 1;
                r[nu] = sign;
                let s = r[0] + r[1] + r[2] + r[3];
                assert_eq!(s.rem_euclid(2), 0);
                let c3 = -r[3];
                let c2 = -r[2] - r[3];
                let c0 = s / 2;
                let c1 = r[0] - c0;
                // Verify reconstruction
                for k in 0..4 {
                    let rec = c0 * D4_BASIS[0][k]
                        + c1 * D4_BASIS[1][k]
                        + c2 * D4_BASIS[2][k]
                        + c3 * D4_BASIS[3][k];
                    assert_eq!(rec, r[k]);
                }
                out.push(([c0, c1, c2, c3], r));
            }
        }
    }
    assert_eq!(out.len(), 12);
    out
}

/// Oriented link reference: `(link_index, reversed)`.
#[derive(Debug, Clone, Copy)]
struct OrientedLink {
    idx: usize,
    rev: bool,
}

/// Elementary D_4 triangle consisting of 3 oriented links forming a closed loop `l0 * l1 * l2`.
#[derive(Debug, Clone, Copy)]
struct Triangle {
    links: [OrientedLink; 3],
}

/// For a given undirected link `idx`, a staple is the remaining 2 oriented links such that
/// `U_link * staple_prod = U_triangle` (oriented starting along `U_link` in forward direction).
#[derive(Debug, Clone, Copy)]
struct Staple {
    l1: OrientedLink,
    l2: OrientedLink,
}

struct D4Torus {
    l: usize,
    n_sites: usize,
    n_links: usize,
    triangles: Vec<Triangle>,
    /// Exactly 8 staples per link on D_4.
    staples: Vec<Vec<Staple>>,
    /// Triangular-plane rhombus pairs `(dir_a, dir_b)` with `r_a . r_b = 1` for Creutz loops.
    rhombus_planes: Vec<(usize, usize)>,
    /// Shift table: `shift[site * 12 + dir] = neighbor_site` along `+root[dir]`.
    shift_fwd: Vec<usize>,
}

impl D4Torus {
    fn new(l: usize) -> Self {
        let roots = positive_d4_roots_in_basis();
        let n_sites = l * l * l * l;
        let n_links = n_sites * 12;

        let idx_site = |c: [usize; 4]| -> usize {
            ((c[0] * l + c[1]) * l + c[2]) * l + c[3]
        };
        let coords_of = |s: usize| -> [usize; 4] {
            let c3 = s % l;
            let t = s / l;
            let c2 = t % l;
            let t = t / l;
            let c1 = t % l;
            let c0 = t / l;
            [c0, c1, c2, c3]
        };
        let shift_coord = |c: [usize; 4], d: [i32; 4]| -> [usize; 4] {
            let li = l as i32;
            [
                (c[0] as i32 + d[0]).rem_euclid(li) as usize,
                (c[1] as i32 + d[1]).rem_euclid(li) as usize,
                (c[2] as i32 + d[2]).rem_euclid(li) as usize,
                (c[3] as i32 + d[3]).rem_euclid(li) as usize,
            ]
        };

        // Map basis-coordinate difference -> (dir_idx, is_reversed)
        let mut diff_map: BTreeMap<[i32; 4], (usize, bool)> = BTreeMap::new();
        for (dir, &(bc, _)) in roots.iter().enumerate() {
            diff_map.insert(bc, (dir, false));
            diff_map.insert([-bc[0], -bc[1], -bc[2], -bc[3]], (dir, true));
        }

        let mut shift_fwd = vec![0_usize; n_sites * 12];
        for s in 0..n_sites {
            let c = coords_of(s);
            for (dir, &(bc, _)) in roots.iter().enumerate() {
                shift_fwd[s * 12 + dir] = idx_site(shift_coord(c, bc));
            }
        }

        // Canonical unique elementary triangles:
        // Each triangle has 3 vertices {x, x + r_a, x + r_b} with r_a . r_b = 1.
        // To avoid overcounting (each triangle has 3 vertices), enumerate ordered triples of
        // distinct sites sorted by site index: canonical key = sorted `[s0, s1, s2]`.
        let mut seen_tris: BTreeMap<[usize; 3], Triangle> = BTreeMap::new();
        let mut rhombus_planes = Vec::new();
        for a in 0..12 {
            for b in (a + 1)..12 {
                let ra = roots[a].1;
                let rb = roots[b].1;
                let dot = ra[0] * rb[0] + ra[1] * rb[1] + ra[2] * rb[2] + ra[3] * rb[3];
                if dot == 1 {
                    rhombus_planes.push((a, b));
                }
            }
        }

        for s in 0..n_sites {
            let c = coords_of(s);
            // Check all 24 directed roots at s: (r_a, r_b) with r_a . r_b = 1
            for a in 0..24 {
                let (dir_a, rev_a) = (a % 12, a >= 12);
                let mut ba = roots[dir_a].0;
                let mut ra = roots[dir_a].1;
                if rev_a {
                    for k in 0..4 {
                        ba[k] = -ba[k];
                        ra[k] = -ra[k];
                    }
                }
                for b in (a + 1)..24 {
                    let (dir_b, rev_b) = (b % 12, b >= 12);
                    let mut bb = roots[dir_b].0;
                    let mut rb = roots[dir_b].1;
                    if rev_b {
                        for k in 0..4 {
                            bb[k] = -bb[k];
                            rb[k] = -rb[k];
                        }
                    }
                    let dot = ra[0] * rb[0] + ra[1] * rb[1] + ra[2] * rb[2] + ra[3] * rb[3];
                    if dot != 1 {
                        continue;
                    }
                    let c1 = shift_coord(c, ba);
                    let c2 = shift_coord(c, bb);
                    let s1 = idx_site(c1);
                    let s2 = idx_site(c2);
                    let mut key = [s, s1, s2];
                    key.sort_unstable();
                    if seen_tris.contains_key(&key) {
                        continue;
                    }
                    // Loop: s -> s1 -> s2 -> s
                    // Edge s -> s1 is along +ba:
                    let l0 = if !rev_a {
                        OrientedLink { idx: s * 12 + dir_a, rev: false }
                    } else {
                        OrientedLink { idx: s1 * 12 + dir_a, rev: true }
                    };
                    // Edge s1 -> s2 is along bb - ba:
                    let diff12 = [bb[0] - ba[0], bb[1] - ba[1], bb[2] - ba[2], bb[3] - ba[3]];
                    let &(dir_12, rev_12) = diff_map.get(&diff12).expect("valid D4 root diff");
                    let l1 = if !rev_12 {
                        OrientedLink { idx: s1 * 12 + dir_12, rev: false }
                    } else {
                        OrientedLink { idx: s2 * 12 + dir_12, rev: true }
                    };
                    // Edge s2 -> s is along -bb:
                    let l2 = if !rev_b {
                        OrientedLink { idx: s * 12 + dir_b, rev: true }
                    } else {
                        OrientedLink { idx: s2 * 12 + dir_b, rev: false }
                    };
                    seen_tris.insert(key, Triangle { links: [l0, l1, l2] });
                }
            }
        }

        let triangles: Vec<Triangle> = seen_tris.into_values().collect();
        assert_eq!(
            triangles.len(),
            32 * n_sites,
            "D4 torus must have exactly 32 * L^4 elementary triangles"
        );

        let mut staples: Vec<Vec<Staple>> = vec![Vec::with_capacity(8); n_links];
        for tri in &triangles {
            for pos in 0..3 {
                let target = tri.links[pos];
                let next1 = tri.links[(pos + 1) % 3];
                let next2 = tri.links[(pos + 2) % 3];
                if !target.rev {
                    // Loop is U_target * U_next1 * U_next2 -> staple = U_next1 * U_next2
                    staples[target.idx].push(Staple { l1: next1, l2: next2 });
                } else {
                    // Loop is U_target^\dagger * U_next1 * U_next2
                    // Reversed loop is U_target * U_next2^\dagger * U_next1^\dagger
                    staples[target.idx].push(Staple {
                        l1: OrientedLink { idx: next2.idx, rev: !next2.rev },
                        l2: OrientedLink { idx: next1.idx, rev: !next1.rev },
                    });
                }
            }
        }
        for st in &staples {
            assert_eq!(st.len(), 8, "every D4 link must belong to exactly 8 triangles");
        }

        Self {
            l,
            n_sites,
            n_links,
            triangles,
            staples,
            rhombus_planes,
            shift_fwd,
        }
    }

    #[inline]
    fn eval_link(links: &[Su2], ol: OrientedLink) -> Su2 {
        if ol.rev {
            links[ol.idx].dag()
        } else {
            links[ol.idx]
        }
    }

    fn avg_plaquette_and_action(&self, links: &[Su2], beta_f: f64, beta_a: f64) -> (f64, f64, f64) {
        let mut sum_p_f = 0.0_f64;
        let mut sum_p_a = 0.0_f64;
        for tri in &self.triangles {
            let u0 = Self::eval_link(links, tri.links[0]);
            let u1 = Self::eval_link(links, tri.links[1]);
            let u2 = Self::eval_link(links, tri.links[2]);
            let x = u0.mul(u1).mul(u2).half_trace();
            let adj = (4.0 * x * x - 1.0) / 3.0;
            sum_p_f += x;
            sum_p_a += adj;
        }
        let n = self.triangles.len() as f64;
        let p_f = sum_p_f / n;
        let p_a = sum_p_a / n;
        let total_action = beta_f * (n - sum_p_f) + beta_a * (n - sum_p_a);
        (p_f, p_a, total_action)
    }

    /// Measure `W(p, q)` rhombus Wilson loops along D_4 triangular planes (area `p*q` rhombuses).
    fn measure_rhombus_wilson(&self, links: &[Su2], p: usize, q: usize) -> f64 {
        let mut sum = 0.0_f64;
        let mut count = 0_usize;
        // Sample first 6 independent planes across all sites for fast high-statistics averaging
        let plane_limit = self.rhombus_planes.len().min(6);
        for &(da, db) in &self.rhombus_planes[..plane_limit] {
            for s0 in 0..self.n_sites {
                let mut cur = s0;
                let mut acc = Su2::ID;
                for _ in 0..p {
                    acc = acc.mul(links[cur * 12 + da]);
                    cur = self.shift_fwd[cur * 12 + da];
                }
                for _ in 0..q {
                    acc = acc.mul(links[cur * 12 + db]);
                    cur = self.shift_fwd[cur * 12 + db];
                }
                // Walk backwards along da (p steps) and db (q steps) by walking forward from s0
                let mut cur2 = s0;
                let mut acc2 = Su2::ID;
                for _ in 0..q {
                    acc2 = acc2.mul(links[cur2 * 12 + db]);
                    cur2 = self.shift_fwd[cur2 * 12 + db];
                }
                for _ in 0..p {
                    acc2 = acc2.mul(links[cur2 * 12 + da]);
                    cur2 = self.shift_fwd[cur2 * 12 + da];
                }
                let loop_u = acc.mul(acc2.dag());
                sum += loop_u.half_trace();
                count += 1;
            }
        }
        sum / (count as f64)
    }

    fn sweep(&self, links: &mut [Su2], rng: &mut ChaCha8Rng, beta_f: f64, beta_a: f64) {
        let pure_fund = beta_a.abs() < 1e-12;
        for idx in 0..self.n_links {
            let st_list = &self.staples[idx];
            let mut st_prods = [Su2::ID; 8];
            let mut sum_s = [0.0_f64; 4];
            for (k, st) in st_list.iter().enumerate() {
                let v = Self::eval_link(links, st.l1).mul(Self::eval_link(links, st.l2));
                st_prods[k] = v;
                sum_s[0] += v.0[0];
                sum_s[1] += v.0[1];
                sum_s[2] += v.0[2];
                sum_s[3] += v.0[3];
            }
            if pure_fund {
                links[idx] = sample_su2_heatbath(rng, sum_s, beta_f);
            } else {
                // Step 1: exact fundamental heat-bath proposal with Metropolis accept/reject on adjoint part
                let u_old = links[idx];
                let u_prop = sample_su2_heatbath(rng, sum_s, beta_f);
                let adj_sum = |u: Su2| -> f64 {
                    let mut a = 0.0_f64;
                    for v in &st_prods {
                        let x = u.0[0] * v.0[0]
                            - u.0[1] * v.0[1]
                            - u.0[2] * v.0[2]
                            - u.0[3] * v.0[3];
                        a += (4.0 * x * x - 1.0) / 3.0;
                    }
                    a
                };
                let delta_a = beta_a * (adj_sum(u_prop) - adj_sum(u_old));
                if delta_a >= 0.0 || rng.gen_range(0.0_f64..1.0) < delta_a.exp() {
                    links[idx] = u_prop;
                }
                // Step 2: 3 local symmetric Metropolis hits on full mixed action
                let eps = (0.65 / (1.0 + 0.5 * beta_f + 0.8 * beta_a.abs())).clamp(0.15, 0.7);
                let mut u_cur = links[idx];
                let full_weight = |u: Su2| -> f64 {
                    let mut w = 0.0_f64;
                    for v in &st_prods {
                        let x = u.0[0] * v.0[0]
                            - u.0[1] * v.0[1]
                            - u.0[2] * v.0[2]
                            - u.0[3] * v.0[3];
                        w += beta_f * x + beta_a * (4.0 * x * x - 1.0) / 3.0;
                    }
                    w
                };
                let mut w_cur = full_weight(u_cur);
                for _ in 0..3 {
                    let u_try = Su2::random_small(rng, eps).mul(u_cur).normalize();
                    let w_try = full_weight(u_try);
                    let dw = w_try - w_cur;
                    if dw >= 0.0 || rng.gen_range(0.0_f64..1.0) < dw.exp() {
                        u_cur = u_try;
                        w_cur = w_try;
                    }
                }
                links[idx] = u_cur;
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct MixedCharacterRow {
    pub beta_f: f64,
    pub beta_a: f64,
    pub c0: f64,
    pub c_half: f64,
    pub c1: f64,
    pub c_three_halves: f64,
    pub c2: f64,
    pub all_spins_nonneg: bool,
    pub orbit1_rp_holds: bool,
    pub orbit2_rp_holds: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MonteCarloPoint {
    pub beta_f: f64,
    pub beta_a: f64,
    pub avg_plaquette_fund: f64,
    pub plaquette_stderr: f64,
    pub avg_plaquette_adj: f64,
    pub specific_heat_cv: f64,
    pub specific_heat_stderr: f64,
    pub w_1x1: f64,
    pub w_1x2: f64,
    pub w_2x2: f64,
    pub creutz_chi_1x1: f64,
    pub creutz_chi_2x2: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CrossoverPeakSummary {
    pub beta_a: f64,
    pub peak_beta_f: f64,
    pub peak_specific_heat_cv: f64,
    pub peak_specific_heat_stderr: f64,
    pub peak_plaquette_fund: f64,
    pub peak_plaquette_stderr: f64,
    pub relative_cv_peak_vs_pure_fund: f64,
    pub cv_diff_z_score_vs_pure_fund: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MixedActionMcAudit {
    pub lattice_size_l: usize,
    pub n_sites: usize,
    pub n_links: usize,
    pub n_triangles: usize,
    pub triangles_per_link: usize,
    pub orbit1_zero_crossing_verified: bool,
    pub thermalization_sweeps: usize,
    pub measurement_sweeps: usize,
    pub jackknife_blocks: usize,
    pub rng_seed: u64,
    pub character_positivity_rows: Vec<MixedCharacterRow>,
    pub mc_points: Vec<MonteCarloPoint>,
    pub peak_summaries: Vec<CrossoverPeakSummary>,
    pub negative_ba_smooths_cv_peak: bool,
    pub positive_ba_sharpens_cv_peak: bool,
}

fn su2_mixed_characters(beta_f: f64, beta_a: f64, max_two_j: usize) -> Vec<f64> {
    let quad_n = 1024_usize;
    let h = PI / (quad_n as f64);
    let mut vals = vec![0.0_f64; max_two_j + 1];
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        let c = th.cos();
        let s = th.sin();
        let act = beta_f * (1.0 - c) + beta_a * (1.0 - (4.0 * c * c - 1.0) / 3.0);
        let w = (-act).exp() * (2.0 / PI) * h * s;
        for (two_j, slot) in vals.iter_mut().enumerate() {
            let d = (two_j + 1) as f64;
            // c_j = (1 / d_j) int dU exp(-S(U)) chi_j(U)
            *slot += w * (d * th).sin() / d;
        }
    }
    vals
}

pub fn run_mixed_action_mc_audit(smoke: bool) -> MixedActionMcAudit {
    let l = 4_usize;
    let torus = D4Torus::new(l);
    assert_eq!(torus.l, 4);
    assert_eq!(torus.n_sites, 256);
    assert_eq!(torus.n_links, 3072);
    assert_eq!(torus.triangles.len(), 8192);

    // Verify exact Orbit-I zero-crossing for all 12 Orbit-I normals on D_4 roots
    let roots = positive_d4_roots_in_basis();
    let orbit1_normals: [[i32; 4]; 12] = [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, -1, -1, -1],
        [1, -1, -1, 1],
        [1, -1, 1, -1],
        [1, -1, 1, 1],
        [1, 1, -1, -1],
        [1, 1, -1, 1],
        [1, 1, 1, -1],
        [1, 1, 1, 1],
    ];
    let mut all_roots_24 = Vec::with_capacity(24);
    for &(_, r) in &roots {
        all_roots_24.push(r);
        all_roots_24.push([-r[0], -r[1], -r[2], -r[3]]);
    }
    let mut orbit1_zero_crossing_verified = true;
    for (i, n) in orbit1_normals.iter().enumerate() {
        let step = if i < 4 { 1 } else { 2 };
        for a in &all_roots_24 {
            for b in &all_roots_24 {
                let ab = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];
                if ab != 1 {
                    continue;
                }
                let da = a[0] * n[0] + a[1] * n[1] + a[2] * n[2] + a[3] * n[3];
                let db = b[0] * n[0] + b[1] * n[1] + b[2] * n[2] + b[3] * n[3];
                let span = 0.max(da.max(db)) - 0.min(da.min(db));
                if span > step {
                    orbit1_zero_crossing_verified = false;
                }
            }
        }
    }

    // Character expansion positivity audit across (beta_F, beta_A)
    let char_grid = [
        (0.5, 0.0),
        (1.3, 0.0),
        (1.3, 0.3),
        (1.3, -0.3),
        (0.0, 0.5),
        (0.0, -0.5),
    ];
    let mut character_positivity_rows = Vec::new();
    for &(bf, ba) in &char_grid {
        let cs = su2_mixed_characters(bf, ba, 12);
        let all_nonneg = cs.iter().all(|&c| c >= -1e-13);
        character_positivity_rows.push(MixedCharacterRow {
            beta_f: bf,
            beta_a: ba,
            c0: cs[0],
            c_half: cs[1],
            c1: cs[2],
            c_three_halves: cs[3],
            c2: cs[4],
            all_spins_nonneg: all_nonneg,
            orbit1_rp_holds: true,
            orbit2_rp_holds: all_nonneg,
        });
    }

    let rng_seed: u64 = 0xD450_2026_0001;
    let therm = if smoke { 24 } else { 80 };
    let meas = if smoke { 48 } else { 480 };
    let n_blocks = if smoke { 8 } else { 16 };
    let block_size = meas / n_blocks;
    let beta_as = [-0.3_f64, 0.0_f64, 0.3_f64];
    let beta_fs: Vec<f64> = if smoke {
        vec![0.5, 0.9, 1.3, 1.7, 2.1, 2.5]
    } else {
        vec![
            0.5, 0.7, 0.9, 1.05, 1.15, 1.25, 1.35, 1.45, 1.55, 1.7, 2.0, 2.5,
        ]
    };

    let mut mc_points = Vec::new();
    for (ba_idx, &ba) in beta_as.iter().enumerate() {
        let mut rng = ChaCha8Rng::seed_from_u64(rng_seed + (ba_idx as u64) * 1000);
        // Warm-start continuation along increasing beta_F from Haar-random initial configuration
        let mut links: Vec<Su2> = (0..torus.n_links)
            .map(|_| Su2::random_haar(&mut rng))
            .collect();
        for &bf in &beta_fs {
            for _ in 0..therm {
                torus.sweep(&mut links, &mut rng, bf, ba);
            }
            let mut pf_vals = Vec::with_capacity(meas);
            let mut pa_vals = Vec::with_capacity(meas);
            let mut s_vals = Vec::with_capacity(meas);
            let mut w11_sum = 0.0_f64;
            let mut w12_sum = 0.0_f64;
            let mut w22_sum = 0.0_f64;
            let mut w_count = 0_usize;

            for step in 0..meas {
                torus.sweep(&mut links, &mut rng, bf, ba);
                let (pf, pa, s_tot) = torus.avg_plaquette_and_action(&links, bf, ba);
                pf_vals.push(pf);
                pa_vals.push(pa);
                s_vals.push(s_tot);
                if step % 8 == 0 {
                    w11_sum += torus.measure_rhombus_wilson(&links, 1, 1);
                    w12_sum += torus.measure_rhombus_wilson(&links, 1, 2);
                    w22_sum += torus.measure_rhombus_wilson(&links, 2, 2);
                    w_count += 1;
                }
            }

            let m = meas as f64;
            let n_tri = torus.triangles.len() as f64;
            let mean_pf = pf_vals.iter().sum::<f64>() / m;
            let mean_pa = pa_vals.iter().sum::<f64>() / m;
            let mean_s = s_vals.iter().sum::<f64>() / m;
            let var_s = s_vals
                .iter()
                .map(|&v| (v - mean_s) * (v - mean_s))
                .sum::<f64>()
                / (m - 1.0);
            let cv = var_s / n_tri;

            // Blocked jackknife (leave-one-block-out across `n_blocks` contiguous blocks of size `block_size`)
            // accounts for Markov-chain autocorrelation for both <P_F> and C_V = Var(S) / N_Delta.
            let mut blk_sum_pf = vec![0.0_f64; n_blocks];
            let mut blk_sum_s = vec![0.0_f64; n_blocks];
            let mut blk_sum_s2 = vec![0.0_f64; n_blocks];
            for b in 0..n_blocks {
                let start = b * block_size;
                let end = start + block_size;
                for idx in start..end {
                    blk_sum_pf[b] += pf_vals[idx];
                    blk_sum_s[b] += s_vals[idx];
                    blk_sum_s2[b] += s_vals[idx] * s_vals[idx];
                }
            }
            let tot_pf: f64 = blk_sum_pf.iter().sum();
            let tot_s: f64 = blk_sum_s.iter().sum();
            let tot_s2: f64 = blk_sum_s2.iter().sum();
            let m_loo = (meas - block_size) as f64;
            let mut jk_pf = Vec::with_capacity(n_blocks);
            let mut jk_cv = Vec::with_capacity(n_blocks);
            for b in 0..n_blocks {
                let pf_loo = (tot_pf - blk_sum_pf[b]) / m_loo;
                let s_loo = (tot_s - blk_sum_s[b]) / m_loo;
                let s2_loo = (tot_s2 - blk_sum_s2[b]) / m_loo;
                let var_s_loo = ((s2_loo - s_loo * s_loo) * m_loo / (m_loo - 1.0)).max(0.0);
                jk_pf.push(pf_loo);
                jk_cv.push(var_s_loo / n_tri);
            }
            let nb = n_blocks as f64;
            let jk_pf_mean = jk_pf.iter().sum::<f64>() / nb;
            let jk_cv_mean = jk_cv.iter().sum::<f64>() / nb;
            let pf_se = (((nb - 1.0) / nb)
                * jk_pf
                    .iter()
                    .map(|&v| (v - jk_pf_mean) * (v - jk_pf_mean))
                    .sum::<f64>())
            .sqrt();
            let cv_se = (((nb - 1.0) / nb)
                * jk_cv
                    .iter()
                    .map(|&v| (v - jk_cv_mean) * (v - jk_cv_mean))
                    .sum::<f64>())
            .sqrt();

            let wc = w_count.max(1) as f64;
            let w11 = w11_sum / wc;
            let w12 = w12_sum / wc;
            let w22 = w22_sum / wc;
            let chi11 = if w11 > 1e-12 { -w11.ln() } else { 20.0 };
            let chi22 = if w11 > 1e-9 && w12 > 1e-9 && w22 > 1e-9 {
                let ratio = (w22 * w11) / (w12 * w12);
                if ratio > 1e-12 {
                    Some(-ratio.ln())
                } else {
                    None
                }
            } else {
                None
            };

            mc_points.push(MonteCarloPoint {
                beta_f: bf,
                beta_a: ba,
                avg_plaquette_fund: mean_pf,
                plaquette_stderr: pf_se,
                avg_plaquette_adj: mean_pa,
                specific_heat_cv: cv,
                specific_heat_stderr: cv_se,
                w_1x1: w11,
                w_1x2: w12,
                w_2x2: w22,
                creutz_chi_1x1: chi11,
                creutz_chi_2x2: chi22,
            });
        }
    }

    let mut raw_peaks = Vec::new();
    for &ba in &beta_as {
        let best = mc_points
            .iter()
            .filter(|p| (p.beta_a - ba).abs() < 1e-12)
            .max_by(|a, b| a.specific_heat_cv.total_cmp(&b.specific_heat_cv))
            .expect("non-empty beta_F sweep");
        raw_peaks.push((
            ba,
            best.beta_f,
            best.specific_heat_cv,
            best.specific_heat_stderr,
            best.avg_plaquette_fund,
            best.plaquette_stderr,
        ));
    }
    let pure_fund = raw_peaks
        .iter()
        .find(|p| p.0.abs() < 1e-12)
        .expect("ba=0 present");
    let pure_fund_cv = pure_fund.2;
    let pure_fund_cv_se = pure_fund.3;

    let peak_summaries: Vec<CrossoverPeakSummary> = raw_peaks
        .iter()
        .map(|&(ba, pbf, pcv, pcv_se, ppf, ppf_se)| {
            let denom = (pcv_se * pcv_se + pure_fund_cv_se * pure_fund_cv_se).sqrt();
            let z = if ba.abs() < 1e-12 || denom <= 1e-15 {
                0.0
            } else {
                (pcv - pure_fund_cv) / denom
            };
            CrossoverPeakSummary {
                beta_a: ba,
                peak_beta_f: pbf,
                peak_specific_heat_cv: pcv,
                peak_specific_heat_stderr: pcv_se,
                peak_plaquette_fund: ppf,
                peak_plaquette_stderr: ppf_se,
                relative_cv_peak_vs_pure_fund: pcv / pure_fund_cv,
                cv_diff_z_score_vs_pure_fund: z,
            }
        })
        .collect();

    let neg_cv = peak_summaries
        .iter()
        .find(|p| (p.beta_a + 0.3).abs() < 1e-12)
        .unwrap()
        .peak_specific_heat_cv;
    let pos_cv = peak_summaries
        .iter()
        .find(|p| (p.beta_a - 0.3).abs() < 1e-12)
        .unwrap()
        .peak_specific_heat_cv;

    MixedActionMcAudit {
        lattice_size_l: l,
        n_sites: torus.n_sites,
        n_links: torus.n_links,
        n_triangles: torus.triangles.len(),
        triangles_per_link: 8,
        orbit1_zero_crossing_verified,
        thermalization_sweeps: therm,
        measurement_sweeps: meas,
        jackknife_blocks: n_blocks,
        rng_seed,
        character_positivity_rows,
        mc_points,
        peak_summaries,
        negative_ba_smooths_cv_peak: neg_cv < pure_fund_cv,
        positive_ba_sharpens_cv_peak: pos_cv > pure_fund_cv,
    }
}
