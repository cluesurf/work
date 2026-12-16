#![forbid(unsafe_code)]
#![deny(warnings)]

use std::collections::BTreeMap;
use std::f64::consts::PI;

use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

/// Unit quaternion representing an SU(2) element `q = (a0, a1, a2, a3)` with `|q| = 1`.
/// Fundamental trace is `Tr(U) = 2 * a0`.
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

    /// SO(3)-isotropic small SU(2) Metropolis proposal using unit-ball rejection.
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
        loop {
            let a0: f64 = rng.gen_range(-1.0..1.0);
            let y: f64 = rng.gen_range(0.0..1.0);
            if y * y <= 1.0 - a0 * a0 {
                return a0;
            }
        }
    }
    if alpha < 0.8 {
        loop {
            let a0: f64 = rng.gen_range(-1.0..1.0);
            let y: f64 = rng.gen_range(0.0..1.0);
            let prob = (1.0 - a0 * a0).sqrt() * (alpha * (a0 - 1.0)).exp();
            if y <= prob {
                return a0;
            }
        }
    }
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
    x.mul(v_hat.dag()).normalize()
}

/// D_4 lattice basis in Z^4.
const D4_BASIS: [[i32; 4]; 4] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 1, -1, 0],
    [0, 0, 1, -1],
];

fn positive_d4_roots_in_basis() -> Vec<([i32; 4], [i32; 4])> {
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

#[derive(Debug, Clone, Copy)]
struct OrientedLink {
    idx: usize,
    rev: bool,
}

#[derive(Debug, Clone, Copy)]
struct Triangle {
    links: [OrientedLink; 3],
}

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
    staples: Vec<[Staple; 8]>,
    rhombus_planes: Vec<(usize, usize)>,
    /// The 4 basis-vector link directions `(dir_idx, is_reversed)` along `b_0, b_1, b_2, b_3`
    /// used for exact L-step Polyakov loops wrapping each torus cycle.
    basis_polyakov_dirs: [(usize, bool); 4],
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

        let mut diff_map: BTreeMap<[i32; 4], (usize, bool)> = BTreeMap::new();
        for (dir, &(bc, _)) in roots.iter().enumerate() {
            diff_map.insert(bc, (dir, false));
            diff_map.insert([-bc[0], -bc[1], -bc[2], -bc[3]], (dir, true));
        }

        let basis_polyakov_dirs = [
            *diff_map.get(&[1, 0, 0, 0]).expect("b0 is a D4 root"),
            *diff_map.get(&[0, 1, 0, 0]).expect("b1 is a D4 root"),
            *diff_map.get(&[0, 0, 1, 0]).expect("b2 is a D4 root"),
            *diff_map.get(&[0, 0, 0, 1]).expect("b3 is a D4 root"),
        ];

        let mut shift_fwd = vec![0_usize; n_sites * 12];
        for s in 0..n_sites {
            let c = coords_of(s);
            for (dir, &(bc, _)) in roots.iter().enumerate() {
                shift_fwd[s * 12 + dir] = idx_site(shift_coord(c, bc));
            }
        }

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
                    let l0 = if !rev_a {
                        OrientedLink { idx: s * 12 + dir_a, rev: false }
                    } else {
                        OrientedLink { idx: s1 * 12 + dir_a, rev: true }
                    };
                    let diff12 = [bb[0] - ba[0], bb[1] - ba[1], bb[2] - ba[2], bb[3] - ba[3]];
                    let &(dir_12, rev_12) = diff_map.get(&diff12).expect("valid D4 root diff");
                    let l1 = if !rev_12 {
                        OrientedLink { idx: s1 * 12 + dir_12, rev: false }
                    } else {
                        OrientedLink { idx: s2 * 12 + dir_12, rev: true }
                    };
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

        let mut staples_vec: Vec<Vec<Staple>> = vec![Vec::with_capacity(8); n_links];
        for tri in &triangles {
            for pos in 0..3 {
                let target = tri.links[pos];
                let next1 = tri.links[(pos + 1) % 3];
                let next2 = tri.links[(pos + 2) % 3];
                if !target.rev {
                    staples_vec[target.idx].push(Staple { l1: next1, l2: next2 });
                } else {
                    staples_vec[target.idx].push(Staple {
                        l1: OrientedLink { idx: next2.idx, rev: !next2.rev },
                        l2: OrientedLink { idx: next1.idx, rev: !next1.rev },
                    });
                }
            }
        }
        let staples: Vec<[Staple; 8]> = staples_vec
            .into_iter()
            .map(|v| {
                assert_eq!(v.len(), 8, "every D4 link must belong to exactly 8 triangles");
                [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]]
            })
            .collect();

        Self {
            l,
            n_sites,
            n_links,
            triangles,
            staples,
            rhombus_planes,
            basis_polyakov_dirs,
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

    /// Measure spatially averaged `|L_P|` averaged over the 4 basis torus directions `b_0..b_3`.
    fn measure_polyakov_abs(&self, links: &[Su2]) -> f64 {
        let l = self.l;
        let idx_site = |c: [usize; 4]| -> usize {
            ((c[0] * l + c[1]) * l + c[2]) * l + c[3]
        };
        let mut dir_abs_sum = 0.0_f64;
        for (axis, &(dir_idx, rev)) in self.basis_polyakov_dirs.iter().enumerate() {
            // Fix coordinate `axis = 0` and iterate over the L^3 base spatial sites.
            let mut spatial_sum = 0.0_f64;
            let spatial_count = l * l * l;
            for a in 0..l {
                for b in 0..l {
                    for c in 0..l {
                        let mut coords = [0_usize; 4];
                        let mut rem = [a, b, c];
                        let mut r_i = 0;
                        for ax in 0..4 {
                            if ax != axis {
                                coords[ax] = rem[r_i];
                                r_i += 1;
                            }
                        }
                        let mut cur = idx_site(coords);
                        let mut acc = Su2::ID;
                        for _ in 0..l {
                            if !rev {
                                acc = acc.mul(links[cur * 12 + dir_idx]);
                                cur = self.shift_fwd[cur * 12 + dir_idx];
                            } else {
                                // Step along +b_axis when dir_idx points along -b_axis
                                coords[axis] = (coords[axis] + 1) % l;
                                let next = idx_site(coords);
                                acc = acc.mul(links[next * 12 + dir_idx].dag());
                                cur = next;
                            }
                        }
                        let _ = &mut rem;
                        spatial_sum += acc.half_trace();
                    }
                }
            }
            dir_abs_sum += (spatial_sum / (spatial_count as f64)).abs();
        }
        dir_abs_sum / 4.0
    }

    /// Measure `W(p, q)` rhombus Wilson loops along D_4 triangular planes.
    fn measure_rhombus_wilson(&self, links: &[Su2], p: usize, q: usize) -> f64 {
        let mut sum = 0.0_f64;
        let mut count = 0_usize;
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
                sum += acc.mul(acc2.dag()).half_trace();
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
                for _ in 0..2 {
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
pub struct VolumeGeometrySummary {
    pub lattice_size_l: usize,
    pub n_sites: usize,
    pub n_links: usize,
    pub n_triangles: usize,
    pub thermalization_sweeps: usize,
    pub measurement_sweeps: usize,
    pub jackknife_blocks: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct MultiVolumeMcPoint {
    pub lattice_size_l: usize,
    pub beta_a: f64,
    pub beta_f: f64,
    pub avg_plaquette_fund: f64,
    pub plaquette_stderr: f64,
    pub avg_plaquette_adj: f64,
    pub specific_heat_cv: f64,
    pub specific_heat_stderr: f64,
    pub binder_cumulant_v_l: f64,
    pub polyakov_abs_mean: f64,
    pub polyakov_abs_stderr: f64,
    pub w_1x1: f64,
    pub w_1x2: f64,
    pub w_2x2: f64,
    pub creutz_chi_1x1: f64,
    pub creutz_chi_2x2: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct VolumePeakRow {
    pub lattice_size_l: usize,
    pub n_sites: usize,
    pub beta_a: f64,
    pub peak_beta_f: f64,
    pub peak_specific_heat_cv: f64,
    pub peak_specific_heat_stderr: f64,
    pub peak_plaquette_fund: f64,
    pub peak_binder_cumulant_v_l: f64,
    pub peak_polyakov_abs: f64,
    pub peak_creutz_chi_1x1: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct FssScalingSummary {
    pub beta_a: f64,
    pub cv_peak_l3: f64,
    pub cv_peak_l3_stderr: f64,
    pub cv_peak_l4: f64,
    pub cv_peak_l4_stderr: f64,
    pub cv_peak_l6: f64,
    pub cv_peak_l6_stderr: f64,
    pub ratio_l6_over_l4: f64,
    pub ratio_l6_over_l4_stderr: f64,
    pub first_order_benchmark_l6_over_l4: f64,
    pub ratio_l6_over_l3: f64,
    pub first_order_benchmark_l6_over_l3: f64,
    pub binder_min_l6: f64,
    pub smooth_o1_crossover_confirmed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MultiVolumeFssAudit {
    pub rng_seed: u64,
    pub volumes: Vec<VolumeGeometrySummary>,
    pub beta_a_slices: Vec<f64>,
    pub mc_points: Vec<MultiVolumeMcPoint>,
    pub volume_peaks: Vec<VolumePeakRow>,
    pub fss_summaries: Vec<FssScalingSummary>,
    pub all_slices_saturate_o1_below_first_order: bool,
    pub negative_ba_monotonically_smooths_l6_peak: bool,
}

fn blocked_jackknife_se(blocks: &[f64]) -> f64 {
    let nb = blocks.len() as f64;
    let mean = blocks.iter().sum::<f64>() / nb;
    (((nb - 1.0) / nb) * blocks.iter().map(|&v| (v - mean) * (v - mean)).sum::<f64>()).sqrt()
}

pub fn run_multi_volume_fss_audit(smoke: bool) -> MultiVolumeFssAudit {
    let rng_seed: u64 = 0xD460_2026_0006;
    let beta_a_slices = vec![0.0_f64, -0.3_f64, -0.5_f64];

    // Sweep schedules tuned so full release run (including L = 6 -> 1,296 sites, 41,472 triangles)
    // finishes cleanly under 15 seconds while giving tight blocked-jackknife error bars.
    let volume_configs: [(usize, usize, usize, usize); 3] = if smoke {
        [(3, 16, 32, 8), (4, 16, 32, 8), (6, 12, 24, 6)]
    } else {
        [(3, 60, 240, 12), (4, 60, 200, 10), (6, 36, 96, 8)]
    };

    // Peak-centered beta_F grids per beta_A (the crossover peak shifts slightly upward as beta_A decreases).
    let beta_fs_for = |ba: f64| -> Vec<f64> {
        if smoke {
            if (ba + 0.5).abs() < 1e-9 {
                vec![1.1, 1.45, 1.7, 2.0]
            } else if (ba + 0.3).abs() < 1e-9 {
                vec![1.0, 1.35, 1.55, 1.85]
            } else {
                vec![0.9, 1.2, 1.35, 1.65]
            }
        } else if (ba + 0.5).abs() < 1e-9 {
            vec![1.15, 1.40, 1.55, 1.65, 1.75, 1.90, 2.15]
        } else if (ba + 0.3).abs() < 1e-9 {
            vec![1.05, 1.25, 1.40, 1.50, 1.60, 1.75, 2.00]
        } else {
            vec![0.95, 1.15, 1.25, 1.35, 1.45, 1.60, 1.85]
        }
    };

    let mut volumes = Vec::with_capacity(3);
    let mut mc_points = Vec::new();
    let mut volume_peaks = Vec::new();

    for &(l, therm, meas, n_blocks) in &volume_configs {
        let torus = D4Torus::new(l);
        assert_eq!(torus.n_sites, l * l * l * l);
        assert_eq!(torus.n_links, 12 * torus.n_sites);
        assert_eq!(torus.triangles.len(), 32 * torus.n_sites);
        assert_eq!(meas % n_blocks, 0);
        let block_size = meas / n_blocks;

        volumes.push(VolumeGeometrySummary {
            lattice_size_l: l,
            n_sites: torus.n_sites,
            n_links: torus.n_links,
            n_triangles: torus.triangles.len(),
            thermalization_sweeps: therm,
            measurement_sweeps: meas,
            jackknife_blocks: n_blocks,
        });

        let wilson_stride = if l == 6 { 12 } else { 8 };

        for (ba_idx, &ba) in beta_a_slices.iter().enumerate() {
            let mut rng = ChaCha8Rng::seed_from_u64(
                rng_seed + (l as u64) * 100_000 + (ba_idx as u64) * 1_000,
            );
            let mut links: Vec<Su2> = (0..torus.n_links)
                .map(|_| Su2::random_haar(&mut rng))
                .collect();
            let beta_fs = beta_fs_for(ba);

            for &bf in &beta_fs {
                for _ in 0..therm {
                    torus.sweep(&mut links, &mut rng, bf, ba);
                }

                let mut pf_vals = Vec::with_capacity(meas);
                let mut pa_vals = Vec::with_capacity(meas);
                let mut s_vals = Vec::with_capacity(meas);
                let mut poly_vals = Vec::with_capacity(meas);
                let mut w11_sum = 0.0_f64;
                let mut w12_sum = 0.0_f64;
                let mut w22_sum = 0.0_f64;
                let mut w_count = 0_usize;

                for step in 0..meas {
                    torus.sweep(&mut links, &mut rng, bf, ba);
                    let (pf, pa, s_tot) = torus.avg_plaquette_and_action(&links, bf, ba);
                    let poly = torus.measure_polyakov_abs(&links);
                    pf_vals.push(pf);
                    pa_vals.push(pa);
                    s_vals.push(s_tot);
                    poly_vals.push(poly);
                    if step % wilson_stride == 0 {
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
                let mean_poly = poly_vals.iter().sum::<f64>() / m;

                let var_s = s_vals
                    .iter()
                    .map(|&v| (v - mean_s) * (v - mean_s))
                    .sum::<f64>()
                    / (m - 1.0);
                let cv = var_s / n_tri;

                let mean_s2 = s_vals.iter().map(|&v| v * v).sum::<f64>() / m;
                let mean_s4 = s_vals.iter().map(|&v| v * v * v * v).sum::<f64>() / m;
                let binder_v_l = 1.0 - mean_s4 / (3.0 * mean_s2 * mean_s2);

                // Blocked jackknife for <P_F>, C_V, and <|L_P|>
                let mut blk_pf = vec![0.0_f64; n_blocks];
                let mut blk_s = vec![0.0_f64; n_blocks];
                let mut blk_s2 = vec![0.0_f64; n_blocks];
                let mut blk_poly = vec![0.0_f64; n_blocks];
                for b in 0..n_blocks {
                    let start = b * block_size;
                    let end = start + block_size;
                    for idx in start..end {
                        blk_pf[b] += pf_vals[idx];
                        blk_s[b] += s_vals[idx];
                        blk_s2[b] += s_vals[idx] * s_vals[idx];
                        blk_poly[b] += poly_vals[idx];
                    }
                }
                let tot_pf: f64 = blk_pf.iter().sum();
                let tot_s: f64 = blk_s.iter().sum();
                let tot_s2: f64 = blk_s2.iter().sum();
                let tot_poly: f64 = blk_poly.iter().sum();
                let m_loo = (meas - block_size) as f64;

                let mut jk_pf = Vec::with_capacity(n_blocks);
                let mut jk_cv = Vec::with_capacity(n_blocks);
                let mut jk_poly = Vec::with_capacity(n_blocks);
                for b in 0..n_blocks {
                    jk_pf.push((tot_pf - blk_pf[b]) / m_loo);
                    jk_poly.push((tot_poly - blk_poly[b]) / m_loo);
                    let s_loo = (tot_s - blk_s[b]) / m_loo;
                    let s2_loo = (tot_s2 - blk_s2[b]) / m_loo;
                    let var_loo = ((s2_loo - s_loo * s_loo) * m_loo / (m_loo - 1.0)).max(0.0);
                    jk_cv.push(var_loo / n_tri);
                }

                let pf_se = blocked_jackknife_se(&jk_pf);
                let cv_se = blocked_jackknife_se(&jk_cv);
                let poly_se = blocked_jackknife_se(&jk_poly);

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

                mc_points.push(MultiVolumeMcPoint {
                    lattice_size_l: l,
                    beta_a: ba,
                    beta_f: bf,
                    avg_plaquette_fund: mean_pf,
                    plaquette_stderr: pf_se,
                    avg_plaquette_adj: mean_pa,
                    specific_heat_cv: cv,
                    specific_heat_stderr: cv_se,
                    binder_cumulant_v_l: binder_v_l,
                    polyakov_abs_mean: mean_poly,
                    polyakov_abs_stderr: poly_se,
                    w_1x1: w11,
                    w_1x2: w12,
                    w_2x2: w22,
                    creutz_chi_1x1: chi11,
                    creutz_chi_2x2: chi22,
                });
            }

            let best = mc_points
                .iter()
                .filter(|p| p.lattice_size_l == l && (p.beta_a - ba).abs() < 1e-12)
                .max_by(|a, b| a.specific_heat_cv.total_cmp(&b.specific_heat_cv))
                .expect("non-empty beta_F sweep");
            volume_peaks.push(VolumePeakRow {
                lattice_size_l: l,
                n_sites: torus.n_sites,
                beta_a: ba,
                peak_beta_f: best.beta_f,
                peak_specific_heat_cv: best.specific_heat_cv,
                peak_specific_heat_stderr: best.specific_heat_stderr,
                peak_plaquette_fund: best.avg_plaquette_fund,
                peak_binder_cumulant_v_l: best.binder_cumulant_v_l,
                peak_polyakov_abs: best.polyakov_abs_mean,
                peak_creutz_chi_1x1: best.creutz_chi_1x1,
            });
        }
    }

    let mut fss_summaries = Vec::with_capacity(beta_a_slices.len());
    for &ba in &beta_a_slices {
        let p3 = volume_peaks
            .iter()
            .find(|p| p.lattice_size_l == 3 && (p.beta_a - ba).abs() < 1e-12)
            .unwrap();
        let p4 = volume_peaks
            .iter()
            .find(|p| p.lattice_size_l == 4 && (p.beta_a - ba).abs() < 1e-12)
            .unwrap();
        let p6 = volume_peaks
            .iter()
            .find(|p| p.lattice_size_l == 6 && (p.beta_a - ba).abs() < 1e-12)
            .unwrap();

        let ratio_64 = p6.peak_specific_heat_cv / p4.peak_specific_heat_cv;
        let rel6 = p6.peak_specific_heat_stderr / p6.peak_specific_heat_cv;
        let rel4 = p4.peak_specific_heat_stderr / p4.peak_specific_heat_cv;
        let ratio_64_se = ratio_64 * (rel6 * rel6 + rel4 * rel4).sqrt();
        let ratio_63 = p6.peak_specific_heat_cv / p3.peak_specific_heat_cv;

        let binder_min_l6 = mc_points
            .iter()
            .filter(|p| p.lattice_size_l == 6 && (p.beta_a - ba).abs() < 1e-12)
            .map(|p| p.binder_cumulant_v_l)
            .fold(f64::INFINITY, f64::min);

        let smooth_ok = ratio_64 < 2.0 && ratio_63 < 3.0 && binder_min_l6 > 0.66;
        fss_summaries.push(FssScalingSummary {
            beta_a: ba,
            cv_peak_l3: p3.peak_specific_heat_cv,
            cv_peak_l3_stderr: p3.peak_specific_heat_stderr,
            cv_peak_l4: p4.peak_specific_heat_cv,
            cv_peak_l4_stderr: p4.peak_specific_heat_stderr,
            cv_peak_l6: p6.peak_specific_heat_cv,
            cv_peak_l6_stderr: p6.peak_specific_heat_stderr,
            ratio_l6_over_l4: ratio_64,
            ratio_l6_over_l4_stderr: ratio_64_se,
            first_order_benchmark_l6_over_l4: (6.0_f64 / 4.0).powi(4),
            ratio_l6_over_l3: ratio_63,
            first_order_benchmark_l6_over_l3: (6.0_f64 / 3.0).powi(4),
            binder_min_l6,
            smooth_o1_crossover_confirmed: smooth_ok,
        });
    }

    let all_saturate = fss_summaries.iter().all(|s| s.smooth_o1_crossover_confirmed);
    let l6_ba0 = fss_summaries
        .iter()
        .find(|s| s.beta_a.abs() < 1e-12)
        .unwrap()
        .cv_peak_l6;
    let l6_ba03 = fss_summaries
        .iter()
        .find(|s| (s.beta_a + 0.3).abs() < 1e-12)
        .unwrap()
        .cv_peak_l6;
    let l6_ba05 = fss_summaries
        .iter()
        .find(|s| (s.beta_a + 0.5).abs() < 1e-12)
        .unwrap()
        .cv_peak_l6;

    MultiVolumeFssAudit {
        rng_seed,
        volumes,
        beta_a_slices,
        mc_points,
        volume_peaks,
        fss_summaries,
        all_slices_saturate_o1_below_first_order: all_saturate,
        negative_ba_monotonically_smooths_l6_peak: l6_ba05 < l6_ba03 && l6_ba03 < l6_ba0,
    }
}
