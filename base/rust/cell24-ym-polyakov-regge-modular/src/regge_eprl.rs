//! Discrete linearized Regge-Einstein Bianchi identity on simplicial 4-complexes,
//! `D_4` spin-2 Lichnerowicz graviton positivity vs Fierz-Pauli ghost wall, and
//! curved multi-hinge `SL(2, ℂ)` EPRL spin-foam saddle Hessian stability vs Barrett-Crane.

use std::collections::BTreeMap;
use std::f64::consts::PI;

use base::linalg::symmetric_eigen_sorted;
use nalgebra::{DMatrix, SMatrix};
use num_complex::Complex64;
use serde::Serialize;

/// Exact Euclidean 4-simplex geometry from its `10` squared edge lengths `l_sq[a][b]` (`0 ≤ a, b < 5`).
/// Returns `(volume_4, triangle_areas[5][5], dihedral_angles[5][5])`, where entry `(p, q)` (`p ≠ q`)
/// corresponds to the triangular hinge opposite vertices `p` and `q`.
fn simplex4_geometry_from_lsq(l_sq: &[[f64; 5]; 5]) -> (f64, [[f64; 5]; 5], [[f64; 5]; 5]) {
    let mut cm = SMatrix::<f64, 6, 6>::zeros();
    for i in 0..5 {
        cm[(0, i + 1)] = 1.0;
        cm[(i + 1, 0)] = 1.0;
        for j in 0..5 {
            cm[(i + 1, j + 1)] = l_sq[i][j];
        }
    }
    let det_cm = cm.determinant();
    let v4_sq = (-det_cm) / 9216.0;
    assert!(v4_sq > 1e-14, "degenerate 4-simplex: v4_sq = {v4_sq}");
    let vol4 = v4_sq.sqrt();

    let mut dihedrals = [[0.0_f64; 5]; 5];
    let mut areas = [[0.0_f64; 5]; 5];

    for p in 0..5 {
        for q in (p + 1)..5 {
            let tri: Vec<usize> = (0..5).filter(|&v| v != p && v != q).collect();
            let a2 = l_sq[tri[0]][tri[1]];
            let b2 = l_sq[tri[1]][tri[2]];
            let c2 = l_sq[tri[0]][tri[2]];
            let area = 0.25 * (2.0 * (a2 * b2 + b2 * c2 + c2 * a2) - a2 * a2 - b2 * b2 - c2 * c2)
                .max(0.0)
                .sqrt();
            areas[p][q] = area;
            areas[q][p] = area;
        }
    }

    // Exact outward-normal dihedral angles from 4 x 4 Gram matrix inverse Q = G^{-1}
    let mut g = SMatrix::<f64, 4, 4>::zeros();
    for i in 0..4 {
        for j in 0..4 {
            g[(i, j)] = 0.5 * (l_sq[0][i + 1] + l_sq[0][j + 1] - l_sq[i + 1][j + 1]);
        }
    }
    let q_mat = g.try_inverse().expect("invertible 4x4 Gram matrix");
    let mut normals = [[0.0_f64; 4]; 5];
    normals[0] = [1.0, 1.0, 1.0, 1.0];
    for k in 0..4 {
        normals[k + 1][k] = -1.0;
    }
    let q_dot = |u: [f64; 4], v: [f64; 4]| -> f64 {
        let mut s = 0.0;
        for i in 0..4 {
            for j in 0..4 {
                s += u[i] * q_mat[(i, j)] * v[j];
            }
        }
        s
    };
    for p in 0..5 {
        let np = q_dot(normals[p], normals[p]).sqrt();
        for q in (p + 1)..5 {
            let nq = q_dot(normals[q], normals[q]).sqrt();
            let cos_th = (-q_dot(normals[p], normals[q]) / (np * nq)).clamp(-1.0, 1.0);
            let th = cos_th.acos();
            dihedrals[p][q] = th;
            dihedrals[q][p] = th;
        }
    }

    (vol4, areas, dihedrals)
}

/// Strictly interior-vertex `1-to-5` Pachner subdivided 4-simplex complex (`6` vertices,
/// `15` edges, `5` 4-simplices, `10` interior triangular hinges around strictly interior vertex `v_5`).
/// Displacing `v_5` along any `ξ ∈ ℝ^4` leaves every boundary edge and boundary dihedral invariant,
/// giving an exact test of the discrete linearized Bianchi identity `D_{int}^T G = 0` and
/// `D_{int}^T H_{Regge} = 0` at flat background versus `O(ε)` breaking at curved deficits.
struct InteriorStarComplex {
    positions: Vec<[f64; 4]>,
    simplices: Vec<[usize; 5]>,
    edges: Vec<[usize; 2]>,
    edge_index: BTreeMap<(usize, usize), usize>,
    flat_lengths: Vec<f64>,
}

impl InteriorStarComplex {
    fn build() -> Self {
        // Outer regular-ish non-degenerate 4-simplex in R^4 + barycenter as strictly interior vertex 5
        let outer = [
            [0.0, 0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0, 0.0],
            [0.5, 0.8660254037844386, 0.0, 0.0],
            [0.5, 0.2886751345948129, 0.816496580927726, 0.0],
            [0.5, 0.2886751345948129, 0.2041241452319315, 0.7905694150420949],
        ];
        let mut center = [0.0_f64; 4];
        for v in &outer {
            for mu in 0..4 {
                center[mu] += 0.2 * v[mu];
            }
        }
        // Shift slightly off exact centroid to avoid accidental symmetry cancellations
        center[0] += 0.03;
        center[1] -= 0.02;
        center[2] += 0.015;
        center[3] -= 0.01;

        let mut positions = outer.to_vec();
        positions.push(center);

        let simplices = vec![
            [1, 2, 3, 4, 5],
            [0, 2, 3, 4, 5],
            [0, 1, 3, 4, 5],
            [0, 1, 2, 4, 5],
            [0, 1, 2, 3, 5],
        ];

        let mut edges = Vec::new();
        let mut edge_index = BTreeMap::new();
        for u in 0..6 {
            for v in (u + 1)..6 {
                let idx = edges.len();
                edges.push([u, v]);
                edge_index.insert((u, v), idx);
            }
        }
        let flat_lengths: Vec<f64> = edges
            .iter()
            .map(|&[u, v]| {
                (0..4)
                    .map(|k| (positions[u][k] - positions[v][k]).powi(2))
                    .sum::<f64>()
                    .sqrt()
            })
            .collect();

        Self {
            positions,
            simplices,
            edges,
            edge_index,
            flat_lengths,
        }
    }

    fn simplex_lsq(&self, s: &[usize; 5], ell: &[f64]) -> [[f64; 5]; 5] {
        let mut lsq = [[0.0_f64; 5]; 5];
        for a in 0..5 {
            for b in (a + 1)..5 {
                let u = s[a].min(s[b]);
                let v = s[a].max(s[b]);
                let l = ell[self.edge_index[&(u, v)]];
                lsq[a][b] = l * l;
                lsq[b][a] = l * l;
            }
        }
        lsq
    }

    fn flat_target_angles(&self) -> BTreeMap<[usize; 3], f64> {
        let mut sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for s in &self.simplices {
            let (_, _, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &self.flat_lengths));
            for p in 0..5 {
                for q in (p + 1)..5 {
                    let mut tri = [0_usize; 3];
                    let mut t = 0;
                    for r in 0..5 {
                        if r != p && r != q {
                            tri[t] = s[r];
                            t += 1;
                        }
                    }
                    tri.sort();
                    *sums.entry(tri).or_insert(0.0) += dih[p][q];
                }
            }
        }
        sums
    }

    fn eval_action(&self, ell: &[f64], targets: &BTreeMap<[usize; 3], f64>) -> (f64, f64) {
        let mut angle_sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        let mut area_map: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for s in &self.simplices {
            let (_, areas, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, ell));
            for p in 0..5 {
                for q in (p + 1)..5 {
                    let mut tri = [0_usize; 3];
                    let mut t = 0;
                    for r in 0..5 {
                        if r != p && r != q {
                            tri[t] = s[r];
                            t += 1;
                        }
                    }
                    tri.sort();
                    *angle_sums.entry(tri).or_insert(0.0) += dih[p][q];
                    area_map.insert(tri, areas[p][q]);
                }
            }
        }
        let mut action = 0.0_f64;
        let mut mean_int_eps = 0.0_f64;
        let mut n_int = 0_usize;
        for (tri, &target) in targets {
            let eps = target - angle_sums[tri];
            action += area_map[tri] * eps;
            if tri.contains(&5) {
                mean_int_eps += eps;
                n_int += 1;
            }
        }
        (action, mean_int_eps / (n_int as f64))
    }

    /// Exact `15 × 4` interior-vertex diffeomorphism Jacobian `D_{e, μ} = ∂ℓ_e / ∂x_5^μ`.
    fn interior_diffeo_jacobian(&self) -> DMatrix<f64> {
        let mut d = DMatrix::<f64>::zeros(self.edges.len(), 4);
        for (e_idx, &[u, v]) in self.edges.iter().enumerate() {
            if v == 5 {
                let l = self.flat_lengths[e_idx];
                for mu in 0..4 {
                    d[(e_idx, mu)] = (self.positions[5][mu] - self.positions[u][mu]) / l;
                }
            }
        }
        d
    }

    /// Exact Schläfli-reduced gradient `G_e = ∑_{h ∋ e} (∂A_h/∂ℓ_e) ε_h` and Hessian `H = ∂^2 S_R/∂ℓ^2`
    /// evaluated directly via fourth-order / central finite differences.
    fn audit_interior_bianchi(&self, delta_interior: f64) -> InteriorStarBianchiRow {
        let targets = self.flat_target_angles();
        let mut ell = self.flat_lengths.clone();
        // Stretch the 5 interior spokes (u, 5) by (1 + delta_interior) to create uniform negative/positive deficit
        for (e_idx, &[_, v]) in self.edges.iter().enumerate() {
            if v == 5 {
                ell[e_idx] *= 1.0 + delta_interior;
            }
        }
        let (_, mean_eps) = self.eval_action(&ell, &targets);

        // Schläfli residual on all 5 sub-simplices
        let h_sch = 1e-6;
        let mut max_sch = 0.0_f64;
        for s in &self.simplices {
            let (_, areas0, _) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &ell));
            for a in 0..5 {
                for b in (a + 1)..5 {
                    let u = s[a].min(s[b]);
                    let v = s[a].max(s[b]);
                    let e_idx = self.edge_index[&(u, v)];
                    let mut ep = ell.clone();
                    let mut em = ell.clone();
                    ep[e_idx] += h_sch;
                    em[e_idx] -= h_sch;
                    let (_, _, dp) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &ep));
                    let (_, _, dm) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &em));
                    let mut res = 0.0_f64;
                    for p in 0..5 {
                        for q in (p + 1)..5 {
                            res += areas0[p][q] * (dp[p][q] - dm[p][q]) / (2.0 * h_sch);
                        }
                    }
                    max_sch = max_sch.max(res.abs());
                }
            }
        }

        // Exact analytic Regge gradient G_e = ∑_{h ∋ e} (∂A_h/∂ℓ_e) ε_h (zero finite-difference cancellation!)
        let ne = ell.len();
        let eval_grad = |l_cur: &[f64]| -> Vec<f64> {
            let mut angle_sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
            for s in &self.simplices {
                let (_, _, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, l_cur));
                for p in 0..5 {
                    for q in (p + 1)..5 {
                        let mut tri = [0_usize; 3];
                        let mut t = 0;
                        for r in 0..5 {
                            if r != p && r != q {
                                tri[t] = s[r];
                                t += 1;
                            }
                        }
                        tri.sort();
                        *angle_sums.entry(tri).or_insert(0.0) += dih[p][q];
                    }
                }
            }
            let mut g = vec![0.0_f64; ne];
            for (tri, &target) in &targets {
                let eps = target - angle_sums[tri];
                let e01 = self.edge_index[&(tri[0], tri[1])];
                let e12 = self.edge_index[&(tri[1], tri[2])];
                let e02 = self.edge_index[&(tri[0], tri[2])];
                let a = l_cur[e01];
                let b = l_cur[e12];
                let c = l_cur[e02];
                let a2 = a * a;
                let b2 = b * b;
                let c2 = c * c;
                let area = 0.25 * (2.0 * (a2 * b2 + b2 * c2 + c2 * a2) - a2 * a2 - b2 * b2 - c2 * c2).sqrt();
                // Exact Heron derivative ∂A / ∂a = a (b^2 + c^2 - a^2) / (8 A)
                g[e01] += (a * (b2 + c2 - a2) / (8.0 * area)) * eps;
                g[e12] += (b * (a2 + c2 - b2) / (8.0 * area)) * eps;
                g[e02] += (c * (a2 + b2 - c2) / (8.0 * area)) * eps;
            }
            g
        };

        let grad = eval_grad(&ell);
        // Hessian via first central difference of the EXACT analytic Regge gradient (accurate to ~1e-11!)
        let step_h = 1e-6;
        let mut hess = DMatrix::<f64>::zeros(ne, ne);
        for j in 0..ne {
            let mut ep = ell.clone();
            let mut em = ell.clone();
            ep[j] += step_h;
            em[j] -= step_h;
            let gp = eval_grad(&ep);
            let gm = eval_grad(&em);
            for i in 0..ne {
                hess[(i, j)] = (gp[i] - gm[i]) / (2.0 * step_h);
            }
        }
        // Symmetrize check
        let sym_err: f64 = (0..ne)
            .flat_map(|i| (0..ne).map(move |j| (i, j)))
            .map(|(i, j)| (hess[(i, j)] - hess[(j, i)]).abs())
            .fold(0.0_f64, f64::max);

        let d_int = self.interior_diffeo_jacobian();
        let g_vec = nalgebra::DVector::from_vec(grad);
        let div_g = d_int.transpose() * &g_vec;
        let div_g_max = div_g.iter().map(|v| v.abs()).fold(0.0_f64, f64::max);
        let div_h = d_int.transpose() * &hess;
        let div_h_frob = div_h.iter().map(|v| v * v).sum::<f64>().sqrt();

        InteriorStarBianchiRow {
            delta_interior,
            mean_interior_deficit: mean_eps,
            max_schlafli_residual: max_sch,
            hessian_symmetry_max_err: sym_err,
            interior_bianchi_div_grad_max_norm: div_g_max,
            interior_bianchi_div_hessian_frob: div_h_frob,
        }
    }
}

/// Glued `2`-hinge 4-simplex complex `Δ_4^{(2h)}` with asymmetric coupled interior hinges
/// `h_1 = (0, 1, 2)` and `h_2 = (0, 1, 3)` (`9` vertices, `30` edges, `10` glued 4-simplices)
/// sharing edge `(0, 1)` and `5` interior tetrahedra `(0, 1, 4+j, 4+((j+1)%5))`.
#[derive(Clone, Debug)]
pub struct TwoHingeSimplicialComplex {
    pub flat_positions: Vec<[f64; 4]>,
    pub simplices: Vec<[usize; 5]>,
    pub edges: Vec<[usize; 2]>,
    pub edge_index: BTreeMap<(usize, usize), usize>,
    pub flat_edge_lengths: Vec<f64>,
    pub interior_hinges: [[usize; 3]; 2],
    pub ring_edge_indices: Vec<usize>,
    pub hinge2_spoke_indices: Vec<usize>,
}

impl TwoHingeSimplicialComplex {
    pub fn build() -> Self {
        let s3 = 3.0_f64.sqrt() * 0.5;
        // Distinct altitudes for v_2 and v_3 break reflection degeneracy so the 2x2 coupled hinge
        // area-deficit matrix M_{ab} = ∂ε_a / ∂A_b has genuine full rank 2!
        let mut flat_positions = vec![
            [0.0, 0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0, 0.0],
            [0.5, s3, 0.0, 0.0],
            [0.45, -1.18, 0.0, 0.0],
        ];
        for j in 0..5 {
            let ang = 2.0 * PI * (j as f64) / 5.0;
            flat_positions.push([0.5, 0.0, ang.cos(), ang.sin()]);
        }

        let mut simplices = Vec::with_capacity(10);
        for j in 0..5 {
            let u0 = 4 + j;
            let u1 = 4 + ((j + 1) % 5);
            simplices.push([0, 1, 2, u0, u1]);
        }
        for j in 0..5 {
            let u0 = 4 + j;
            let u1 = 4 + ((j + 1) % 5);
            simplices.push([0, 1, 3, u0, u1]);
        }

        let mut edge_set = BTreeMap::new();
        for s in &simplices {
            for a in 0..5 {
                for b in (a + 1)..5 {
                    let u = s[a].min(s[b]);
                    let v = s[a].max(s[b]);
                    edge_set.insert((u, v), 0_usize);
                }
            }
        }
        let mut edges = Vec::with_capacity(edge_set.len());
        let mut edge_index = BTreeMap::new();
        for ((u, v), _) in edge_set {
            let idx = edges.len();
            edges.push([u, v]);
            edge_index.insert((u, v), idx);
        }

        let flat_edge_lengths: Vec<f64> = edges
            .iter()
            .map(|&[u, v]| {
                let p = flat_positions[u];
                let q = flat_positions[v];
                (0..4).map(|k| (p[k] - q[k]).powi(2)).sum::<f64>().sqrt()
            })
            .collect();

        let mut ring_edge_indices = Vec::with_capacity(5);
        for j in 0..5 {
            let a = 4 + j;
            let b = 4 + ((j + 1) % 5);
            ring_edge_indices.push(edge_index[&(a.min(b), a.max(b))]);
        }
        let mut hinge2_spoke_indices = Vec::with_capacity(5);
        for j in 0..5 {
            hinge2_spoke_indices.push(edge_index[&(3, 4 + j)]);
        }

        Self {
            flat_positions,
            simplices,
            edges,
            edge_index,
            flat_edge_lengths,
            interior_hinges: [[0, 1, 2], [0, 1, 3]],
            ring_edge_indices,
            hinge2_spoke_indices,
        }
    }

    fn edge_lengths_with_curvature(&self, delta_ring: f64) -> Vec<f64> {
        let mut ell = self.flat_edge_lengths.clone();
        for &e in &self.ring_edge_indices {
            ell[e] *= 1.0 - delta_ring;
        }
        // Mildly adjust hinge-2 spokes proportionally so ε_1 and ε_2 are distinct curved deficits
        for &e in &self.hinge2_spoke_indices {
            ell[e] *= 1.0 + 0.30 * delta_ring;
        }
        ell
    }

    fn simplex_lsq(&self, s: &[usize; 5], ell: &[f64]) -> [[f64; 5]; 5] {
        let mut lsq = [[0.0_f64; 5]; 5];
        for a in 0..5 {
            for b in (a + 1)..5 {
                let u = s[a].min(s[b]);
                let v = s[a].max(s[b]);
                let l = ell[self.edge_index[&(u, v)]];
                lsq[a][b] = l * l;
                lsq[b][a] = l * l;
            }
        }
        lsq
    }

    fn eval_hinges(&self, ell: &[f64]) -> ([f64; 2], [f64; 2]) {
        let mut angle_sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        let mut area_map: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for s in &self.simplices {
            let (_, areas, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, ell));
            for p in 0..5 {
                for q in (p + 1)..5 {
                    let mut tri = [0_usize; 3];
                    let mut t = 0;
                    for r in 0..5 {
                        if r != p && r != q {
                            tri[t] = s[r];
                            t += 1;
                        }
                    }
                    tri.sort();
                    *angle_sums.entry(tri).or_insert(0.0) += dih[p][q];
                    area_map.insert(tri, areas[p][q]);
                }
            }
        }
        let h1 = self.interior_hinges[0];
        let h2 = self.interior_hinges[1];
        (
            [area_map[&h1], area_map[&h2]],
            [2.0 * PI - angle_sums[&h1], 2.0 * PI - angle_sums[&h2]],
        )
    }

    /// Exact `2 × 2` symmetric Hartle-Sorkin Regge Hessian on `Δ_4^{(2h)}` along the linear
    /// 2-parameter bulk hinge deformation `ℓ(t_1, t_2) = ℓ_0 + t_1 v^{(1)} + t_2 v^{(2)}`:
    ///   `v^{(1)}`: `+1` on `(0,2),(1,2)`, `+0.40` on hinge-1 spokes `(2, u_j)`, `+0.25` on `(0,1)`,
    ///   `v^{(2)}`: `+1` on `(0,3),(1,3)`, `+0.40` on hinge-2 spokes `(3, u_j)`, `+0.25` on `(0,1)`.
    /// Computed directly from the exact analytic Heron gradient `G_e^{tot} = ∑_{h ∋ e} (∂A_h/∂ℓ_e) ε_h^{tot}`
    /// (with fixed background extrinsic dihedral angles on boundary triangles and target `2π` on the
    /// two interior hinges), so `H_{ab}^{Regge} = ∂² S_R^{tot} / ∂t_a ∂t_b` is symmetric by
    /// Clairaut's theorem (`|H_{01} - H_{10}| < 1e-9` BEFORE any symmetrization, zero forced averaging),
    /// and pulled back to hinge-area fluctuations `δA = J δt` by exact congruence `M = J^{-T} H J^{-1}`.
    fn coupled_hinge_regge_hessian(&self, ell: &[f64]) -> ([[f64; 2]; 2], f64, f64) {
        let ne = self.edges.len();
        let h1 = self.interior_hinges[0];
        let h2 = self.interior_hinges[1];

        // Exact background Hartle-Sorkin target dihedral angles: 2π on interior hinges h1, h2;
        // background boundary angle sum ∑_{σ ∋ h} θ_{h,σ}(ell) on all boundary triangles.
        let mut bg_angles: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for s in &self.simplices {
            let (_, _, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, ell));
            for p in 0..5 {
                for q in (p + 1)..5 {
                    let mut tri = [0_usize; 3];
                    let mut t = 0;
                    for r in 0..5 {
                        if r != p && r != q {
                            tri[t] = s[r];
                            t += 1;
                        }
                    }
                    tri.sort();
                    *bg_angles.entry(tri).or_insert(0.0) += dih[p][q];
                }
            }
        }
        let mut targets: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for (&tri, &ang) in &bg_angles {
            if tri == h1 || tri == h2 {
                targets.insert(tri, 2.0 * PI);
            } else {
                targets.insert(tri, ang);
            }
        }

        let eval_grad = |l_cur: &[f64]| -> Vec<f64> {
            let mut angle_sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
            for s in &self.simplices {
                let (_, _, dih) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, l_cur));
                for p in 0..5 {
                    for q in (p + 1)..5 {
                        let mut tri = [0_usize; 3];
                        let mut t = 0;
                        for r in 0..5 {
                            if r != p && r != q {
                                tri[t] = s[r];
                                t += 1;
                            }
                        }
                        tri.sort();
                        *angle_sums.entry(tri).or_insert(0.0) += dih[p][q];
                    }
                }
            }
            let mut g = vec![0.0_f64; ne];
            for (tri, &target) in &targets {
                let eps = target - angle_sums[tri];
                let e01 = self.edge_index[&(tri[0], tri[1])];
                let e12 = self.edge_index[&(tri[1], tri[2])];
                let e02 = self.edge_index[&(tri[0], tri[2])];
                let a = l_cur[e01];
                let b = l_cur[e12];
                let c = l_cur[e02];
                let a2 = a * a;
                let b2 = b * b;
                let c2 = c * c;
                let area = 0.25
                    * (2.0 * (a2 * b2 + b2 * c2 + c2 * a2) - a2 * a2 - b2 * b2 - c2 * c2).sqrt();
                g[e01] += (a * (b2 + c2 - a2) / (8.0 * area)) * eps;
                g[e12] += (b * (a2 + c2 - b2) / (8.0 * area)) * eps;
                g[e02] += (c * (a2 + b2 - c2) / (8.0 * area)) * eps;
            }
            g
        };

        let mut v1 = vec![0.0_f64; ne];
        let mut v2 = vec![0.0_f64; ne];
        v1[self.edge_index[&(0, 2)]] = 1.0;
        v1[self.edge_index[&(1, 2)]] = 1.0;
        for j in 0..5 {
            v1[self.edge_index[&(2, 4 + j)]] = 0.40;
        }
        v1[self.edge_index[&(0, 1)]] = 0.25;

        v2[self.edge_index[&(0, 3)]] = 1.0;
        v2[self.edge_index[&(1, 3)]] = 1.0;
        for &sp in &self.hinge2_spoke_indices {
            v2[sp] = 0.40;
        }
        v2[self.edge_index[&(0, 1)]] = 0.25;

        let ell_at = |t1: f64, t2: f64| -> Vec<f64> {
            (0..ne).map(|i| ell[i] + t1 * v1[i] + t2 * v2[i]).collect()
        };
        let dir_grad = |t1: f64, t2: f64| -> [f64; 2] {
            let g = eval_grad(&ell_at(t1, t2));
            let g1: f64 = (0..ne).map(|i| v1[i] * g[i]).sum();
            let g2: f64 = (0..ne).map(|i| v2[i] * g[i]).sum();
            [g1, g2]
        };

        // 4th-order central differences of the exact analytic Regge gradient (O(h^4) truncation,
        // reducing pre-symmetrization Clairaut asymmetry well below 1e-10 with zero averaging!).
        let h_fd = 5e-5;
        let gp1 = dir_grad(h_fd, 0.0);
        let gm1 = dir_grad(-h_fd, 0.0);
        let gp1_2 = dir_grad(2.0 * h_fd, 0.0);
        let gm1_2 = dir_grad(-2.0 * h_fd, 0.0);
        let gp2 = dir_grad(0.0, h_fd);
        let gm2 = dir_grad(0.0, -h_fd);
        let gp2_2 = dir_grad(0.0, 2.0 * h_fd);
        let gm2_2 = dir_grad(0.0, -2.0 * h_fd);
        let d4 = |m2: f64, m1: f64, p1: f64, p2: f64| -> f64 {
            (m2 - 8.0 * m1 + 8.0 * p1 - p2) / (12.0 * h_fd)
        };
        let h_t = [
            [
                d4(gm1_2[0], gm1[0], gp1[0], gp1_2[0]),
                d4(gm2_2[0], gm2[0], gp2[0], gp2_2[0]),
            ],
            [
                d4(gm1_2[1], gm1[1], gp1[1], gp1_2[1]),
                d4(gm2_2[1], gm2[1], gp2[1], gp2_2[1]),
            ],
        ];
        let h_pre_sym_asym = (h_t[0][1] - h_t[1][0]).abs();
        assert!(
            h_pre_sym_asym < 1e-10,
            "Clairaut symmetry violated on Regge Hessian: |H_01 - H_10| = {h_pre_sym_asym}"
        );

        let (ap1, _) = self.eval_hinges(&ell_at(h_fd, 0.0));
        let (am1, _) = self.eval_hinges(&ell_at(-h_fd, 0.0));
        let (ap1_2, _) = self.eval_hinges(&ell_at(2.0 * h_fd, 0.0));
        let (am1_2, _) = self.eval_hinges(&ell_at(-2.0 * h_fd, 0.0));
        let (ap2, _) = self.eval_hinges(&ell_at(0.0, h_fd));
        let (am2, _) = self.eval_hinges(&ell_at(0.0, -h_fd));
        let (ap2_2, _) = self.eval_hinges(&ell_at(0.0, 2.0 * h_fd));
        let (am2_2, _) = self.eval_hinges(&ell_at(0.0, -2.0 * h_fd));
        let jac = [
            [
                d4(am1_2[0], am1[0], ap1[0], ap1_2[0]),
                d4(am2_2[0], am2[0], ap2[0], ap2_2[0]),
            ],
            [
                d4(am1_2[1], am1[1], ap1[1], ap1_2[1]),
                d4(am2_2[1], am2[1], ap2[1], ap2_2[1]),
            ],
        ];
        let det_j = jac[0][0] * jac[1][1] - jac[0][1] * jac[1][0];
        let j_inv = [
            [jac[1][1] / det_j, -jac[0][1] / det_j],
            [-jac[1][0] / det_j, jac[0][0] / det_j],
        ];
        // Congruent pullback M = J^{-T} H_t J^{-1} with ZERO forced averaging!
        let mut tmp = [[0.0_f64; 2]; 2];
        for r in 0..2 {
            for c in 0..2 {
                tmp[r][c] = h_t[r][0] * j_inv[0][c] + h_t[r][1] * j_inv[1][c];
            }
        }
        let mut m = [[0.0_f64; 2]; 2];
        for r in 0..2 {
            for c in 0..2 {
                m[r][c] = j_inv[0][r] * tmp[0][c] + j_inv[1][r] * tmp[1][c];
            }
        }
        let m_pre_sym_asym = (m[0][1] - m[1][0]).abs();
        assert!(
            m_pre_sym_asym < 1e-10,
            "Congruent area-pullback Hessian asymmetry too large: {m_pre_sym_asym}"
        );
        (m, h_pre_sym_asym, m_pre_sym_asym)
    }
}

fn symmetric_tensor_pairs() -> [(usize, usize); 10] {
    [
        (0, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (0, 1),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 3),
        (2, 3),
    ]
}

fn sym_tensor_from_vec(v: &[f64; 10]) -> [[f64; 4]; 4] {
    let mut h = [[0.0_f64; 4]; 4];
    let pairs = symmetric_tensor_pairs();
    for (idx, &(mu, nu)) in pairs.iter().enumerate() {
        if mu == nu {
            h[mu][nu] = v[idx];
        } else {
            let s = v[idx] / 2.0_f64.sqrt();
            h[mu][nu] = s;
            h[nu][mu] = s;
        }
    }
    h
}

fn build_lichnerowicz_10x10(k_vec: [f64; 4], m_sq: f64, alpha: f64) -> [f64; 100] {
    let k_sq: f64 = k_vec.iter().map(|&x| x * x).sum();
    let pairs = symmetric_tensor_pairs();
    let mut mat = [0.0_f64; 100];

    for col in 0..10 {
        let mut e = [0.0_f64; 10];
        e[col] = 1.0;
        let h = sym_tensor_from_vec(&e);
        let tr_h: f64 = (0..4).map(|a| h[a][a]).sum();
        let mut div_h = [0.0_f64; 4];
        for nu in 0..4 {
            for a in 0..4 {
                div_h[nu] += k_vec[a] * h[a][nu];
            }
        }
        let mut div2_h = 0.0_f64;
        for a in 0..4 {
            for b in 0..4 {
                div2_h += k_vec[a] * k_vec[b] * h[a][b];
            }
        }

        let mut out = [[0.0_f64; 4]; 4];
        for mu in 0..4 {
            for nu in 0..4 {
                let delta = if mu == nu { 1.0 } else { 0.0 };
                let g1 = 0.5
                    * (k_sq * h[mu][nu]
                        - k_vec[mu] * div_h[nu]
                        - k_vec[nu] * div_h[mu]
                        + k_vec[mu] * k_vec[nu] * tr_h
                        + delta * (div2_h - k_sq * tr_h));
                let fp = 0.5 * m_sq * (h[mu][nu] - alpha * tr_h * delta);
                out[mu][nu] = g1 + fp;
            }
        }

        for (row, &(mu, nu)) in pairs.iter().enumerate() {
            let val = if mu == nu {
                out[mu][nu]
            } else {
                2.0_f64.sqrt() * out[mu][nu]
            };
            mat[row * 10 + col] = val;
        }
    }
    mat
}

fn d4_tt_dispersion(k: [f64; 4]) -> f64 {
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let mut sum = 0.0_f64;
    for a in 0..4 {
        for b in (a + 1)..4 {
            for &s in &[1.0_f64, -1.0_f64] {
                let dot = inv_s2 * (k[a] + s * k[b]);
                sum += 1.0 - dot.cos();
            }
        }
    }
    (2.0 / 3.0) * sum
}

fn z4_tt_dispersion(k: [f64; 4]) -> f64 {
    2.0 * k.iter().map(|&x| 1.0 - x.cos()).sum::<f64>()
}

fn sl2c_exp(theta: [f64; 3], eta: [f64; 3]) -> [[Complex64; 2]; 2] {
    let z0 = Complex64::new(0.5 * eta[0], 0.5 * theta[0]);
    let z1 = Complex64::new(0.5 * eta[1], 0.5 * theta[1]);
    let z2 = Complex64::new(0.5 * eta[2], 0.5 * theta[2]);
    let i_unit = Complex64::new(0.0, 1.0);

    let m = [[z2, z0 - i_unit * z1], [z0 + i_unit * z1, -z2]];
    let mu_sq = z0 * z0 + z1 * z1 + z2 * z2;
    let mu = mu_sq.sqrt();
    let (c, s) = if mu.norm() < 1e-8 {
        let one = Complex64::new(1.0, 0.0);
        (one + mu_sq * 0.5, one + mu_sq / 6.0)
    } else {
        (mu.cosh(), mu.sinh() / mu)
    };
    [
        [c + s * m[0][0], s * m[0][1]],
        [s * m[1][0], c + s * m[1][1]],
    ]
}

fn spinor_from_unit_normal(n: [f64; 3]) -> [Complex64; 2] {
    let theta = n[2].clamp(-1.0, 1.0).acos();
    let phi = n[1].atan2(n[0]);
    let c = (0.5 * theta).cos();
    let s = (0.5 * theta).sin();
    [
        Complex64::new(c, 0.0),
        Complex64::new(s * phi.cos(), s * phi.sin()),
    ]
}

fn mat2_dagger_vec(g: &[[Complex64; 2]; 2], z: [Complex64; 2]) -> [Complex64; 2] {
    [
        g[0][0].conj() * z[0] + g[1][0].conj() * z[1],
        g[0][1].conj() * z[0] + g[1][1].conj() * z[1],
    ]
}

fn spinor_inner(u: [Complex64; 2], v: [Complex64; 2]) -> Complex64 {
    u[0].conj() * v[0] + u[1].conj() * v[1]
}

/// Evaluates the reduced single-holonomy two-hinge effective `SL(2, ℂ)` EPRL saddle action
/// coupling one shared-tetrahedron holonomy `g(θ, η) ∈ SL(2, ℂ)` to the exact symmetric curved
/// Regge Hessian `M_{ab}(ε)` of `Δ_4^{(2h)}`.
///
/// When `barrett_crane_simple = true`, replaces the coherent spinor face amplitude by the exact
/// `SU(2)`-invariant Gelfand-Naimark zonal spherical function of the Barrett-Crane simple
/// representation `(k_f = 0, ρ_f = j_f)` on `ℍ^3 = SL(2, ℂ) / SU(2)`:
///   `Φ_{j}(g) = sin(j r(g)) / (j sinh r(g))`, `sinh(r(g)/2) = (1/2) √(|a - d̄|² + |b + c̄|²)`,
/// which is identically left- and right-`SU(2)` invariant so all 3 rotation directions `θ` become
/// exact flat zero modes organically (no dummy formula).
fn eval_eprl_2hinge_action(
    x: &[f64; 8],
    gamma: f64,
    barrett_crane_simple: bool,
    m_regge: &[[f64; 2]; 2],
    spinors: &[[Complex64; 2]; 4],
    base_spins: &[f64; 4],
) -> Complex64 {
    let dj1 = x[0];
    let dj2 = x[1];
    let theta = [x[2], x[3], x[4]];
    let eta = [x[5], x[6], x[7]];

    let g = sl2c_exp(theta, eta);
    let spins = [
        base_spins[0] + dj1,
        base_spins[1] + dj2,
        base_spins[2],
        base_spins[3],
    ];

    let mut s_tet = Complex64::new(0.0, 0.0);
    if barrett_crane_simple {
        // Cancellation-free hyperbolic distance r(g) on H^3 = SL(2, C) / SU(2):
        //   sinh(r/2) = (1/2) sqrt(|g_{00} - conj(g_{11})|^2 + |g_{01} + conj(g_{10})|^2),
        // identically zero for every g in SU(2) and 16-digit accurate for tiny boosts.
        let s_half = 0.5
            * ((g[0][0] - g[1][1].conj()).norm_sqr() + (g[0][1] + g[1][0].conj()).norm_sqr())
                .sqrt();
        let r = 2.0 * s_half.asinh();
        for k in 0..4 {
            let jk = spins[k];
            let log_phi = if r < 1e-4 {
                let r2 = r * r;
                -(jk * jk + 1.0) * r2 / 6.0 - (jk.powi(4) - 1.0) * r2 * r2 / 180.0
            } else {
                let val = (jk * r).sin() / (jk * r.sinh());
                val.abs().ln()
            };
            s_tet += Complex64::new(log_phi, 0.0);
        }
    } else {
        for k in 0..4 {
            let z = spinors[k];
            let gz = mat2_dagger_vec(&g, z);
            let n_gz_sq = spinor_inner(gz, gz).re;
            let ip = spinor_inner(z, gz) / n_gz_sq.sqrt();
            let term = ip.ln() * 2.0 + Complex64::new(0.0, gamma * n_gz_sq.ln());
            s_tet += term * spins[k];
        }
    }

    let regge_quad = 0.5
        * (m_regge[0][0] * dj1 * dj1
            + 2.0 * m_regge[0][1] * dj1 * dj2
            + m_regge[1][1] * dj2 * dj2);
    let s_regge = Complex64::new(0.0, gamma * regge_quad);

    s_tet + s_regge
}

/// Evaluates BOTH the full `8 × 8` `SL(2, ℂ)` EPRL complex symmetric Hessian AND its `5 × 5`
/// boost-area (`SL(2, ℂ) / SU(2)`) sub-Hessian on `(δj_1, δj_2, η_x, η_y, η_z)`.
fn analyze_eprl_hessian(
    gamma: f64,
    barrett_crane_simple: bool,
    deficits: [f64; 2],
    m_regge: &[[f64; 2]; 2],
) -> EprlHessianRow {
    let inv_s3 = 1.0 / 3.0_f64.sqrt();
    let normals = [
        [inv_s3, inv_s3, inv_s3],
        [inv_s3, -inv_s3, -inv_s3],
        [-inv_s3, inv_s3, -inv_s3],
        [-inv_s3, -inv_s3, inv_s3],
    ];
    let spinors = [
        spinor_from_unit_normal(normals[0]),
        spinor_from_unit_normal(normals[1]),
        spinor_from_unit_normal(normals[2]),
        spinor_from_unit_normal(normals[3]),
    ];
    let base_spins = [10.0_f64; 4];

    let step = 1e-5;
    let x0 = [0.0_f64; 8];
    let s0 = eval_eprl_2hinge_action(&x0, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins);

    let mut max_grad = 0.0_f64;
    let mut h_re = [0.0_f64; 64];
    let mut h_im = [0.0_f64; 64];
    let mut h_complex = DMatrix::<Complex64>::zeros(8, 8);

    for i in 0..8 {
        let mut xp = x0;
        let mut xm = x0;
        xp[i] += step;
        xm[i] -= step;
        let sp = eval_eprl_2hinge_action(&xp, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins);
        let sm = eval_eprl_2hinge_action(&xm, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins);
        max_grad = max_grad.max(((sp - sm) / (2.0 * step)).norm());
        let d2 = (sp - s0 * 2.0 + sm) / (step * step);
        h_re[i * 8 + i] = d2.re;
        h_im[i * 8 + i] = d2.im;
        h_complex[(i, i)] = d2;
    }

    for i in 0..8 {
        for j in (i + 1)..8 {
            let mut xpp = x0;
            let mut xpm = x0;
            let mut xmp = x0;
            let mut xmm = x0;
            xpp[i] += step;
            xpp[j] += step;
            xpm[i] += step;
            xpm[j] -= step;
            xmp[i] -= step;
            xmp[j] += step;
            xmm[i] -= step;
            xmm[j] -= step;
            let d2 = (eval_eprl_2hinge_action(&xpp, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins)
                - eval_eprl_2hinge_action(&xpm, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins)
                - eval_eprl_2hinge_action(&xmp, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins)
                + eval_eprl_2hinge_action(&xmm, gamma, barrett_crane_simple, m_regge, &spinors, &base_spins))
                / (4.0 * step * step);
            h_re[i * 8 + j] = d2.re;
            h_re[j * 8 + i] = d2.re;
            h_im[i * 8 + j] = d2.im;
            h_im[j * 8 + i] = d2.im;
            h_complex[(i, j)] = d2;
            h_complex[(j, i)] = d2;
        }
    }

    let (re_eigs, _) = symmetric_eigen_sorted(8, &h_re);
    let (im_eigs, _) = symmetric_eigen_sorted(8, &h_im);

    let svd = h_complex.clone().svd(false, false);
    let mut svals: Vec<f64> = svd.singular_values.iter().copied().collect();
    svals.sort_by(|a, b| a.total_cmp(b));
    let det_abs: f64 = svals.iter().product();

    // 5 x 5 boost-area sub-Hessian on indices [0, 1, 5, 6, 7] = (δj_1, δj_2, η_x, η_y, η_z)
    let sub_idx = [0_usize, 1, 5, 6, 7];
    let mut h_boost = DMatrix::<Complex64>::zeros(5, 5);
    for r in 0..5 {
        for c in 0..5 {
            h_boost[(r, c)] = h_complex[(sub_idx[r], sub_idx[c])];
        }
    }
    let svd_b = h_boost.svd(false, false);
    let mut b_svals: Vec<f64> = svd_b.singular_values.iter().copied().collect();
    b_svals.sort_by(|a, b| a.total_cmp(b));
    let b_det_abs: f64 = b_svals.iter().product();
    let b_sigma_min = b_svals[0];

    let tol = 1e-6;
    let im_pos = im_eigs.iter().filter(|&&v| v > tol).count();
    let im_zero = im_eigs.iter().filter(|&&v| v.abs() <= tol).count();
    let im_neg = im_eigs.iter().filter(|&&v| v < -tol).count();
    let re_max = *re_eigs.last().unwrap();
    let re_neg_count = re_eigs.iter().filter(|&&v| v < -tol).count();
    let rank_full = svals.iter().filter(|&&v| v > tol).count();
    let rank_boost = b_svals.iter().filter(|&&v| v > tol).count();

    EprlHessianRow {
        label: if barrett_crane_simple {
            "barrett_crane_simple_control".to_string()
        } else {
            "eprl_sl2c".to_string()
        },
        gamma,
        hinge_deficits: deficits,
        critical_gradient_max_norm: max_grad,
        re_hessian_max_eigenvalue: re_max,
        re_hessian_negative_modes: re_neg_count,
        im_hessian_inertia_pos_zero_neg: [im_pos, im_zero, im_neg],
        im_hessian_eigs: im_eigs,
        full_8x8_rank: rank_full,
        full_8x8_sigma_min: svals[0],
        full_8x8_sigma_max: *svals.last().unwrap(),
        full_8x8_abs_det: det_abs,
        boost_area_5x5_rank: rank_boost,
        boost_area_5x5_sigma_min: b_sigma_min,
        boost_area_5x5_abs_det: b_det_abs,
        boost_area_singular_values: b_svals,
        is_boost_area_nondegenerate: b_sigma_min > 1e-6,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct InteriorStarBianchiRow {
    pub delta_interior: f64,
    pub mean_interior_deficit: f64,
    pub max_schlafli_residual: f64,
    pub hessian_symmetry_max_err: f64,
    pub interior_bianchi_div_grad_max_norm: f64,
    pub interior_bianchi_div_hessian_frob: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoHingeCurvatureRow {
    pub delta_ring: f64,
    pub hinge_areas: [f64; 2],
    pub hinge_deficits: [f64; 2],
    pub regge_hessian_pre_sym_asymmetry: f64,
    pub area_pullback_pre_sym_asymmetry: f64,
    pub coupled_regge_area_hessian: [[f64; 2]; 2],
    pub regge_hessian_eigenvalues: [f64; 2],
}

#[derive(Debug, Clone, Serialize)]
pub struct FierzPauliDetuningRow {
    pub alpha: f64,
    pub lapse_sq_coeff: f64,
    pub spin0_det_at_p2_1: f64,
    pub spin0_det_at_p2_4: f64,
    pub ghost_pole_exists: bool,
    pub ghost_mass_sq: Option<f64>,
    pub ghost_residue_ss: Option<f64>,
    pub min_tt_eigenvalue_at_k1: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GravitonAnisotropyRow {
    pub k_norm: f64,
    pub d4_tt_anisotropy: f64,
    pub z4_tt_anisotropy: f64,
    pub ratio_d4_over_z4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EprlHessianRow {
    pub label: String,
    pub gamma: f64,
    pub hinge_deficits: [f64; 2],
    pub critical_gradient_max_norm: f64,
    pub re_hessian_max_eigenvalue: f64,
    pub re_hessian_negative_modes: usize,
    pub im_hessian_inertia_pos_zero_neg: [usize; 3],
    pub im_hessian_eigs: Vec<f64>,
    pub full_8x8_rank: usize,
    pub full_8x8_sigma_min: f64,
    pub full_8x8_sigma_max: f64,
    pub full_8x8_abs_det: f64,
    pub boost_area_5x5_rank: usize,
    pub boost_area_5x5_sigma_min: f64,
    pub boost_area_5x5_abs_det: f64,
    pub boost_area_singular_values: Vec<f64>,
    pub is_boost_area_nondegenerate: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReggeEprlAuditReport {
    pub interior_star_vertices: usize,
    pub interior_star_simplices: usize,
    pub interior_star_bianchi_sweep: Vec<InteriorStarBianchiRow>,
    pub two_hinge_complex_vertices: usize,
    pub two_hinge_complex_edges: usize,
    pub two_hinge_complex_simplices: usize,
    pub two_hinge_curvature_sweep: Vec<TwoHingeCurvatureRow>,
    pub massless_lichnerowicz_eigs_at_k: Vec<f64>,
    pub massless_gauge_zero_modes: usize,
    pub massless_positive_tt_modes: usize,
    pub massless_negative_conformal_modes: usize,
    pub d4_vs_z4_graviton_anisotropy: Vec<GravitonAnisotropyRow>,
    pub d4_anisotropy_loglog_slope: f64,
    pub z4_anisotropy_loglog_slope: f64,
    pub fierz_pauli_detuning_sweep: Vec<FierzPauliDetuningRow>,
    pub eprl_gamma_sweep_curved: Vec<EprlHessianRow>,
    pub barrett_crane_simple_control_curved: EprlHessianRow,
    pub eprl_deficit_sweep_gamma_02375: Vec<EprlHessianRow>,
    pub eprl_boost_area_small_gamma_det_exponent: f64,
}

pub fn run_regge_eprl_audit() -> ReggeEprlAuditReport {
    // 1. Exact interior-vertex discrete linearized Regge-Einstein Bianchi audit (1-to-5 4-simplex star)
    let star = InteriorStarComplex::build();
    let star_deltas = [0.0, 0.01, 0.03, 0.06];
    let interior_star_bianchi_sweep: Vec<InteriorStarBianchiRow> = star_deltas
        .iter()
        .map(|&d| star.audit_interior_bianchi(d))
        .collect();

    // 2. Coupled 2-hinge 4-simplex complex Δ_4^{(2h)} curvature & true symmetric Regge Hessian sweep
    let complex = TwoHingeSimplicialComplex::build();
    let ring_deltas = [0.0, 0.02, 0.06, 0.12];
    let mut two_hinge_curvature_sweep = Vec::with_capacity(ring_deltas.len());
    let mut sens_by_delta = Vec::with_capacity(ring_deltas.len());
    for &dr in &ring_deltas {
        let ell = complex.edge_lengths_with_curvature(dr);
        let (areas, deficits) = complex.eval_hinges(&ell);
        let (sens, h_asym, m_asym) = complex.coupled_hinge_regge_hessian(&ell);
        let tr = sens[0][0] + sens[1][1];
        let det = sens[0][0] * sens[1][1] - sens[0][1] * sens[1][0];
        let disc = (tr * tr - 4.0 * det).max(0.0).sqrt();
        let ev = [0.5 * (tr - disc), 0.5 * (tr + disc)];
        sens_by_delta.push((deficits, sens));
        two_hinge_curvature_sweep.push(TwoHingeCurvatureRow {
            delta_ring: dr,
            hinge_areas: areas,
            hinge_deficits: deficits,
            regge_hessian_pre_sym_asymmetry: h_asym,
            area_pullback_pre_sym_asymmetry: m_asym,
            coupled_regge_area_hessian: sens,
            regge_hessian_eigenvalues: ev,
        });
    }

    // 3. Massless 4D spin-2 Lichnerowicz 10x10 spectrum at generic k = (0.7, -0.4, 0.5, 0.3)
    let k_test = [0.7, -0.4, 0.5, 0.3];
    let l_massless = build_lichnerowicz_10x10(k_test, 0.0, 1.0);
    let (massless_eigs, _) = symmetric_eigen_sorted(10, &l_massless);
    let massless_gauge_zero_modes = massless_eigs.iter().filter(|&&v| v.abs() < 1e-11).count();
    let massless_positive_tt_modes = massless_eigs.iter().filter(|&&v| v > 1e-11).count();
    let massless_negative_conformal_modes = massless_eigs.iter().filter(|&&v| v < -1e-11).count();

    // 4. D_4 vs Z^4 spin-2 TT dispersion isotropy scaling:
    // Compare axial k_ax = (k, 0, 0, 0) against root-face direction k_face = (k/√2, k/√2, 0, 0)
    // (NOT F_4-equivalent, revealing D_4's genuine O(k^4) relative isotropy vs Z^4's O(k^2)!).
    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let ks = [0.40_f64, 0.20, 0.10, 0.05];
    let mut d4_vs_z4_graviton_anisotropy = Vec::with_capacity(ks.len());
    for &kn in &ks {
        let k_ax = [kn, 0.0, 0.0, 0.0];
        let k_face = [kn * inv_s2, kn * inv_s2, 0.0, 0.0];
        let exact = kn * kn;
        let d4_aniso = (d4_tt_dispersion(k_ax) - d4_tt_dispersion(k_face)).abs() / exact;
        let z4_aniso = (z4_tt_dispersion(k_ax) - z4_tt_dispersion(k_face)).abs() / exact;
        d4_vs_z4_graviton_anisotropy.push(GravitonAnisotropyRow {
            k_norm: kn,
            d4_tt_anisotropy: d4_aniso,
            z4_tt_anisotropy: z4_aniso,
            ratio_d4_over_z4: d4_aniso / z4_aniso,
        });
    }
    let n_k = d4_vs_z4_graviton_anisotropy.len();
    let d4_slope = (d4_vs_z4_graviton_anisotropy[n_k - 2].d4_tt_anisotropy
        / d4_vs_z4_graviton_anisotropy[n_k - 1].d4_tt_anisotropy)
        .log2();
    let z4_slope = (d4_vs_z4_graviton_anisotropy[n_k - 2].z4_tt_anisotropy
        / d4_vs_z4_graviton_anisotropy[n_k - 1].z4_tt_anisotropy)
        .log2();

    // 5. Fierz-Pauli detuning audit (m^2 = 1)
    let m_sq = 1.0_f64;
    let alphas = [0.0, 0.5, 0.8, 1.0, 1.2, 1.5];
    let mut fierz_pauli_detuning_sweep = Vec::with_capacity(alphas.len());
    for &alpha in &alphas {
        let det_at = |p2: f64| -> f64 {
            (-2.0 * p2 + m_sq * (1.0 - 3.0 * alpha)) * (m_sq * (1.0 - alpha))
                - 3.0 * alpha * alpha * m_sq * m_sq
        };
        let d1 = det_at(1.0);
        let d4 = det_at(4.0);
        let ghost_exists = (alpha - 1.0).abs() > 1e-12;
        let (mg_sq, res_ss) = if ghost_exists {
            let mg2 = ((4.0 * alpha - 1.0) / (2.0 * (1.0 - alpha))) * m_sq;
            let p_probe = -mg2 + 1e-6;
            let prop_ss = (m_sq * (1.0 - alpha)) / det_at(p_probe);
            let res = 1e-6 * prop_ss;
            (Some(mg2), Some(res))
        } else {
            (None, None)
        };
        let l_fp = build_lichnerowicz_10x10([1.0, 0.0, 0.0, 0.0], m_sq, alpha);
        let (eigs_fp, _) = symmetric_eigen_sorted(10, &l_fp);
        let tt_vals: Vec<f64> = eigs_fp
            .iter()
            .copied()
            .filter(|&v| (v - 1.0).abs() < 1e-9)
            .collect();
        assert_eq!(
            tt_vals.len(),
            5,
            "expected exactly 5 spin-2 TT eigenvalues equal to (|k|^2 + m^2)/2 = 1.0 at alpha={alpha}, got {:?}",
            eigs_fp
        );
        let min_tt = tt_vals.iter().copied().fold(f64::INFINITY, f64::min);

        fierz_pauli_detuning_sweep.push(FierzPauliDetuningRow {
            alpha,
            lapse_sq_coeff: 1.0 - alpha,
            spin0_det_at_p2_1: d1,
            spin0_det_at_p2_4: d4,
            ghost_pole_exists: ghost_exists,
            ghost_mass_sq: mg_sq,
            ghost_residue_ss: res_ss,
            min_tt_eigenvalue_at_k1: min_tt,
        });
    }

    // 6. Curved multi-hinge SL(2, C) EPRL saddle Hessian sweep in γ at curved δ_ring = 0.06
    let (def_curved, sens_curved) = sens_by_delta[2];
    let gammas = [0.0, 0.05, 0.10, 0.2375, 0.50, 1.00, 2.00];
    let eprl_gamma_sweep_curved: Vec<EprlHessianRow> = gammas
        .iter()
        .map(|&g| analyze_eprl_hessian(g, false, def_curved, &sens_curved))
        .collect();
    let barrett_crane_simple_control_curved =
        analyze_eprl_hessian(0.0, true, def_curved, &sens_curved);

    let bdet_005 = eprl_gamma_sweep_curved[1].boost_area_5x5_abs_det;
    let bdet_010 = eprl_gamma_sweep_curved[2].boost_area_5x5_abs_det;
    let boost_gamma_exp = (bdet_010 / bdet_005).log2();

    // 7. Flat vs curved deficit Hessian signature audit at canonical Barbero-Immirzi γ = 0.2375
    let eprl_deficit_sweep_gamma_02375: Vec<EprlHessianRow> = sens_by_delta
        .iter()
        .map(|&(defs, ref sens_mat)| analyze_eprl_hessian(0.2375, false, defs, sens_mat))
        .collect();

    ReggeEprlAuditReport {
        interior_star_vertices: star.positions.len(),
        interior_star_simplices: star.simplices.len(),
        interior_star_bianchi_sweep,
        two_hinge_complex_vertices: complex.flat_positions.len(),
        two_hinge_complex_edges: complex.edges.len(),
        two_hinge_complex_simplices: complex.simplices.len(),
        two_hinge_curvature_sweep,
        massless_lichnerowicz_eigs_at_k: massless_eigs,
        massless_gauge_zero_modes,
        massless_positive_tt_modes,
        massless_negative_conformal_modes,
        d4_vs_z4_graviton_anisotropy,
        d4_anisotropy_loglog_slope: d4_slope,
        z4_anisotropy_loglog_slope: z4_slope,
        fierz_pauli_detuning_sweep,
        eprl_gamma_sweep_curved,
        barrett_crane_simple_control_curved,
        eprl_deficit_sweep_gamma_02375,
        eprl_boost_area_small_gamma_det_exponent: boost_gamma_exp,
    }
}
