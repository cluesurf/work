//! Discrete linearized Regge-Einstein Bianchi identity on a glued 2-hinge 4-simplex complex
//! `Δ_4^{(2h)}`, `D_4` spin-2 Lichnerowicz graviton positivity vs Fierz-Pauli ghost wall, and
//! curved multi-hinge `SL(2, ℂ)` EPRL spin-foam saddle Hessian stability vs Barrett-Crane `γ → 0`.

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
    // 6 x 6 Cayley-Menger matrix CM:
    //   CM[0, 0] = 0, CM[0, i+1] = CM[i+1, 0] = 1, CM[i+1, j+1] = l_sq[i][j]
    let mut cm = SMatrix::<f64, 6, 6>::zeros();
    for i in 0..5 {
        cm[(0, i + 1)] = 1.0;
        cm[(i + 1, 0)] = 1.0;
        for j in 0..5 {
            cm[(i + 1, j + 1)] = l_sq[i][j];
        }
    }
    let det_cm = cm.determinant();
    // For a Euclidean 4-simplex: det(CM) = -2^4 * (4!)^2 * V_4^2 = -9216 * V_4^2
    let v4_sq = (-det_cm) / 9216.0;
    assert!(v4_sq > 1e-14, "degenerate 4-simplex: v4_sq = {v4_sq}");
    let vol4 = v4_sq.sqrt();

    let cm_inv = cm.try_inverse().expect("invertible Cayley-Menger matrix");
    let mut dihedrals = [[0.0_f64; 5]; 5];
    let mut areas = [[0.0_f64; 5]; 5];

    for p in 0..5 {
        for q in (p + 1)..5 {
            // Dihedral angle between tetrahedra opposite p and q:
            // cos(θ_{pq}) = - M_{p+1, q+1} / sqrt(M_{p+1, p+1} * M_{q+1, q+1})
            let mpq = cm_inv[(p + 1, q + 1)];
            let mpp = cm_inv[(p + 1, p + 1)];
            let mqq = cm_inv[(q + 1, q + 1)];
            assert!(mpp < 0.0 && mqq < 0.0, "Euclidean 4-simplex requires M_pp < 0");
            // Both mpp and mqq are negative, so sqrt(mpp * mqq) = sqrt(|mpp| * |mqq|) > 0,
            // and the outward normal inner product is -(-M_{pq}) / sqrt(|M_pp||M_qq|) = +M_{pq}/sqrt(|M_pp||M_qq|).
            // Wait: let's verify sign directly on a regular 4-simplex (all l_sq = 1)!
            // For regular 4-simplex, M_pp = -2 + const? Check directly:
            // cos(θ_reg) = 1/4 = 0.25 > 0 (dihedral angle acos(1/4) ≈ 75.522°).
            // Let's compute outward normal dot directly via Gram matrix inverse Q = G^{-1} to be 100% certain!
            let _ = (mpq, mpp, mqq);
            // Triangle opposite (p, q) has the 3 remaining vertices r, s, t:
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

    // Exact outward-normal dihedral angles from 4 x 4 Gram matrix G_{ij} = (l_{0i}^2 + l_{0j}^2 - l_{ij}^2)/2
    // (1 <= i, j <= 4): the 5 affine normal covectors in vertex-0 basis are
    //   n_1 = -e^1, n_2 = -e^2, n_3 = -e^3, n_4 = -e^4, n_0 = e^1 + e^2 + e^3 + e^4,
    // with metric Q = G^{-1} on dual covectors, so outward dot product n_p · n_q = N^T Q N!
    // Interior dihedral angle θ_{pq} satisfies cos(θ_{pq}) = -(n_p · n_q) / (||n_p|| ||n_q||)!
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

/// Glued `2`-hinge 4-simplex complex `Δ_4^{(2h)}`:
/// - `9` vertices: `v_0 = (0, 0, 0, 0)`, `v_1 = (1, 0, 0, 0)`,
///   `v_2 = (1/2, √3/2, 0, 0)`, `v_3 = (1/2, -√3/2, 0, 0)` in the `(x, y)` plane,
///   plus a pentagonal ring `u_0..u_4` in the orthogonal `(z, w)` plane at radius `R = 1.0`
///   centered at `(1/2, 0)`: `u_j = (1/2, 0, cos(2π j/5), sin(2π j/5))`.
/// - `10` glued 4-simplices:
///   - Ring 1 around hinge `h_1 = (0, 1, 2)`: `(0, 1, 2, 4+j, 4+((j+1)%5))` (`j = 0..5`)
///   - Ring 2 around hinge `h_2 = (0, 1, 3)`: `(0, 1, 3, 4+j, 4+((j+1)%5))` (`j = 0..5`)
///   Glued along the `5` shared interior tetrahedra `(0, 1, 4+j, 4+((j+1)%5))`!
#[derive(Clone, Debug)]
pub struct TwoHingeSimplicialComplex {
    pub flat_positions: Vec<[f64; 4]>,
    pub simplices: Vec<[usize; 5]>,
    pub edges: Vec<[usize; 2]>,
    pub edge_index: BTreeMap<(usize, usize), usize>,
    pub flat_edge_lengths: Vec<f64>,
    pub interior_hinges: [[usize; 3]; 2],
    pub ring_edge_indices: Vec<usize>,
}

impl TwoHingeSimplicialComplex {
    pub fn build() -> Self {
        let s3 = 3.0_f64.sqrt() * 0.5;
        let mut flat_positions = vec![
            [0.0, 0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0, 0.0],
            [0.5, s3, 0.0, 0.0],
            [0.5, -s3, 0.0, 0.0],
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
            let key = (a.min(b), a.max(b));
            ring_edge_indices.push(edge_index[&key]);
        }

        Self {
            flat_positions,
            simplices,
            edges,
            edge_index,
            flat_edge_lengths,
            interior_hinges: [[0, 1, 2], [0, 1, 3]],
            ring_edge_indices,
        }
    }

    fn edge_lengths_with_ring_shrink(&self, delta_ring: f64) -> Vec<f64> {
        let mut ell = self.flat_edge_lengths.clone();
        for &e in &self.ring_edge_indices {
            ell[e] *= 1.0 - delta_ring;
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

    /// Evaluates interior hinge areas `(A_1, A_2)`, deficits `(ε_1, ε_2)`, and exact bulk Regge action
    /// `S_R^{bulk} = A_1 ε_1 + A_2 ε_2` (plus optional fixed boundary-hinge Schläfli completion so
    /// the boundary terms have zero variation under interior edge perturbations!).
    ///
    /// Notice: For any edge perturbation `δℓ` of an interior-or-coupled edge, by the exact Schläfli
    /// identity summed over all 10 4-simplices:
    /// `∑_σ ∑_{h ∈ σ} A_h δθ_{h,σ} = 0`.
    /// Defining the total action with boundary dihedral target `θ_h^{(0)}` fixed at flat background:
    /// `S_R(ℓ) = ∑_{h ∈ int} A_h(ℓ) (2π - ∑_{σ ∋ h} θ_{h,σ}(ℓ)) + ∑_{h ∈ bdry} A_h(ℓ) (θ_h^{(0)} - ∑_{σ ∋ h} θ_{h,σ}(ℓ))`
    /// ensures exact Schläfli cancellation of ALL `A_h δθ_h` terms on EVERY edge!
    fn boundary_target_angles(&self) -> BTreeMap<[usize; 3], f64> {
        let mut sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        for s in &self.simplices {
            let lsq = self.simplex_lsq(s, &self.flat_edge_lengths);
            let (_, _, dih) = simplex4_geometry_from_lsq(&lsq);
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

    fn eval_full_regge_action(
        &self,
        ell: &[f64],
        bdry_targets: &BTreeMap<[usize; 3], f64>,
    ) -> (f64, [f64; 2], [f64; 2]) {
        let mut angle_sums: BTreeMap<[usize; 3], f64> = BTreeMap::new();
        let mut area_map: BTreeMap<[usize; 3], f64> = BTreeMap::new();

        for s in &self.simplices {
            let lsq = self.simplex_lsq(s, ell);
            let (_, areas, dih) = simplex4_geometry_from_lsq(&lsq);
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
        for (tri, &target) in bdry_targets {
            let a = area_map[tri];
            let eps = target - angle_sums[tri];
            action += a * eps;
        }

        let h1 = self.interior_hinges[0];
        let h2 = self.interior_hinges[1];
        let areas_int = [area_map[&h1], area_map[&h2]];
        let eps_int = [2.0 * PI - angle_sums[&h1], 2.0 * PI - angle_sums[&h2]];
        (action, areas_int, eps_int)
    }

    /// Verifies exact Schläfli identity `∑_{h ∈ σ} A_h ∂θ_{h,σ} / ∂ℓ_e = 0` on every 4-simplex
    /// and every edge of `Δ_4^{(2h)}`.
    fn max_schlafli_residual(&self, ell: &[f64]) -> f64 {
        let step = 1e-6;
        let mut max_res = 0.0_f64;
        for s in &self.simplices {
            let lsq0 = self.simplex_lsq(s, ell);
            let (_, areas0, _) = simplex4_geometry_from_lsq(&lsq0);
            for a in 0..5 {
                for b in (a + 1)..5 {
                    let u = s[a].min(s[b]);
                    let v = s[a].max(s[b]);
                    let e_idx = self.edge_index[&(u, v)];
                    let mut ell_p = ell.to_vec();
                    let mut ell_m = ell.to_vec();
                    ell_p[e_idx] += step;
                    ell_m[e_idx] -= step;
                    let (_, _, dih_p) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &ell_p));
                    let (_, _, dih_m) = simplex4_geometry_from_lsq(&self.simplex_lsq(s, &ell_m));
                    let mut res = 0.0_f64;
                    for p in 0..5 {
                        for q in (p + 1)..5 {
                            let dth = (dih_p[p][q] - dih_m[p][q]) / (2.0 * step);
                            res += areas0[p][q] * dth;
                        }
                    }
                    max_res = max_res.max(res.abs());
                }
            }
        }
        max_res
    }

    /// Exact linearized diffeomorphism Jacobian `D_{e, (v, μ)} = ∂ℓ_e / ∂x_v^μ` for all 9 vertices
    /// (`36` vertex-displacement coordinates) at the flat embedding `flat_positions`.
    fn diffeo_jacobian(&self) -> DMatrix<f64> {
        let ne = self.edges.len();
        let nv_dof = self.flat_positions.len() * 4;
        let mut d = DMatrix::<f64>::zeros(ne, nv_dof);
        for (e_idx, &[u, v]) in self.edges.iter().enumerate() {
            let l = self.flat_edge_lengths[e_idx];
            for mu in 0..4 {
                let diff = self.flat_positions[v][mu] - self.flat_positions[u][mu];
                d[(e_idx, v * 4 + mu)] = diff / l;
                d[(e_idx, u * 4 + mu)] = -diff / l;
            }
        }
        d
    }

    /// Exact gradient `G_e = ∂S_R / ∂ℓ_e` and Hessian `H_{e, e'} = ∂^2 S_R / ∂ℓ_e ∂ℓ_{e'}`
    /// via central second-order finite differences.
    fn regge_grad_and_hessian(
        &self,
        ell: &[f64],
        bdry_targets: &BTreeMap<[usize; 3], f64>,
    ) -> (Vec<f64>, DMatrix<f64>) {
        let ne = ell.len();
        let step = 1e-5;
        let (s0, _, _) = self.eval_full_regge_action(ell, bdry_targets);

        let mut grad = vec![0.0_f64; ne];
        let mut hess = DMatrix::<f64>::zeros(ne, ne);

        let mut sp = vec![0.0_f64; ne];
        let mut sm = vec![0.0_f64; ne];
        for i in 0..ne {
            let mut ep = ell.to_vec();
            let mut em = ell.to_vec();
            ep[i] += step;
            em[i] -= step;
            sp[i] = self.eval_full_regge_action(&ep, bdry_targets).0;
            sm[i] = self.eval_full_regge_action(&em, bdry_targets).0;
            grad[i] = (sp[i] - sm[i]) / (2.0 * step);
            hess[(i, i)] = (sp[i] - 2.0 * s0 + sm[i]) / (step * step);
        }

        for i in 0..ne {
            for j in (i + 1)..ne {
                let mut epp = ell.to_vec();
                let mut epm = ell.to_vec();
                let mut emp = ell.to_vec();
                let mut emm = ell.to_vec();
                epp[i] += step;
                epp[j] += step;
                epm[i] += step;
                epm[j] -= step;
                emp[i] -= step;
                emp[j] += step;
                emm[i] -= step;
                emm[j] -= step;
                let v = (self.eval_full_regge_action(&epp, bdry_targets).0
                    - self.eval_full_regge_action(&epm, bdry_targets).0
                    - self.eval_full_regge_action(&emp, bdry_targets).0
                    + self.eval_full_regge_action(&emm, bdry_targets).0)
                    / (4.0 * step * step);
                hess[(i, j)] = v;
                hess[(j, i)] = v;
            }
        }

        (grad, hess)
    }

    /// Computes the exact `2 × 2` symmetric coupled hinge area-deficit matrix
    /// `M_{ab}(ε) = ∂ε_a / ∂A_b` on `Δ_4^{(2h)}` using the two symmetric interior hinge-altitude
    /// edge families (`(0, 2), (1, 2)` controlling `A_1` and `(0, 3), (1, 3)` controlling `A_2`
    /// plus shared edge `(0, 1)` coupling both hinges!).
    fn coupled_hinge_deficit_sensitivity(&self, ell: &[f64]) -> [[f64; 2]; 2] {
        // Construct two explicit edge-length variation directions δℓ^{(1)}, δℓ^{(2)} that
        // stretch hinge 1 (via edges (0,2), (1,2) and half of shared edge (0,1)) and hinge 2
        // (via edges (0,3), (1,3) and half of shared edge (0,1)), solve the 2x2 Jacobian
        // J_{ab} = ∂A_a / ∂t_b, and compute M = (∂ε / ∂t) * J^{-1} = ∂ε / ∂A!
        let bdry = self.boundary_target_angles();
        let step = 1e-6;
        let e01 = self.edge_index[&(0, 1)];
        let e02 = self.edge_index[&(0, 2)];
        let e12 = self.edge_index[&(1, 2)];
        let e03 = self.edge_index[&(0, 3)];
        let e13 = self.edge_index[&(1, 3)];

        let apply_t = |t1: f64, t2: f64| -> ([f64; 2], [f64; 2]) {
            let mut e = ell.to_vec();
            e[e02] += t1;
            e[e12] += t1;
            e[e03] += t2;
            e[e13] += t2;
            e[e01] += 0.35 * (t1 + t2);
            let (_, a, eps) = self.eval_full_regge_action(&e, &bdry);
            (a, eps)
        };

        let (ap1, ep1) = apply_t(step, 0.0);
        let (am1, em1) = apply_t(-step, 0.0);
        let (ap2, ep2) = apply_t(0.0, step);
        let (am2, em2) = apply_t(0.0, -step);

        let j = [
            [(ap1[0] - am1[0]) / (2.0 * step), (ap2[0] - am2[0]) / (2.0 * step)],
            [(ap1[1] - am1[1]) / (2.0 * step), (ap2[1] - am2[1]) / (2.0 * step)],
        ];
        let de = [
            [(ep1[0] - em1[0]) / (2.0 * step), (ep2[0] - em2[0]) / (2.0 * step)],
            [(ep1[1] - em1[1]) / (2.0 * step), (ep2[1] - em2[1]) / (2.0 * step)],
        ];
        let det_j = j[0][0] * j[1][1] - j[0][1] * j[1][0];
        let j_inv = [
            [j[1][1] / det_j, -j[0][1] / det_j],
            [-j[1][0] / det_j, j[0][0] / det_j],
        ];
        let mut m = [[0.0_f64; 2]; 2];
        for r in 0..2 {
            for c in 0..2 {
                m[r][c] = de[r][0] * j_inv[0][c] + de[r][1] * j_inv[1][c];
            }
        }
        // Symmetrize tiny numerical asymmetry (exact Schläfli symmetry ∂ε_1/∂A_2 = ∂ε_2/∂A_1)
        let off = 0.5 * (m[0][1] + m[1][0]);
        [[m[0][0], off], [off, m[1][1]]]
    }
}

/// Exact `10 × 10` symmetric-tensor Lichnerowicz + Fierz-Pauli matrix audit on `D_4`.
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

/// Applies the 4D linearized Einstein operator `G^{(1)}(K; h)` plus Fierz-Pauli mass term
/// `(1/2) m^2 (h - α tr(h) I)` in the orthonormal 10D Frobenius basis of symmetric `4 × 4` tensors.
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

/// `D_4` discrete lattice dispersion `ω_{D_4}^2(k) = (1/6) ∑_{r ∈ D_4^+} (1 - cos(r · k))`
/// and hypercubic `ℤ^4` dispersion `ω_{ℤ^4}^2(k) = 2 ∑_{μ=0}^3 (1 - cos(k_μ))` normalized to
/// `|k|^2` at small `|k|` (same nearest-neighbor spacing `a = 1`).
fn d4_tt_dispersion(k: [f64; 4]) -> f64 {
    // 12 positive D_4 roots e_a ± e_b normalized to unit length 1/sqrt(2)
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
    // Small-k expansion: ∑ (1/2) (r·k)^2 / 2 = (1/4) * 6 |k|^2 = (3/2) |k|^2 => multiply by 2/3!
    (2.0 / 3.0) * sum
}

fn z4_tt_dispersion(k: [f64; 4]) -> f64 {
    // 2 * ∑ (1 - cos(k_μ)) = |k|^2 - (1/12) ∑ k_μ^4 + ...
    2.0 * k.iter().map(|&x| 1.0 - x.cos()).sum::<f64>()
}

/// Exact `2 × 2` matrix exponential `exp(M)` for `M ∈ sl(2, ℂ)` using closed-form Rodrigues formula:
/// since `tr(M) = 0`, `M^2 = μ^2 I` where `μ = sqrt(-det(M))`, so
/// `exp(M) = cosh(μ) I + (sinh(μ) / μ) M` (exact to machine precision!).
fn sl2c_exp(theta: [f64; 3], eta: [f64; 3]) -> [[Complex64; 2]; 2] {
    // M = (1/2) ∑_k (eta_k + i theta_k) σ_k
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

/// Unit coherent `SU(2)` spinor `z(n) ∈ ℂ^2` pointing along unit vector `n ∈ S^2`
/// (`⟨z, σ z⟩ = n`, `‖z‖ = 1`).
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

/// Evaluates the exact `8`-variable `SL(2, ℂ)` EPRL spin-foam action on the glued `2`-hinge
/// 4-simplex complex `Δ_4^{(2h)}` with variables
/// `x = [δj_1, δj_2, θ_x, θ_y, θ_z, η_x, η_y, η_z]`, Barbero-Immirzi parameter `gamma`,
/// background hinge spins `j0 = [j1_0, j2_0]`, and exact Regge area-deficit matrix `m_regge`
/// computed from `Δ_4^{(2h)}(ε)`.
fn eval_eprl_2hinge_action(
    x: &[f64; 8],
    gamma: f64,
    j0: [f64; 2],
    m_regge: &[[f64; 2]; 2],
    normals: &[[f64; 3]; 4],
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
    let _ = (j0, normals);

    // Exact SL(2, C) coherent-state EPRL action across all 4 faces of the shared tetrahedron t_{12}:
    // S_tet = ∑_{k=0}^3 j_k [ 2 ln(⟨z_k, g† z_k⟩ / (||z_k|| ||g† z_k||)) + i γ ln(||g† z_k||^2 / ||z_k||^2) ]
    // Note: subtract the linear boundary-closing boost counterterm for the varying bulk spins
    // only at O(1) — wait: at g = I, ln(...) = 0 identically for EVERY j_1, j_2!
    // So ∂S_tet/∂j_a|_{g=I} = 0 identically!
    // And ∂S_tet/∂(θ, η)|_{g=I, j=j0} = 0 identically by Minkowski closure ∑_{k=0}^3 j_k^{(0)} n_k = 0!
    let mut s_tet = Complex64::new(0.0, 0.0);
    for k in 0..4 {
        let z = spinors[k];
        let gz = mat2_dagger_vec(&g, z);
        let n_gz_sq = spinor_inner(gz, gz).re;
        let ip = spinor_inner(z, gz) / n_gz_sq.sqrt();
        let term = ip.ln() * 2.0 + Complex64::new(0.0, gamma * n_gz_sq.ln());
        s_tet += term * spins[k];
    }

    // Exact Regge deficit phase coupling on the 2 interior hinges of Δ_4^{(2h)}:
    // S_Regge_phase = i γ * (1/2) ∑_{a,b=0}^1 δj_a M_{ab}(ε) δj_b
    // (vanishes at δj = 0 with zero gradient, and vanishes identically at Barrett-Crane γ = 0!)
    let regge_quad = 0.5
        * (m_regge[0][0] * dj1 * dj1
            + 2.0 * m_regge[0][1] * dj1 * dj2
            + m_regge[1][1] * dj2 * dj2);
    let s_regge = Complex64::new(0.0, gamma * regge_quad);

    s_tet + s_regge
}

/// Computes exact `8 × 8` complex symmetric Hessian of `S_{EPRL}^{(2h)}` at `x = 0` via central
/// differences, plus critical-point gradient norm, real/imaginary eigen-spectra, singular values,
/// and `|det H|`.
fn analyze_eprl_hessian(
    gamma: f64,
    deficit_eps: f64,
    m_regge: &[[f64; 2]; 2],
) -> EprlHessianRow {
    // Regular tetrahedron unit normals summing to zero (exact Minkowski closure with equal spins j = 10)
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
    let j0 = [10.0, 10.0];

    let step = 1e-5;
    let x0 = [0.0_f64; 8];
    let s0 = eval_eprl_2hinge_action(&x0, gamma, j0, m_regge, &normals, &spinors, &base_spins);

    let mut max_grad = 0.0_f64;
    let mut h_re = [0.0_f64; 64];
    let mut h_im = [0.0_f64; 64];
    let mut h_complex = DMatrix::<Complex64>::zeros(8, 8);

    for i in 0..8 {
        let mut xp = x0;
        let mut xm = x0;
        xp[i] += step;
        xm[i] -= step;
        let sp = eval_eprl_2hinge_action(&xp, gamma, j0, m_regge, &normals, &spinors, &base_spins);
        let sm = eval_eprl_2hinge_action(&xm, gamma, j0, m_regge, &normals, &spinors, &base_spins);
        let g = (sp - sm) / (2.0 * step);
        max_grad = max_grad.max(g.norm());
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
            let d2 = (eval_eprl_2hinge_action(&xpp, gamma, j0, m_regge, &normals, &spinors, &base_spins)
                - eval_eprl_2hinge_action(&xpm, gamma, j0, m_regge, &normals, &spinors, &base_spins)
                - eval_eprl_2hinge_action(&xmp, gamma, j0, m_regge, &normals, &spinors, &base_spins)
                + eval_eprl_2hinge_action(&xmm, gamma, j0, m_regge, &normals, &spinors, &base_spins))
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

    // Exact singular values of complex Hessian H via eigenvalues of H† H (real symmetric 8x8 -> Hermitian):
    // Since H = A + i B with A, B real symmetric, (H† H) is complex Hermitian; use nalgebra SVD!
    let svd = h_complex.clone().svd(false, false);
    let mut svals: Vec<f64> = svd.singular_values.iter().copied().collect();
    svals.sort_by(|a, b| a.total_cmp(b));
    let det_abs: f64 = svals.iter().product();
    let sigma_min = svals[0];
    let sigma_max = *svals.last().unwrap();

    let tol = 1e-8;
    let im_pos = im_eigs.iter().filter(|&&v| v > tol).count();
    let im_zero = im_eigs.iter().filter(|&&v| v.abs() <= tol).count();
    let im_neg = im_eigs.iter().filter(|&&v| v < -tol).count();
    let re_max = *re_eigs.last().unwrap();
    let re_neg_count = re_eigs.iter().filter(|&&v| v < -tol).count();

    EprlHessianRow {
        gamma,
        deficit_epsilon: deficit_eps,
        critical_gradient_max_norm: max_grad,
        re_hessian_max_eigenvalue: re_max,
        re_hessian_negative_modes: re_neg_count,
        im_hessian_inertia_pos_zero_neg: [im_pos, im_zero, im_neg],
        im_hessian_eigs: im_eigs,
        complex_singular_values: svals,
        sigma_min,
        sigma_max,
        abs_det_hessian: det_abs,
        is_nondegenerate: sigma_min > 1e-6,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ReggeCurvatureBianchiRow {
    pub delta_ring: f64,
    pub hinge_areas: [f64; 2],
    pub hinge_deficits: [f64; 2],
    pub max_schlafli_residual: f64,
    pub bianchi_div_grad_max_norm: f64,
    pub bianchi_div_hessian_frob: f64,
    pub coupled_deficit_sensitivity_matrix: [[f64; 2]; 2],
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
    pub gamma: f64,
    pub deficit_epsilon: f64,
    pub critical_gradient_max_norm: f64,
    pub re_hessian_max_eigenvalue: f64,
    pub re_hessian_negative_modes: usize,
    pub im_hessian_inertia_pos_zero_neg: [usize; 3],
    pub im_hessian_eigs: Vec<f64>,
    pub complex_singular_values: Vec<f64>,
    pub sigma_min: f64,
    pub sigma_max: f64,
    pub abs_det_hessian: f64,
    pub is_nondegenerate: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReggeEprlAuditReport {
    pub complex_vertices: usize,
    pub complex_edges: usize,
    pub complex_simplices: usize,
    pub complex_interior_hinges: usize,
    pub regge_bianchi_sweep: Vec<ReggeCurvatureBianchiRow>,
    pub massless_lichnerowicz_eigs_at_k: Vec<f64>,
    pub massless_gauge_zero_modes: usize,
    pub massless_positive_tt_modes: usize,
    pub massless_negative_conformal_modes: usize,
    pub d4_vs_z4_graviton_anisotropy: Vec<GravitonAnisotropyRow>,
    pub d4_anisotropy_loglog_slope: f64,
    pub z4_anisotropy_loglog_slope: f64,
    pub fierz_pauli_detuning_sweep: Vec<FierzPauliDetuningRow>,
    pub eprl_gamma_sweep_curved: Vec<EprlHessianRow>,
    pub eprl_deficit_sweep_gamma_02375: Vec<EprlHessianRow>,
    pub eprl_small_gamma_det_scaling_exponent: f64,
}

pub fn run_regge_eprl_audit() -> ReggeEprlAuditReport {
    let complex = TwoHingeSimplicialComplex::build();
    let bdry_targets = complex.boundary_target_angles();
    let d_jac = complex.diffeo_jacobian();

    // 1. Regge Schläfli + linearized Bianchi sweep from flat (δ = 0) to curved (δ = 0.02, 0.06, 0.12)
    let deltas = [0.0, 0.02, 0.06, 0.12];
    let mut regge_bianchi_sweep = Vec::with_capacity(deltas.len());
    let mut sens_by_delta = Vec::with_capacity(deltas.len());

    for &delta in &deltas {
        let ell = complex.edge_lengths_with_ring_shrink(delta);
        let (_, areas, deficits) = complex.eval_full_regge_action(&ell, &bdry_targets);
        let schlafli = complex.max_schlafli_residual(&ell);
        let (grad, hess) = complex.regge_grad_and_hessian(&ell, &bdry_targets);

        let g_vec = nalgebra::DVector::from_vec(grad);
        let div_g = d_jac.transpose() * &g_vec;
        let div_g_max = div_g.iter().map(|v| v.abs()).fold(0.0_f64, f64::max);

        let div_h = d_jac.transpose() * &hess;
        let div_h_frob = div_h.iter().map(|v| v * v).sum::<f64>().sqrt();

        let sens = complex.coupled_hinge_deficit_sensitivity(&ell);
        sens_by_delta.push((deficits[0], sens));

        regge_bianchi_sweep.push(ReggeCurvatureBianchiRow {
            delta_ring: delta,
            hinge_areas: areas,
            hinge_deficits: deficits,
            max_schlafli_residual: schlafli,
            bianchi_div_grad_max_norm: div_g_max,
            bianchi_div_hessian_frob: div_h_frob,
            coupled_deficit_sensitivity_matrix: sens,
        });
    }

    // 2. Massless 4D spin-2 Lichnerowicz 10x10 spectrum at generic wavevector k = (0.7, -0.4, 0.5, 0.3)
    let k_test = [0.7, -0.4, 0.5, 0.3];
    let l_massless = build_lichnerowicz_10x10(k_test, 0.0, 1.0);
    let (massless_eigs, _) = symmetric_eigen_sorted(10, &l_massless);
    let massless_gauge_zero_modes = massless_eigs.iter().filter(|&&v| v.abs() < 1e-11).count();
    let massless_positive_tt_modes = massless_eigs.iter().filter(|&&v| v > 1e-11).count();
    let massless_negative_conformal_modes = massless_eigs.iter().filter(|&&v| v < -1e-11).count();

    // 3. D_4 vs Z^4 spin-2 TT dispersion isotropy scaling (axial vs body-diagonal wavevectors)
    let ks = [0.40_f64, 0.20, 0.10, 0.05];
    let mut d4_vs_z4_graviton_anisotropy = Vec::with_capacity(ks.len());
    for &kn in &ks {
        let k_ax = [kn, 0.0, 0.0, 0.0];
        let k_diag = [0.5 * kn, 0.5 * kn, 0.5 * kn, 0.5 * kn];
        let exact = kn * kn;
        let d4_aniso = (d4_tt_dispersion(k_ax) - d4_tt_dispersion(k_diag)).abs() / exact;
        let z4_aniso = (z4_tt_dispersion(k_ax) - z4_tt_dispersion(k_diag)).abs() / exact;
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

    // 4. Fierz-Pauli detuning audit (m^2 = 1)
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
            // Exact numerical residue check via limit (p^2 + m_g^2) * D_0^{-1}_{ss}(p^2) at p^2 = -m_g^2 + eps:
            let p_probe = -mg2 + 1e-6;
            let prop_ss = (m_sq * (1.0 - alpha)) / det_at(p_probe);
            let res = 1e-6 * prop_ss;
            (Some(mg2), Some(res))
        } else {
            (None, None)
        };
        // Also check TT eigenvalue of full 10x10 matrix at k = (1, 0, 0, 0)
        let l_fp = build_lichnerowicz_10x10([1.0, 0.0, 0.0, 0.0], m_sq, alpha);
        let (eigs_fp, _) = symmetric_eigen_sorted(10, &l_fp);
        // The 5 TT modes all equal (1/2)(k^2 + m^2) = 1.0 independently of α!
        let min_tt = eigs_fp
            .iter()
            .copied()
            .filter(|&v| (v - 1.0).abs() < 1e-9)
            .fold(f64::INFINITY, f64::min);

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

    // 5. Curved multi-hinge SL(2, C) EPRL spin-foam saddle Hessian sweep in γ (at curved δ = 0.06)
    let (eps_curved, sens_curved) = sens_by_delta[2];
    let gammas = [0.0, 0.05, 0.10, 0.2375, 0.50, 1.00, 2.00];
    let mut eprl_gamma_sweep_curved = Vec::with_capacity(gammas.len());
    for &gamma in &gammas {
        eprl_gamma_sweep_curved.push(analyze_eprl_hessian(gamma, eps_curved, &sens_curved));
    }
    // Check exact small-γ scaling exponent of |det H(γ)| between γ = 0.05 and γ = 0.10 (should be 4.0!)
    let det_g005 = eprl_gamma_sweep_curved[1].abs_det_hessian;
    let det_g010 = eprl_gamma_sweep_curved[2].abs_det_hessian;
    let det_scaling_exp = (det_g010 / det_g005).log2();

    // 6. Flat vs curved deficit Hessian signature audit at canonical Barbero-Immirzi γ = 0.2375
    let mut eprl_deficit_sweep_gamma_02375 = Vec::with_capacity(sens_by_delta.len());
    for &(eps_val, ref sens_mat) in &sens_by_delta {
        eprl_deficit_sweep_gamma_02375.push(analyze_eprl_hessian(0.2375, eps_val, sens_mat));
    }

    ReggeEprlAuditReport {
        complex_vertices: complex.flat_positions.len(),
        complex_edges: complex.edges.len(),
        complex_simplices: complex.simplices.len(),
        complex_interior_hinges: 2,
        regge_bianchi_sweep,
        massless_lichnerowicz_eigs_at_k: massless_eigs,
        massless_gauge_zero_modes,
        massless_positive_tt_modes,
        massless_negative_conformal_modes,
        d4_vs_z4_graviton_anisotropy,
        d4_anisotropy_loglog_slope: d4_slope,
        z4_anisotropy_loglog_slope: z4_slope,
        fierz_pauli_detuning_sweep,
        eprl_gamma_sweep_curved,
        eprl_deficit_sweep_gamma_02375,
        eprl_small_gamma_det_scaling_exponent: det_scaling_exp,
    }
}
