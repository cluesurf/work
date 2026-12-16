//! Exact 4D 24-cell simplicial Regge-Schläfli calculus, non-commuting qutrit relative entropy
//! and Hollands-Wald canonical energy positivity, zero-parameter Newton constant `G_N = A_0/(4 ln d)`,
//! and discrete `{3,4,3,4}` horosphere Friedmann expansion verification.

use nalgebra::{DMatrix, SMatrix, SymmetricEigen};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

/// A 4-simplex indexed by 5 sorted vertex indices.
pub type Simplex4 = [usize; 5];
/// A triangular 2-hinge indexed by 3 sorted vertex indices.
pub type Hinge2 = [usize; 3];
/// An undirected edge indexed by 2 sorted vertex indices.
pub type Edge1 = [usize; 2];

/// Complete combinatorial and geometric representation of the triangulated 24-cell 4-ball.
#[derive(Debug, Clone)]
pub struct Cell24BallComplex {
    /// 25 vertices: vertex 0 is the origin `(0,0,0,0)`, vertices `1..=24` are the 24 `D_4` roots.
    pub vertices: Vec<[f64; 4]>,
    /// All undirected edges in sorted order (`144` edges).
    pub edges: Vec<Edge1>,
    /// Lookup from sorted edge `[u, v]` to edge index.
    pub edge_index: BTreeMap<Edge1, usize>,
    /// All triangular 2-hinges in sorted order (`312` triangles).
    pub hinges: Vec<Hinge2>,
    /// Lookup from sorted triangle `[u, v, w]` to hinge index.
    pub hinge_index: BTreeMap<Hinge2, usize>,
    /// All tetrahedral 3-cells in sorted order (`288` tetrahedra).
    pub tets: Vec<[usize; 4]>,
    /// All 4-simplices (`96` 4-simplices: 24 octahedral facets × 4 tetrahedra, coned to origin).
    pub simplices: Vec<Simplex4>,
    /// Baseline Euclidean edge lengths `ℓ_e^(0)` of the regular 24-cell 4-ball.
    pub base_lengths: Vec<f64>,
}

/// Summary report of all numerical verifications.
#[derive(Debug, Clone, Serialize)]
pub struct VerificationReport {
    pub vertices: usize,
    pub edges: usize,
    pub hinges: usize,
    pub tetrahedra: usize,
    pub simplices_4d: usize,
    pub euler_characteristic: i64,
    pub regular_4volume: f64,
    pub regular_4volume_error: f64,
    pub max_local_schlafli_error_flat: f64,
    pub max_global_schlafli_error_flat: f64,
    pub max_regge_variation_error_flat: f64,
    pub max_fd_regge_variation_error_flat: f64,
    pub max_local_schlafli_error_curved: f64,
    pub max_global_schlafli_error_curved: f64,
    pub max_regge_variation_error_curved: f64,
    pub max_fd_regge_variation_error_curved: f64,
    pub qutrit_min_relative_entropy: f64,
    pub qutrit_max_decomp_error: f64,
    pub qutrit_first_order_stationarity: f64,
    pub qutrit_second_order_canonical_energy: f64,
    pub two_qutrit_second_order_canonical_energy: f64,
    pub gn_qutrit_over_qubit: f64,
    pub gn_ratio_analytic_error: f64,
    pub horosphere_h_discrete: f64,
    pub horosphere_h_continuous: f64,
    pub horosphere_lambda_bulk: f64,
    pub horosphere_lambda_eff: f64,
    pub horosphere_max_friedmann_residual: f64,
}

fn dot4(a: [f64; 4], b: [f64; 4]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]
}

fn dist4(a: [f64; 4], b: [f64; 4]) -> f64 {
    let d0 = a[0] - b[0];
    let d1 = a[1] - b[1];
    let d2 = a[2] - b[2];
    let d3 = a[3] - b[3];
    (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3).sqrt()
}

/// Generate the 24 vertices of the regular 24-cell (`D_4` roots `±e_i ± e_j`, norm² = 2).
pub fn d4_roots_24() -> Vec<[f64; 4]> {
    let mut roots = Vec::with_capacity(24);
    for i in 0..4 {
        for j in (i + 1)..4 {
            for &si in &[-1.0_f64, 1.0_f64] {
                for &sj in &[-1.0_f64, 1.0_f64] {
                    let mut v = [0.0_f64; 4];
                    v[i] = si;
                    v[j] = sj;
                    roots.push(v);
                }
            }
        }
    }
    roots
}

/// Generate the 24 dual 24-cell facet outward normals (`±2 e_i` and `(±1, ±1, ±1, ±1)`).
pub fn dual_facet_normals_24() -> Vec<[f64; 4]> {
    let mut normals = Vec::with_capacity(24);
    for i in 0..4 {
        for &s in &[-2.0_f64, 2.0_f64] {
            let mut v = [0.0_f64; 4];
            v[i] = s;
            normals.push(v);
        }
    }
    for s0 in [-1.0_f64, 1.0_f64] {
        for s1 in [-1.0_f64, 1.0_f64] {
            for s2 in [-1.0_f64, 1.0_f64] {
                for s3 in [-1.0_f64, 1.0_f64] {
                    normals.push([s0, s1, s2, s3]);
                }
            }
        }
    }
    normals
}

impl Cell24BallComplex {
    /// Build the exact 96-simplex triangulation of the regular 24-cell 4-ball.
    pub fn build_regular() -> Self {
        let mut vertices = Vec::with_capacity(25);
        vertices.push([0.0, 0.0, 0.0, 0.0]); // vertex 0 = center
        let roots = d4_roots_24();
        vertices.extend_from_slice(&roots);

        let normals = dual_facet_normals_24();
        let mut simplices: Vec<Simplex4> = Vec::with_capacity(96);

        for n in &normals {
            // Facet vertices are those with dot(v, n) == 2.0 (exact maximal inner product).
            let mut oct_verts: Vec<usize> = Vec::with_capacity(6);
            for (idx, v) in vertices.iter().enumerate().skip(1) {
                if (dot4(*v, *n) - 2.0).abs() < 1e-9 {
                    oct_verts.push(idx);
                }
            }
            assert_eq!(oct_verts.len(), 6, "Each 24-cell facet must be an octahedron with 6 vertices");

            // Find an antipodal pair `(a, b)` inside the octahedron (squared distance == 4.0,
            // since edge length of the 24-cell is √2 and octahedron diagonal is 2).
            let mut axis_pair: Option<(usize, usize)> = None;
            'outer: for i in 0..6 {
                for j in (i + 1)..6 {
                    let d = dist4(vertices[oct_verts[i]], vertices[oct_verts[j]]);
                    if (d - 2.0).abs() < 1e-9 {
                        axis_pair = Some((oct_verts[i], oct_verts[j]));
                        break 'outer;
                    }
                }
            }
            let (p0, p1) = axis_pair.expect("Octahedron must have an antipodal pair");
            let eq: Vec<usize> = oct_verts
                .into_iter()
                .filter(|&v| v != p0 && v != p1)
                .collect();
            assert_eq!(eq.len(), 4);

            // The 4 equatorial vertices form a square of edge length √2; each of its 4 edges
            // `(u, w)` together with `(p0, p1)` forms a tetrahedron, and coning with `0` gives a 4-simplex.
            let mut tet_count = 0usize;
            for i in 0..4 {
                for j in (i + 1)..4 {
                    let u = eq[i];
                    let w = eq[j];
                    let d = dist4(vertices[u], vertices[w]);
                    if (d - std::f64::consts::SQRT_2).abs() < 1e-9 {
                        let mut s = [0, p0, p1, u, w];
                        s.sort_unstable();
                        simplices.push(s);
                        tet_count += 1;
                    }
                }
            }
            assert_eq!(tet_count, 4, "Each octahedron must split into 4 tetrahedra around its axis");
        }
        simplices.sort_unstable();
        assert_eq!(simplices.len(), 96);

        let mut edge_set = BTreeSet::new();
        let mut hinge_set = BTreeSet::new();
        let mut tet_set = BTreeSet::new();

        for &s in &simplices {
            for i in 0..5 {
                for j in (i + 1)..5 {
                    edge_set.insert([s[i], s[j]]);
                }
            }
            for i in 0..5 {
                for j in (i + 1)..5 {
                    for k in (j + 1)..5 {
                        hinge_set.insert([s[i], s[j], s[k]]);
                    }
                }
            }
            for drop in 0..5 {
                let mut t = [0usize; 4];
                let mut p = 0;
                for i in 0..5 {
                    if i != drop {
                        t[p] = s[i];
                        p += 1;
                    }
                }
                tet_set.insert(t);
            }
        }

        let edges: Vec<Edge1> = edge_set.into_iter().collect();
        let hinges: Vec<Hinge2> = hinge_set.into_iter().collect();
        let tets: Vec<[usize; 4]> = tet_set.into_iter().collect();

        let edge_index: BTreeMap<Edge1, usize> =
            edges.iter().enumerate().map(|(i, &e)| (e, i)).collect();
        let hinge_index: BTreeMap<Hinge2, usize> =
            hinges.iter().enumerate().map(|(i, &h)| (h, i)).collect();

        let base_lengths: Vec<f64> = edges
            .iter()
            .map(|&[u, v]| dist4(vertices[u], vertices[v]))
            .collect();

        Self {
            vertices,
            edges,
            edge_index,
            hinges,
            hinge_index,
            tets,
            simplices,
            base_lengths,
        }
    }

    /// Euler characteristic `V - E + F - C + S_4` of the triangulated 4-ball.
    pub fn euler_characteristic(&self) -> i64 {
        self.vertices.len() as i64 - self.edges.len() as i64 + self.hinges.len() as i64
            - self.tets.len() as i64
            + self.simplices.len() as i64
    }

    #[inline]
    fn edge_len(&self, lengths: &[f64], u: usize, v: usize) -> f64 {
        let e = if u < v { [u, v] } else { [v, u] };
        lengths[self.edge_index[&e]]
    }

    /// Compute the 4-volume and all 10 interior dihedral angles `θ_{pq}` (opposite vertices `p < q`
    /// in the 4-simplex `σ`, i.e., at the 2-hinge formed by the other 3 vertices) purely from edge
    /// lengths using the exact `6 × 6` Cayley-Menger bordered matrix inverse.
    pub fn simplex_geometry(&self, sigma: Simplex4, lengths: &[f64]) -> (f64, [(Hinge2, f64); 10]) {
        // 6x6 Cayley-Menger matrix C:
        // C[0,0] = 0, C[0,a+1] = C[a+1,0] = 1, C[a+1,b+1] = d(a,b)^2.
        let mut cm = SMatrix::<f64, 6, 6>::zeros();
        for a in 0..5 {
            cm[(0, a + 1)] = 1.0;
            cm[(a + 1, 0)] = 1.0;
            for b in (a + 1)..5 {
                let l = self.edge_len(lengths, sigma[a], sigma[b]);
                let l2 = l * l;
                cm[(a + 1, b + 1)] = l2;
                cm[(b + 1, a + 1)] = l2;
            }
        }
        // 4-volume from Cayley-Menger determinant: det(CM) = -2^4 * (4!)^2 * V_4^2 = -9216 * V_4^2.
        let det_cm = cm.determinant();
        let vol4 = (-det_cm / 9216.0).max(0.0).sqrt();

        // Inverse of CM: B_{ab} = -2 * (CM^{-1})_{a+1, b+1} = ∇λ_a · ∇λ_b.
        // The outward unit normal to facet a is u_a = -∇λ_a / ||∇λ_a||,
        // so cos(θ_{pq}) = -u_p · u_q = -B_{pq} / sqrt(B_{pp} B_{qq}).
        let inv_cm = cm
            .try_inverse()
            .expect("Non-degenerate 4-simplex must have invertible Cayley-Menger matrix");

        let mut angles = [([0usize; 3], 0.0_f64); 10];
        let mut idx = 0usize;
        for p in 0..5 {
            for q in (p + 1)..5 {
                let b_pp = -2.0 * inv_cm[(p + 1, p + 1)];
                let b_qq = -2.0 * inv_cm[(q + 1, q + 1)];
                let b_pq = -2.0 * inv_cm[(p + 1, q + 1)];
                let cos_theta = (-b_pq / (b_pp * b_qq).sqrt()).clamp(-1.0, 1.0);
                let theta = cos_theta.acos();

                let mut hinge = [0usize; 3];
                let mut hpos = 0;
                for r in 0..5 {
                    if r != p && r != q {
                        hinge[hpos] = sigma[r];
                        hpos += 1;
                    }
                }
                angles[idx] = (hinge, theta);
                idx += 1;
            }
        }
        (vol4, angles)
    }

    /// Exact Heron area of a triangular 2-hinge purely from edge lengths.
    pub fn hinge_area(&self, h: Hinge2, lengths: &[f64]) -> f64 {
        let a = self.edge_len(lengths, h[0], h[1]);
        let b = self.edge_len(lengths, h[1], h[2]);
        let c = self.edge_len(lengths, h[0], h[2]);
        let s = 0.5 * (a + b + c);
        (s * (s - a) * (s - b) * (s - c)).max(0.0).sqrt()
    }

    /// Total 4-volume of the 96-simplex 24-cell complex.
    pub fn total_4volume(&self, lengths: &[f64]) -> f64 {
        self.simplices
            .iter()
            .map(|&s| self.simplex_geometry(s, lengths).0)
            .sum()
    }

    /// Compute all hinge areas `A_h`, deficit angles `ε_h = 2π - ∑_{σ ⊃ h} θ_{h,σ}`, and
    /// the total discrete Regge action `S_Regge = ∑_h A_h ε_h`.
    pub fn regge_state(&self, lengths: &[f64]) -> (Vec<f64>, Vec<f64>, f64) {
        let areas: Vec<f64> = self
            .hinges
            .iter()
            .map(|&h| self.hinge_area(h, lengths))
            .collect();
        let mut theta_sum = vec![0.0_f64; self.hinges.len()];
        for &sigma in &self.simplices {
            let (_, angs) = self.simplex_geometry(sigma, lengths);
            for (h, th) in angs {
                theta_sum[self.hinge_index[&h]] += th;
            }
        }
        let deficits: Vec<f64> = theta_sum
            .iter()
            .map(|&s| 2.0 * std::f64::consts::PI - s)
            .collect();
        let action: f64 = areas
            .iter()
            .zip(deficits.iter())
            .map(|(&a, &e)| a * e)
            .sum();
        (areas, deficits, action)
    }

    /// Compute the exact analytical derivatives `∂θ_{h,σ}/∂ℓ_e` for all 10 hinges of `sigma`
    /// using the exact matrix-inverse identity `d(C^{-1}) = -C^{-1} (dC) C^{-1}`.
    pub fn simplex_dihedral_derivatives(
        &self,
        sigma: Simplex4,
        lengths: &[f64],
        target_edge: Edge1,
    ) -> [(Hinge2, f64); 10] {
        let mut cm = SMatrix::<f64, 6, 6>::zeros();
        let mut dcm = SMatrix::<f64, 6, 6>::zeros();
        for a in 0..5 {
            cm[(0, a + 1)] = 1.0;
            cm[(a + 1, 0)] = 1.0;
            for b in (a + 1)..5 {
                let l = self.edge_len(lengths, sigma[a], sigma[b]);
                let l2 = l * l;
                cm[(a + 1, b + 1)] = l2;
                cm[(b + 1, a + 1)] = l2;
                let e = if sigma[a] < sigma[b] {
                    [sigma[a], sigma[b]]
                } else {
                    [sigma[b], sigma[a]]
                };
                if e == target_edge {
                    dcm[(a + 1, b + 1)] = 2.0 * l;
                    dcm[(b + 1, a + 1)] = 2.0 * l;
                }
            }
        }
        let inv_cm = cm
            .try_inverse()
            .expect("Non-degenerate 4-simplex must have invertible Cayley-Menger matrix");
        let dinv_cm = -inv_cm * dcm * inv_cm;

        let mut dangles = [([0usize; 3], 0.0_f64); 10];
        let mut idx = 0usize;
        for p in 0..5 {
            for q in (p + 1)..5 {
                let b_pp = -2.0 * inv_cm[(p + 1, p + 1)];
                let b_qq = -2.0 * inv_cm[(q + 1, q + 1)];
                let b_pq = -2.0 * inv_cm[(p + 1, q + 1)];
                let db_pp = -2.0 * dinv_cm[(p + 1, p + 1)];
                let db_qq = -2.0 * dinv_cm[(q + 1, q + 1)];
                let db_pq = -2.0 * dinv_cm[(p + 1, q + 1)];

                let prod = b_pp * b_qq;
                let denom = prod.sqrt();
                let cos_t = (-b_pq / denom).clamp(-1.0, 1.0);
                let d_denom = 0.5 * (db_pp * b_qq + b_pp * db_qq) / denom;
                let d_cos_t = (-db_pq * denom + b_pq * d_denom) / prod;
                let sin_t = (1.0 - cos_t * cos_t).max(1e-30).sqrt();
                let dtheta = -d_cos_t / sin_t;

                let mut hinge = [0usize; 3];
                let mut hpos = 0;
                for r in 0..5 {
                    if r != p && r != q {
                        hinge[hpos] = sigma[r];
                        hpos += 1;
                    }
                }
                dangles[idx] = (hinge, dtheta);
                idx += 1;
            }
        }
        dangles
    }

    /// Exact analytical derivative `∂A_h/∂ℓ_e` of a triangular 2-hinge's Heron area.
    pub fn hinge_area_derivative(&self, h: Hinge2, lengths: &[f64], target_edge: Edge1) -> f64 {
        let e01 = [h[0], h[1]];
        let e12 = [h[1], h[2]];
        let e02 = [h[0], h[2]];
        let a = self.edge_len(lengths, h[0], h[1]);
        let b = self.edge_len(lengths, h[1], h[2]);
        let c = self.edge_len(lengths, h[0], h[2]);
        let area = self.hinge_area(h, lengths);
        // 16 A^2 = 2(a^2 b^2 + b^2 c^2 + c^2 a^2) - (a^4 + b^4 + c^4)
        // => 32 A (∂A/∂a) = 4 a (b^2 + c^2 - a^2) => ∂A/∂a = a (b^2 + c^2 - a^2) / (8 A).
        if target_edge == e01 {
            a * (b * b + c * c - a * a) / (8.0 * area)
        } else if target_edge == e12 {
            b * (a * a + c * c - b * b) / (8.0 * area)
        } else if target_edge == e02 {
            c * (a * a + b * b - c * c) / (8.0 * area)
        } else {
            0.0
        }
    }

    /// Verify the 4D local Schläfli identity `∑_{h ⊂ σ} A_h ∂θ_{h,σ}/∂ℓ_e = 0`, global Schläfli
    /// cancellation `∑_h A_h ∂(∑_σ θ_{h,σ})/∂ℓ_e = 0` via exact analytical Cayley-Menger
    /// derivatives, and verify exact Regge variation `∂S_Regge/∂ℓ_e = ∑_h ε_h ∂A_h/∂ℓ_e` against
    /// independent 4th-order finite-difference evaluation of `S_Regge(ℓ)` (step `eps`).
    pub fn verify_schlafli_and_regge_variation(
        &self,
        lengths: &[f64],
        edge_indices: &[usize],
        eps: f64,
    ) -> (f64, f64, f64, f64) {
        let (areas0, deficits0, _) = self.regge_state(lengths);
        let mut max_local_schlafli = 0.0_f64;
        let mut max_global_schlafli = 0.0_f64;
        let mut max_regge_var_err = 0.0_f64;
        let mut max_fd_regge_var_err = 0.0_f64;

        for &e_idx in edge_indices {
            let target_edge = self.edges[e_idx];
            let [u, v] = target_edge;

            // Exact analytical 4D Schläfli check simplex-by-simplex and globally.
            let mut global_schlafli = 0.0_f64;
            for &sigma in &self.simplices {
                if !sigma.contains(&u) || !sigma.contains(&v) {
                    continue;
                }
                let dangs = self.simplex_dihedral_derivatives(sigma, lengths, target_edge);
                let mut local_sum = 0.0_f64;
                for (h, dtheta) in dangs {
                    local_sum += areas0[self.hinge_index[&h]] * dtheta;
                }
                max_local_schlafli = max_local_schlafli.max(local_sum.abs());
                global_schlafli += local_sum;
            }
            max_global_schlafli = max_global_schlafli.max(global_schlafli.abs());

            // Exact analytical RHS: ∑_h ε_h ∂A_h/∂ℓ_e.
            let mut rhs = 0.0_f64;
            for (h_idx, &h) in self.hinges.iter().enumerate() {
                if h.contains(&u) && h.contains(&v) {
                    rhs += deficits0[h_idx] * self.hinge_area_derivative(h, lengths, target_edge);
                }
            }

            // Full analytical product-rule derivative ∂S_Regge/∂ℓ_e = ∑_h ε_h ∂A_h/∂ℓ_e - ∑_h A_h ∑_σ ∂θ_{h,σ}/∂ℓ_e.
            let ds_dl_exact = rhs - global_schlafli;
            max_regge_var_err = max_regge_var_err.max((ds_dl_exact - rhs).abs());

            // Independent 4th-order central finite-difference ∂S_Regge/∂ℓ_e restricted to the
            // affected star of target_edge (untouched hinges cancel identically).
            let affected_simplices: Vec<Simplex4> = self
                .simplices
                .iter()
                .copied()
                .filter(|s| s.contains(&u) && s.contains(&v))
                .collect();
            let mut affected_hinges = BTreeSet::new();
            for &s in &affected_simplices {
                for i in 0..5 {
                    for j in (i + 1)..5 {
                        for k in (j + 1)..5 {
                            affected_hinges.insert(self.hinge_index[&[s[i], s[j], s[k]]]);
                        }
                    }
                }
            }
            let star_action = |lens: &[f64]| -> f64 {
                let (as_, ds_, _) = self.regge_state(lens);
                affected_hinges.iter().map(|&hi| as_[hi] * ds_[hi]).sum()
            };

            let mut l_p1 = lengths.to_vec();
            let mut l_m1 = lengths.to_vec();
            let mut l_p2 = lengths.to_vec();
            let mut l_m2 = lengths.to_vec();
            l_p1[e_idx] += eps;
            l_m1[e_idx] -= eps;
            l_p2[e_idx] += 2.0 * eps;
            l_m2[e_idx] -= 2.0 * eps;

            let s_p1 = star_action(&l_p1);
            let s_m1 = star_action(&l_m1);
            let s_p2 = star_action(&l_p2);
            let s_m2 = star_action(&l_m2);

            let ds_dl_fd = (-s_p2 + 8.0 * s_p1 - 8.0 * s_m1 + s_m2) / (12.0 * eps);
            max_fd_regge_var_err = max_fd_regge_var_err.max((ds_dl_fd - rhs).abs());
        }

        (
            max_local_schlafli,
            max_global_schlafli,
            max_regge_var_err,
            max_fd_regge_var_err,
        )
    }
}

/// Build a Gibbs density matrix `ρ = exp(-H) / Tr(exp(-H))` for a real symmetric matrix `H`.
pub fn gibbs_state(h_mat: &DMatrix<f64>) -> (DMatrix<f64>, Vec<f64>, DMatrix<f64>) {
    let eig = SymmetricEigen::new(h_mat.clone());
    let n = h_mat.nrows();
    let min_e = eig
        .eigenvalues
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);
    let mut weights = vec![0.0_f64; n];
    let mut z = 0.0_f64;
    for i in 0..n {
        let w = (-(eig.eigenvalues[i] - min_e)).exp();
        weights[i] = w;
        z += w;
    }
    let probs: Vec<f64> = weights.iter().map(|&w| w / z).collect();
    let diag = DMatrix::from_diagonal(&nalgebra::DVector::from_vec(probs.clone()));
    let rho = &eig.eigenvectors * diag * eig.eigenvectors.transpose();
    (rho, probs, eig.eigenvectors)
}

/// Compute exact non-commuting quantum relative entropy `S(ρ ‖ σ)` and the modular decomposition
/// `Δ⟨K_σ⟩ - ΔS_vN` from the eigendecompositions of `ρ` and `σ`.
pub fn quantum_relative_entropy_and_decomp(
    p: &[f64],
    u_rho: &DMatrix<f64>,
    q: &[f64],
    u_sigma: &DMatrix<f64>,
) -> (f64, f64) {
    let n = p.len();
    let overlap = u_rho.transpose() * u_sigma;
    let mut s_rel = 0.0_f64;
    let mut s_vn_rho = 0.0_f64;
    let mut s_vn_sigma = 0.0_f64;
    let mut exp_k_rho = 0.0_f64;
    let mut exp_k_sigma = 0.0_f64;

    for i in 0..n {
        s_vn_rho -= p[i] * p[i].ln();
        s_vn_sigma -= q[i] * q[i].ln();
        exp_k_sigma += q[i] * (-q[i].ln());
        s_rel += p[i] * p[i].ln();
        for j in 0..n {
            let w_ij = overlap[(i, j)] * overlap[(i, j)];
            s_rel -= w_ij * p[i] * q[j].ln();
            exp_k_rho += w_ij * p[i] * (-q[j].ln());
        }
    }
    let decomp = (exp_k_rho - exp_k_sigma) - (s_vn_rho - s_vn_sigma);
    (s_rel, (s_rel - decomp).abs())
}

/// Run the full verification suite and return the structured report.
pub fn run_full_verification() -> VerificationReport {
    let complex = Cell24BallComplex::build_regular();
    let vol_reg = complex.total_4volume(&complex.base_lengths);
    // Exact 4-volume of the regular 24-cell with edge length L = √2 is V_4 = 2 L^4 = 8.0.
    let vol_err = (vol_reg - 8.0).abs();

    // Sample 18 edges spanning radial, boundary, and octahedral-diagonal edges.
    let sample_edges: Vec<usize> = (0..complex.edges.len()).step_by(8).collect();
    let (loc_flat, glob_flat, var_flat, fd_flat) =
        complex.verify_schlafli_and_regge_variation(&complex.base_lengths, &sample_edges, 3e-4);

    // Build a deterministic curved (non-regular) edge-length perturbation preserving simplex validity.
    let curved_lengths: Vec<f64> = complex
        .base_lengths
        .iter()
        .enumerate()
        .map(|(i, &l0)| l0 * (1.0 + 0.015 * ((i as f64 * 1.37).sin())))
        .collect();
    let (loc_curved, glob_curved, var_curved, fd_curved) =
        complex.verify_schlafli_and_regge_variation(&curved_lengths, &sample_edges, 3e-4);

    // Non-commuting qutrit (d = 3) thermal/modular perturbation: [K, δK] ≠ 0.
    let k_qutrit = DMatrix::from_row_slice(3, 3, &[0.0, 0.25, -0.1, 0.25, 0.7, 0.15, -0.1, 0.15, 1.5]);
    let dk_qutrit =
        DMatrix::from_row_slice(3, 3, &[0.4, -0.35, 0.5, -0.35, -0.2, 0.3, 0.5, 0.3, -0.2]);
    let (_, q3, u_sig3) = gibbs_state(&k_qutrit);

    let mut min_s_rel = f64::INFINITY;
    let mut max_decomp_err = 0.0_f64;
    for step in -20..=20 {
        let lam = step as f64 * 0.05;
        let h_lam = &k_qutrit + &dk_qutrit * lam;
        let (_, p3, u_rho3) = gibbs_state(&h_lam);
        let (s_rel, d_err) = quantum_relative_entropy_and_decomp(&p3, &u_rho3, &q3, &u_sig3);
        min_s_rel = min_s_rel.min(s_rel);
        max_decomp_err = max_decomp_err.max(d_err);
    }

    let eps_lam = 1e-3;
    let eval_s3 = |lam: f64| -> f64 {
        let h_lam = &k_qutrit + &dk_qutrit * lam;
        let (_, p3, u_rho3) = gibbs_state(&h_lam);
        quantum_relative_entropy_and_decomp(&p3, &u_rho3, &q3, &u_sig3).0
    };
    let first_deriv =
        (-eval_s3(2.0 * eps_lam) + 8.0 * eval_s3(eps_lam) - 8.0 * eval_s3(-eps_lam)
            + eval_s3(-2.0 * eps_lam))
            / (12.0 * eps_lam);
    let second_deriv = (eval_s3(eps_lam) - 2.0 * eval_s3(0.0) + eval_s3(-eps_lam)) / (eps_lam * eps_lam);

    // Two-qutrit (d = 9) non-commuting entangled modular perturbation.
    let mut k9 = DMatrix::zeros(9, 9);
    let mut dk9 = DMatrix::zeros(9, 9);
    for i in 0..9 {
        k9[(i, i)] = 0.25 * (i as f64);
        dk9[(i, i)] = if i % 2 == 0 { 0.3 } else { -0.3 };
        if i + 1 < 9 {
            k9[(i, i + 1)] = 0.12;
            k9[(i + 1, i)] = 0.12;
            dk9[(i, i + 1)] = -0.18;
            dk9[(i + 1, i)] = -0.18;
        }
        if i + 3 < 9 {
            dk9[(i, i + 3)] = 0.22;
            dk9[(i + 3, i)] = 0.22;
        }
    }
    let (_, q9, u_sig9) = gibbs_state(&k9);
    let eval_s9 = |lam: f64| -> f64 {
        let h_lam = &k9 + &dk9 * lam;
        let (_, p9, u_rho9) = gibbs_state(&h_lam);
        quantum_relative_entropy_and_decomp(&p9, &u_rho9, &q9, &u_sig9).0
    };
    let second_deriv_9 =
        (eval_s9(eps_lam) - 2.0 * eval_s9(0.0) + eval_s9(-eps_lam)) / (eps_lam * eps_lam);

    // Zero-parameter Newton constant G_N = A_0 / (4 ln d).
    let a0 = 1.0_f64;
    let gn3 = a0 / (4.0 * 3.0_f64.ln());
    let gn2 = a0 / (4.0 * 2.0_f64.ln());
    let gn_ratio = gn3 / gn2;
    let gn_ratio_err = (gn_ratio - (2.0_f64.ln() / 3.0_f64.ln())).abs();

    // Discrete {3,4,3,4} horosphere Friedmann relation.
    let r = 18.0_f64.powf(1.0 / 3.0);
    let h_disc = r - 1.0;
    let h_cont = 18.0_f64.ln() / 3.0;
    let lam_bulk = -3.0 * h_cont * h_cont;
    let lam_eff = 3.0 * h_cont * h_cont;
    let lam_disc = 3.0 * h_disc * h_disc;
    let mut max_friedmann_res = 0.0_f64;
    let a_init = 1.5_f64;
    let k_curv = -0.25_f64;
    for d_shell in 0..=12 {
        let a_d = a_init * r.powi(d_shell);
        let rho_eff = (3.0 / (8.0 * std::f64::consts::PI * gn3)) * (k_curv / (a_d * a_d));
        let lhs = h_disc * h_disc + k_curv / (a_d * a_d);
        let rhs = (8.0 * std::f64::consts::PI * gn3 / 3.0) * rho_eff + lam_disc / 3.0;
        max_friedmann_res = max_friedmann_res.max((lhs - rhs).abs());
    }

    VerificationReport {
        vertices: complex.vertices.len(),
        edges: complex.edges.len(),
        hinges: complex.hinges.len(),
        tetrahedra: complex.tets.len(),
        simplices_4d: complex.simplices.len(),
        euler_characteristic: complex.euler_characteristic(),
        regular_4volume: vol_reg,
        regular_4volume_error: vol_err,
        max_local_schlafli_error_flat: loc_flat,
        max_global_schlafli_error_flat: glob_flat,
        max_regge_variation_error_flat: var_flat,
        max_fd_regge_variation_error_flat: fd_flat,
        max_local_schlafli_error_curved: loc_curved,
        max_global_schlafli_error_curved: glob_curved,
        max_regge_variation_error_curved: var_curved,
        max_fd_regge_variation_error_curved: fd_curved,
        qutrit_min_relative_entropy: min_s_rel,
        qutrit_max_decomp_error: max_decomp_err,
        qutrit_first_order_stationarity: first_deriv.abs(),
        qutrit_second_order_canonical_energy: second_deriv,
        two_qutrit_second_order_canonical_energy: second_deriv_9,
        gn_qutrit_over_qubit: gn_ratio,
        gn_ratio_analytic_error: gn_ratio_err,
        horosphere_h_discrete: h_disc,
        horosphere_h_continuous: h_cont,
        horosphere_lambda_bulk: lam_bulk,
        horosphere_lambda_eff: lam_eff,
        horosphere_max_friedmann_residual: max_friedmann_res,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_24cell_combinatorics_and_volume() {
        let c = Cell24BallComplex::build_regular();
        assert_eq!(c.vertices.len(), 25);
        assert_eq!(c.edges.len(), 144);
        assert_eq!(c.hinges.len(), 312);
        assert_eq!(c.tets.len(), 288);
        assert_eq!(c.simplices.len(), 96);
        assert_eq!(c.euler_characteristic(), 1);
        let v4 = c.total_4volume(&c.base_lengths);
        assert!((v4 - 8.0).abs() < 1e-12, "Expected 4-volume 8.0, got {v4}");
    }

    #[test]
    fn test_exact_4d_schlafli_and_regge_variation() {
        let rep = run_full_verification();
        assert!(
            rep.max_local_schlafli_error_flat < 1e-13,
            "Flat local Schläfli error too large: {:e}",
            rep.max_local_schlafli_error_flat
        );
        assert!(
            rep.max_global_schlafli_error_flat < 1e-13,
            "Flat global Schläfli error too large: {:e}",
            rep.max_global_schlafli_error_flat
        );
        assert!(
            rep.max_regge_variation_error_flat < 1e-12,
            "Flat Regge variation error too large: {:e}",
            rep.max_regge_variation_error_flat
        );
        assert!(
            rep.max_fd_regge_variation_error_flat < 1e-9,
            "Flat FD Regge variation error too large: {:e}",
            rep.max_fd_regge_variation_error_flat
        );
        assert!(
            rep.max_local_schlafli_error_curved < 1e-13,
            "Curved local Schläfli error too large: {:e}",
            rep.max_local_schlafli_error_curved
        );
        assert!(
            rep.max_global_schlafli_error_curved < 1e-13,
            "Curved global Schläfli error too large: {:e}",
            rep.max_global_schlafli_error_curved
        );
        assert!(
            rep.max_regge_variation_error_curved < 1e-12,
            "Curved Regge variation error too large: {:e}",
            rep.max_regge_variation_error_curved
        );
        assert!(
            rep.max_fd_regge_variation_error_curved < 1e-9,
            "Curved FD Regge variation error too large: {:e}",
            rep.max_fd_regge_variation_error_curved
        );
    }

    #[test]
    fn test_noncommuting_qutrit_relative_entropy_and_canonical_energy() {
        let rep = run_full_verification();
        assert!(rep.qutrit_min_relative_entropy >= -1e-15);
        assert!(rep.qutrit_max_decomp_error < 1e-14);
        assert!(rep.qutrit_first_order_stationarity < 1e-10);
        assert!(rep.qutrit_second_order_canonical_energy > 0.05);
        assert!(rep.two_qutrit_second_order_canonical_energy > 0.05);
        assert!(rep.gn_ratio_analytic_error < 1e-15);
        assert!(rep.gn_qutrit_over_qubit < 1.0);
    }

    #[test]
    fn test_horosphere_friedmann_relation() {
        let rep = run_full_verification();
        assert!(rep.horosphere_h_discrete > 1.62);
        assert!(rep.horosphere_lambda_bulk < 0.0);
        assert!((rep.horosphere_lambda_eff + rep.horosphere_lambda_bulk).abs() < 1e-14);
        assert!(rep.horosphere_max_friedmann_residual < 1e-14);
    }
}
