//! Exact discrete Hodge-de Rham complex on the regular 24-cell boundary `∂C_{24} ≅ S^3`
//! and volume-preserving curved Regge deformations (`∂C_{24}(ε)` and `∂C_{24}(ε) × S^1`).

use std::collections::BTreeMap;
use std::f64::consts::PI;

use base::linalg::symmetric_eigen_sorted;
use nalgebra::DMatrix;
use serde::Serialize;

/// Exact integer `3 × 3` determinant.
fn det3_i64(m: [[i64; 3]; 3]) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

/// Exact integer `4 × 4` determinant used to orient octahedral boundary faces on the 24-cell.
fn det4_i64(m: [[i64; 4]; 4]) -> i64 {
    let mut total = 0_i64;
    for col in 0..4 {
        let mut sub = [[0_i64; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for c in 0..4 {
                if c != col {
                    sub[r - 1][sc] = m[r][c];
                    sc += 1;
                }
            }
        }
        let minor = det3_i64(sub);
        let sign = if col % 2 == 0 { 1 } else { -1 };
        total += sign * m[0][col] * minor;
    }
    total
}

/// Canonical `24` integer `D_4` vertices `(±1, ±1, 0, 0)` matching `Work.Base.D4.root24`.
pub fn d4_vertices_24() -> Vec<[i64; 4]> {
    let mut verts = Vec::with_capacity(24);
    for a in 0..4 {
        for b in (a + 1)..4 {
            for &sa in &[1_i64, -1_i64] {
                for &sb in &[1_i64, -1_i64] {
                    let mut v = [0_i64; 4];
                    v[a] = sa;
                    v[b] = sb;
                    verts.push(v);
                }
            }
        }
    }
    verts
}

#[inline]
pub fn dot4_i64(u: [i64; 4], v: [i64; 4]) -> i64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

#[inline]
fn dot4(u: [f64; 4], v: [f64; 4]) -> f64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

#[inline]
fn sub4(u: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    [u[0] - v[0], u[1] - v[1], u[2] - v[2], u[3] - v[3]]
}

#[inline]
fn add4(u: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    [u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3]]
}

#[inline]
fn scale4(u: [f64; 4], s: f64) -> [f64; 4] {
    [u[0] * s, u[1] * s, u[2] * s, u[3] * s]
}

#[inline]
fn norm4(u: [f64; 4]) -> f64 {
    dot4(u, u).sqrt()
}

/// Exact area of a triangle in `ℝ^4` with vertices `(a, b, c)`.
fn triangle_area_4d(a: [f64; 4], b: [f64; 4], c: [f64; 4]) -> f64 {
    let u = sub4(b, a);
    let v = sub4(c, a);
    let uu = dot4(u, u);
    let vv = dot4(v, v);
    let uv = dot4(u, v);
    0.5 * (uu * vv - uv * uv).max(0.0).sqrt()
}

/// Exact 3D volume of a tetrahedron `(a, b, c, d)` embedded in `ℝ^4` via the `3 × 3` Gram determinant.
fn tetra_volume_4d(a: [f64; 4], b: [f64; 4], c: [f64; 4], d: [f64; 4]) -> f64 {
    let e = [sub4(b, a), sub4(c, a), sub4(d, a)];
    let g00 = dot4(e[0], e[0]);
    let g01 = dot4(e[0], e[1]);
    let g02 = dot4(e[0], e[2]);
    let g11 = dot4(e[1], e[1]);
    let g12 = dot4(e[1], e[2]);
    let g22 = dot4(e[2], e[2]);
    let det = g00 * (g11 * g22 - g12 * g12)
        - g01 * (g01 * g22 - g12 * g02)
        + g02 * (g01 * g12 - g11 * g02);
    det.max(0.0).sqrt() / 6.0
}

/// An octahedral 3-cell facet of the regular 24-cell.
#[derive(Clone, Debug)]
pub struct OctahedralCell {
    pub normal: [i64; 4],
    pub rhs: i64,
    pub vertices: [usize; 6],
    pub oriented_faces: [(usize, i64); 8],
    pub edges: [usize; 12],
}

/// Complete cellular complex of `∂C_{24} ≅ S^3` with exact integer coboundary matrices.
#[derive(Clone, Debug)]
pub struct Cell24Complex {
    pub vertices: Vec<[i64; 4]>,
    pub edges: Vec<[usize; 2]>,
    pub faces: Vec<[usize; 3]>,
    pub cells: Vec<OctahedralCell>,
    pub edge_to_cells: Vec<Vec<usize>>,
    pub face_to_cells: Vec<[usize; 2]>,
    pub d0: DMatrix<f64>,
    pub d1: DMatrix<f64>,
    pub d2: DMatrix<f64>,
    pub d0_int: Vec<Vec<i64>>,
    pub d1_int: Vec<Vec<i64>>,
    pub d2_int: Vec<Vec<i64>>,
}

impl Cell24Complex {
    pub fn build() -> Self {
        let vertices = d4_vertices_24();
        assert_eq!(vertices.len(), 24);

        let mut edges = Vec::with_capacity(96);
        let mut edge_index = BTreeMap::new();
        for i in 0..24 {
            for j in (i + 1)..24 {
                if dot4_i64(vertices[i], vertices[j]) == 1 {
                    let idx = edges.len();
                    edges.push([i, j]);
                    edge_index.insert((i, j), idx);
                }
            }
        }
        assert_eq!(edges.len(), 96);

        let mut faces = Vec::with_capacity(96);
        let mut face_index = BTreeMap::new();
        for i in 0..24 {
            for j in (i + 1)..24 {
                if dot4_i64(vertices[i], vertices[j]) != 1 {
                    continue;
                }
                for k in (j + 1)..24 {
                    if dot4_i64(vertices[i], vertices[k]) == 1
                        && dot4_i64(vertices[j], vertices[k]) == 1
                    {
                        let idx = faces.len();
                        faces.push([i, j, k]);
                        face_index.insert((i, j, k), idx);
                    }
                }
            }
        }
        assert_eq!(faces.len(), 96);

        let mut hyperplanes: Vec<([i64; 4], i64)> = Vec::with_capacity(24);
        for axis in 0..4 {
            for &sign in &[1_i64, -1_i64] {
                let mut normal = [0_i64; 4];
                normal[axis] = sign;
                hyperplanes.push((normal, 1));
            }
        }
        for &s0 in &[1_i64, -1_i64] {
            for &s1 in &[1_i64, -1_i64] {
                for &s2 in &[1_i64, -1_i64] {
                    for &s3 in &[1_i64, -1_i64] {
                        hyperplanes.push(([s0, s1, s2, s3], 2));
                    }
                }
            }
        }

        let mut cells = Vec::with_capacity(24);
        let mut edge_to_cells = vec![Vec::new(); 96];
        let mut face_to_cells_vec = vec![Vec::new(); 96];

        for (c_idx, (normal, rhs)) in hyperplanes.into_iter().enumerate() {
            let mut c_verts = Vec::with_capacity(6);
            for (v_idx, &v) in vertices.iter().enumerate() {
                if dot4_i64(normal, v) == rhs {
                    c_verts.push(v_idx);
                }
            }
            assert_eq!(c_verts.len(), 6);
            let mut verts_arr = [0_usize; 6];
            verts_arr.copy_from_slice(&c_verts);

            let mut c_edges = Vec::with_capacity(12);
            for a in 0..6 {
                for b in (a + 1)..6 {
                    if let Some(&e_idx) = edge_index.get(&(verts_arr[a], verts_arr[b])) {
                        c_edges.push(e_idx);
                        edge_to_cells[e_idx].push(c_idx);
                    }
                }
            }
            assert_eq!(c_edges.len(), 12);
            let mut edges_arr = [0_usize; 12];
            edges_arr.copy_from_slice(&c_edges);

            let mut oriented = Vec::with_capacity(8);
            for a in 0..6 {
                for b in (a + 1)..6 {
                    for c in (b + 1)..6 {
                        let key = (verts_arr[a], verts_arr[b], verts_arr[c]);
                        if let Some(&f_idx) = face_index.get(&key) {
                            let det = det4_i64([
                                normal,
                                vertices[key.0],
                                vertices[key.1],
                                vertices[key.2],
                            ]);
                            assert_ne!(det, 0);
                            let sign = if det > 0 { 1 } else { -1 };
                            oriented.push((f_idx, sign));
                            face_to_cells_vec[f_idx].push(c_idx);
                        }
                    }
                }
            }
            assert_eq!(oriented.len(), 8);
            let mut faces_arr = [(0_usize, 0_i64); 8];
            faces_arr.copy_from_slice(&oriented);

            cells.push(OctahedralCell {
                normal,
                rhs,
                vertices: verts_arr,
                oriented_faces: faces_arr,
                edges: edges_arr,
            });
        }

        for ec in &edge_to_cells {
            assert_eq!(ec.len(), 3, "every edge of the 24-cell meets 3 octahedra");
        }
        let mut face_to_cells = Vec::with_capacity(96);
        for fc in &face_to_cells_vec {
            assert_eq!(fc.len(), 2, "every triangular face separates 2 octahedra");
            face_to_cells.push([fc[0], fc[1]]);
        }

        // Coboundary d0 (96 x 24)
        let mut d0_int = vec![vec![0_i64; 24]; 96];
        let mut d0 = DMatrix::<f64>::zeros(96, 24);
        for (e_idx, &[i, j]) in edges.iter().enumerate() {
            d0_int[e_idx][i] = -1;
            d0_int[e_idx][j] = 1;
            d0[(e_idx, i)] = -1.0;
            d0[(e_idx, j)] = 1.0;
        }

        // Coboundary d1 (96 x 96)
        let mut d1_int = vec![vec![0_i64; 96]; 96];
        let mut d1 = DMatrix::<f64>::zeros(96, 96);
        for (f_idx, &[i, j, k]) in faces.iter().enumerate() {
            let e_ij = edge_index[&(i, j)];
            let e_ik = edge_index[&(i, k)];
            let e_jk = edge_index[&(j, k)];
            d1_int[f_idx][e_ij] = 1;
            d1_int[f_idx][e_ik] = -1;
            d1_int[f_idx][e_jk] = 1;
            d1[(f_idx, e_ij)] = 1.0;
            d1[(f_idx, e_ik)] = -1.0;
            d1[(f_idx, e_jk)] = 1.0;
        }

        // Coboundary d2 (24 x 96)
        let mut d2_int = vec![vec![0_i64; 96]; 24];
        let mut d2 = DMatrix::<f64>::zeros(24, 96);
        for (c_idx, cell) in cells.iter().enumerate() {
            for &(f_idx, sign) in &cell.oriented_faces {
                d2_int[c_idx][f_idx] = sign;
                d2[(c_idx, f_idx)] = sign as f64;
            }
        }

        Self {
            vertices,
            edges,
            faces,
            cells,
            edge_to_cells,
            face_to_cells,
            d0,
            d1,
            d2,
            d0_int,
            d1_int,
            d2_int,
        }
    }

    /// Exact integer nilpotency check `d1 * d0 = 0` and `d2 * d1 = 0`.
    pub fn verify_integer_nilpotency(&self) -> (usize, usize) {
        let mut d1d0_nz = 0;
        for f in 0..96 {
            for v in 0..24 {
                let s: i64 = (0..96).map(|e| self.d1_int[f][e] * self.d0_int[e][v]).sum();
                if s != 0 {
                    d1d0_nz += 1;
                }
            }
        }
        let mut d2d1_nz = 0;
        for c in 0..24 {
            for e in 0..96 {
                let s: i64 = (0..96).map(|f| self.d2_int[c][f] * self.d1_int[f][e]).sum();
                if s != 0 {
                    d2d1_nz += 1;
                }
            }
        }
        (d1d0_nz, d2d1_nz)
    }
}

/// Geometric state of the volume-normalized curved 24-cell `∂C_{24}(ε)` under
/// `T_ε = diag(e^ε, e^ε, e^{-ε}, e^{-ε})` rescaled to fixed total 3-volume `Vol_3 = 32`.
#[derive(Clone, Debug)]
pub struct CurvedCell24Geometry {
    pub epsilon: f64,
    pub scale_factor: f64,
    pub positions: Vec<[f64; 4]>,
    pub edge_lengths: Vec<f64>,
    pub face_areas: Vec<f64>,
    pub cell_volumes: Vec<f64>,
    pub total_volume_3d: f64,
    pub edge_deficits: Vec<f64>,
    pub total_regge_scalar_curvature: f64,
    pub mean_scalar_curvature: f64,
    pub vertex_scalar_curvature: Vec<f64>,
    pub star0: Vec<f64>,
    pub star1: Vec<f64>,
    pub star2: Vec<f64>,
    pub star3: Vec<f64>,
}

impl CurvedCell24Geometry {
    /// Constructs the exact affine-deformed, constant-volume (`Vol_3 = 32`) Regge geometry and
    /// strictly positive barycentric Hodge stars `★_0, ★_1, ★_2, ★_3` at parameter `epsilon`.
    pub fn build(complex: &Cell24Complex, epsilon: f64) -> Self {
        let ep = epsilon.exp();
        let em = (-epsilon).exp();
        let raw_pos: Vec<[f64; 4]> = complex
            .vertices
            .iter()
            .map(|v| [ep * v[0] as f64, ep * v[1] as f64, em * v[2] as f64, em * v[3] as f64])
            .collect();

        // Compute raw total 3-volume first so we rescale to exact fixed Vol_3 = 32.0.
        let raw_cell_vols = compute_octahedral_volumes(complex, &raw_pos);
        let raw_vol_sum: f64 = raw_cell_vols.iter().sum();
        let target_vol = 32.0_f64;
        let scale_factor = (target_vol / raw_vol_sum).cbrt();

        let positions: Vec<[f64; 4]> = raw_pos.iter().map(|&p| scale4(p, scale_factor)).collect();
        let edge_lengths: Vec<f64> = complex
            .edges
            .iter()
            .map(|&[i, j]| norm4(sub4(positions[j], positions[i])))
            .collect();
        let face_areas: Vec<f64> = complex
            .faces
            .iter()
            .map(|&[i, j, k]| triangle_area_4d(positions[i], positions[j], positions[k]))
            .collect();

        // Exact barycentric centers
        let edge_midpoints: Vec<[f64; 4]> = complex
            .edges
            .iter()
            .map(|&[i, j]| scale4(add4(positions[i], positions[j]), 0.5))
            .collect();
        let face_barycenters: Vec<[f64; 4]> = complex
            .faces
            .iter()
            .map(|&[i, j, k]| {
                scale4(add4(add4(positions[i], positions[j]), positions[k]), 1.0 / 3.0)
            })
            .collect();
        let cell_barycenters: Vec<[f64; 4]> = complex
            .cells
            .iter()
            .map(|c| {
                let mut acc = [0.0; 4];
                for &v in &c.vertices {
                    acc = add4(acc, positions[v]);
                }
                scale4(acc, 1.0 / 6.0)
            })
            .collect();

        // Exact barycentric tetrahedral subdivision of all 24 octahedral cells -> cell volumes,
        // dual vertex volumes |★v|, and dual edge areas |★e|.
        let mut cell_volumes = vec![0.0_f64; 24];
        let mut dual_v_vols = vec![0.0_f64; 24];
        let mut dual_e_areas = vec![0.0_f64; 96];

        // Map (v_a, v_b) -> edge index
        let mut edge_lookup = BTreeMap::new();
        for (e_idx, &[a, b]) in complex.edges.iter().enumerate() {
            edge_lookup.insert((a, b), e_idx);
        }

        for (c_idx, cell) in complex.cells.iter().enumerate() {
            let bc = cell_barycenters[c_idx];
            let mut c_vol = 0.0_f64;
            for &(f_idx, _) in &cell.oriented_faces {
                let bf = face_barycenters[f_idx];
                let [v0, v1, v2] = complex.faces[f_idx];
                let pairs = [(v0, v1), (v0, v2), (v1, v2)];
                for &(a, b) in &pairs {
                    let e_idx = edge_lookup[&(a, b)];
                    let me = edge_midpoints[e_idx];
                    // Two barycentric tetrahedra per (cell, face, edge): (bc, bf, me, a) and (bc, bf, me, b)
                    let va = tetra_volume_4d(bc, bf, me, positions[a]);
                    let vb = tetra_volume_4d(bc, bf, me, positions[b]);
                    c_vol += va + vb;
                    dual_v_vols[a] += va;
                    dual_v_vols[b] += vb;
                    // Dual 2-cell area contribution for edge e inside cell c across face f
                    dual_e_areas[e_idx] += triangle_area_4d(bc, bf, me);
                }
            }
            cell_volumes[c_idx] = c_vol;
        }
        let total_volume_3d: f64 = cell_volumes.iter().sum();

        // Dual 1-cell lengths |★f| = ||bc_0 - bf|| + ||bc_1 - bf||
        let mut dual_f_lengths = vec![0.0_f64; 96];
        for (f_idx, &[c0, c1]) in complex.face_to_cells.iter().enumerate() {
            let bf = face_barycenters[f_idx];
            dual_f_lengths[f_idx] =
                norm4(sub4(cell_barycenters[c0], bf)) + norm4(sub4(cell_barycenters[c1], bf));
        }

        let star0 = dual_v_vols;
        let star1: Vec<f64> = (0..96).map(|e| dual_e_areas[e] / edge_lengths[e]).collect();
        let star2: Vec<f64> = (0..96).map(|f| dual_f_lengths[f] / face_areas[f]).collect();
        let star3: Vec<f64> = (0..24).map(|c| 1.0 / cell_volumes[c]).collect();

        // Exact dihedral angles θ_{e, c}(ε) inside each affine-deformed octahedron c:
        // Within cell c, edge e is shared by exactly 2 triangular faces f1, f2 of c.
        // Project the third vertex vector of f1 and f2 orthogonal to edge direction u_e;
        // the angle between these two in-cell transverse vectors IS the exact dihedral angle θ_{e, c}!
        let mut edge_angle_sums = vec![0.0_f64; 96];
        for cell in &complex.cells {
            for &e_idx in &cell.edges {
                let [va, vb] = complex.edges[e_idx];
                let pa = positions[va];
                let pb = positions[vb];
                let u_edge = scale4(sub4(pb, pa), 1.0 / edge_lengths[e_idx]);
                let mut transverse = Vec::with_capacity(2);
                for &(f_idx, _) in &cell.oriented_faces {
                    let fverts = complex.faces[f_idx];
                    if fverts.contains(&va) && fverts.contains(&vb) {
                        let vc = fverts
                            .into_iter()
                            .find(|&v| v != va && v != vb)
                            .expect("third face vertex");
                        let w = sub4(positions[vc], pa);
                        let proj = dot4(w, u_edge);
                        let perp = sub4(w, scale4(u_edge, proj));
                        let n_perp = norm4(perp);
                        transverse.push(scale4(perp, 1.0 / n_perp));
                    }
                }
                assert_eq!(transverse.len(), 2, "edge in octahedron shares 2 faces");
                let cos_theta = dot4(transverse[0], transverse[1]).clamp(-1.0, 1.0);
                edge_angle_sums[e_idx] += cos_theta.acos();
            }
        }

        let edge_deficits: Vec<f64> = edge_angle_sums.iter().map(|&s| 2.0 * PI - s).collect();
        // Integrated Regge scalar curvature ∫ R dV = 2 ∑_e ℓ_e ε_e
        let total_regge_scalar_curvature: f64 = (0..96)
            .map(|e| 2.0 * edge_lengths[e] * edge_deficits[e])
            .sum();
        let mean_scalar_curvature = total_regge_scalar_curvature / total_volume_3d;

        // Exact local vertex scalar curvature R_v such that ∑_v |★v| R_v = 2 ∑_e ℓ_e ε_e
        let mut vertex_curv_integral = vec![0.0_f64; 24];
        for (e_idx, &[a, b]) in complex.edges.iter().enumerate() {
            let contrib = edge_lengths[e_idx] * edge_deficits[e_idx];
            vertex_curv_integral[a] += contrib;
            vertex_curv_integral[b] += contrib;
        }
        let vertex_scalar_curvature: Vec<f64> = (0..24)
            .map(|v| vertex_curv_integral[v] / star0[v])
            .collect();

        Self {
            epsilon,
            scale_factor,
            positions,
            edge_lengths,
            face_areas,
            cell_volumes,
            total_volume_3d,
            edge_deficits,
            total_regge_scalar_curvature,
            mean_scalar_curvature,
            vertex_scalar_curvature,
            star0,
            star1,
            star2,
            star3,
        }
    }
}

fn compute_octahedral_volumes(complex: &Cell24Complex, positions: &[[f64; 4]]) -> Vec<f64> {
    let mut vols = vec![0.0_f64; 24];
    for (c_idx, cell) in complex.cells.iter().enumerate() {
        let mut bc = [0.0; 4];
        for &v in &cell.vertices {
            bc = add4(bc, positions[v]);
        }
        bc = scale4(bc, 1.0 / 6.0);
        let mut c_vol = 0.0_f64;
        for &(f_idx, _) in &cell.oriented_faces {
            let [v0, v1, v2] = complex.faces[f_idx];
            let bf = scale4(add4(add4(positions[v0], positions[v1]), positions[v2]), 1.0 / 3.0);
            for &(a, b) in &[(v0, v1), (v0, v2), (v1, v2)] {
                let me = scale4(add4(positions[a], positions[b]), 0.5);
                c_vol += tetra_volume_4d(bc, bf, me, positions[a])
                    + tetra_volume_4d(bc, bf, me, positions[b]);
            }
        }
        vols[c_idx] = c_vol;
    }
    vols
}

/// Symmetrized coboundary `A_p = ★_{p+1}^{1/2} d_p ★_p^{-1/2}`.
pub fn weighted_coboundary(d: &DMatrix<f64>, star_dom: &[f64], star_cod: &[f64]) -> DMatrix<f64> {
    let m = d.nrows();
    let n = d.ncols();
    assert_eq!(n, star_dom.len());
    assert_eq!(m, star_cod.len());
    let mut out = DMatrix::<f64>::zeros(m, n);
    for r in 0..m {
        let sc = star_cod[r].sqrt();
        for c in 0..n {
            let v = d[(r, c)];
            if v != 0.0 {
                out[(r, c)] = sc * v / star_dom[c].sqrt();
            }
        }
    }
    out
}

/// Sorted eigenvalues of a symmetric matrix `m`.
pub fn sym_eigs(m: &DMatrix<f64>) -> Vec<f64> {
    let n = m.nrows();
    assert_eq!(n, m.ncols());
    let mut row_major = Vec::with_capacity(n * n);
    for r in 0..n {
        for c in 0..n {
            row_major.push(0.5 * (m[(r, c)] + m[(c, r)]));
        }
    }
    let (vals, _) = symmetric_eigen_sorted(n, &row_major);
    vals
}

/// Heat trace `∑_k exp(-t * λ_k)`.
pub fn heat_trace(eigs: &[f64], t: f64) -> f64 {
    eigs.iter().map(|&lam| (-t * lam).exp()).sum()
}

/// Full Hodge spectrum bundle `(Δ_0, Δ_1, Δ_1^{exact}, Δ_1^{coexact}, Δ_2, Δ_3)` for a given set of
/// positive Hodge stars `(★_0, ★_1, ★_2, ★_3)`.
#[derive(Clone, Debug)]
pub struct HodgeSpectraBundle {
    pub eig_delta0: Vec<f64>,
    pub eig_delta1: Vec<f64>,
    pub eig_delta1_exact: Vec<f64>,
    pub eig_delta1_coexact: Vec<f64>,
    pub eig_delta2: Vec<f64>,
    pub eig_delta3: Vec<f64>,
    pub s0_matrix: DMatrix<f64>,
}

pub fn compute_hodge_spectra(
    complex: &Cell24Complex,
    star0: &[f64],
    star1: &[f64],
    star2: &[f64],
    star3: &[f64],
) -> HodgeSpectraBundle {
    let a0 = weighted_coboundary(&complex.d0, star0, star1);
    let a1 = weighted_coboundary(&complex.d1, star1, star2);
    let a2 = weighted_coboundary(&complex.d2, star2, star3);

    let s0 = a0.transpose() * &a0;
    let s1_exact = &a0 * a0.transpose();
    let s1_coexact = a1.transpose() * &a1;
    let s1 = &s1_exact + &s1_coexact;
    let s2 = &a1 * a1.transpose() + a2.transpose() * &a2;
    let s3 = &a2 * a2.transpose();

    HodgeSpectraBundle {
        eig_delta0: sym_eigs(&s0),
        eig_delta1: sym_eigs(&s1),
        eig_delta1_exact: sym_eigs(&s1_exact),
        eig_delta1_coexact: sym_eigs(&s1_coexact),
        eig_delta2: sym_eigs(&s2),
        eig_delta3: sym_eigs(&s3),
        s0_matrix: s0,
    }
}

/// Groups sorted eigenvalues into `(value, multiplicity)` buckets within tolerance `1e-9`.
pub fn bucket_spectrum(eigs: &[f64]) -> Vec<EigenBucket> {
    let mut out: Vec<EigenBucket> = Vec::new();
    for &v in eigs {
        let clean = if v.abs() < 1e-11 { 0.0 } else { v };
        if let Some(last) = out.last_mut() {
            if (clean - last.eigenvalue).abs() < 1e-8 {
                last.multiplicity += 1;
                continue;
            }
        }
        out.push(EigenBucket {
            eigenvalue: clean,
            multiplicity: 1,
        });
    }
    out
}

#[derive(Debug, Clone, Serialize)]
pub struct EigenBucket {
    pub eigenvalue: f64,
    pub multiplicity: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct BoseMesnerAuditReport {
    pub f_vector: [usize; 4],
    pub euler_characteristic: i64,
    pub shell_sizes: [usize; 5],
    pub d1_d0_nonzero_entries: usize,
    pub d2_d1_nonzero_entries: usize,
    pub trace_a1: i64,
    pub trace_a2: i64,
    pub trace_a3: i64,
    pub trace_a4: i64,
    pub minimal_poly_max_abs_entry: i64,
    pub laplacian_l0_spectrum: Vec<EigenBucket>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HodgeConventionReport {
    pub convention: String,
    pub star_values_at_zero: [f64; 4],
    pub star0_times_star3: f64,
    pub star1_times_star2: f64,
    pub betti_numbers: [usize; 4],
    pub poincare_duality_0_3_max_diff: f64,
    pub poincare_duality_1_2_max_diff: f64,
    pub exact_1form_vs_scalar_max_diff: f64,
    pub mckean_singer_max_abs_supertrace: f64,
    pub delta0_buckets: Vec<EigenBucket>,
    pub delta1_buckets: Vec<EigenBucket>,
    pub delta1_coexact_buckets: Vec<EigenBucket>,
    pub delta3_buckets: Vec<EigenBucket>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReggeDeformationRow {
    pub epsilon: f64,
    pub scale_factor: f64,
    pub total_volume_3d: f64,
    pub total_regge_scalar_curvature: f64,
    pub mean_scalar_curvature: f64,
    pub delta_mean_scalar_curvature: f64,
    pub min_hodge_star: f64,
    pub mckean_singer_max_abs_supertrace: f64,
    pub heat_trace_delta0_t025: f64,
    pub heat_trace_delta1_t025: f64,
    pub heat_trace_delta1_coexact_t025: f64,
    pub heat_trace_delta2_t025: f64,
    pub heat_trace_delta3_t025: f64,
    pub heat_trace_spinor_per_comp_t025: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HeatKernelCurvatureResponseRow {
    pub t: f64,
    pub scalar_k0_at_zero: f64,
    pub c1_disc_scalar_minimal: f64,
    pub c1_disc_scalar_conformal_sixth: f64,
    pub c1_disc_scalar_xi_slope: f64,
    pub xi_crit_discrete_zero_crossing: f64,
    pub c1_disc_hodge_1form_3d: f64,
    pub c1_disc_hodge_1form_coexact_3d: f64,
    pub c1_disc_hodge_2form_3d: f64,
    pub c1_disc_hodge_3form_3d: f64,
    pub c1_disc_lichnerowicz_spinor_per_comp: f64,
    pub c1_disc_4d_product_scalar: f64,
    pub c1_disc_4d_product_gauge_vector: f64,
    pub continuum_scalar_minimal_ref: f64,
    pub continuum_1form_3d_ref: f64,
    pub continuum_4d_gauge_vector_with_kabat_ref: f64,
    pub continuum_4d_gauge_vector_bulk_ref: f64,
    pub continuum_lichnerowicz_spinor_per_comp_ref: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HodgeComplexAuditReport {
    pub bose_mesner: BoseMesnerAuditReport,
    pub conventions: Vec<HodgeConventionReport>,
    pub regge_deformation_curve: Vec<ReggeDeformationRow>,
    pub regge_curvature_second_deriv_r_bar: f64,
    pub scalar_uv_trace_limit_t0: f64,
    pub scalar_xi_initial_slope_t0: f64,
    pub scalar_curvature_variance_ratio_r_prime_sq_over_r_d2: f64,
    pub heat_kernel_curvature_response: Vec<HeatKernelCurvatureResponseRow>,
    pub product_4d_s1_sites: usize,
    pub finite_size_honesty_note: String,
}

fn audit_bose_mesner(complex: &Cell24Complex) -> BoseMesnerAuditReport {
    let (d1d0_nz, d2d1_nz) = complex.verify_integer_nilpotency();
    // Build exact integer adjacency matrix A (24 x 24)
    let mut a = [[0_i64; 24]; 24];
    let mut shell_sizes = [0_usize; 5];
    for j in 0..24 {
        let dot = dot4_i64(complex.vertices[0], complex.vertices[j]);
        let s = (2 - dot) as usize;
        shell_sizes[s] += 1;
    }
    for i in 0..24 {
        for j in 0..24 {
            if dot4_i64(complex.vertices[i], complex.vertices[j]) == 1 {
                a[i][j] = 1;
            }
        }
    }
    let mul = |x: &[[i64; 24]; 24], y: &[[i64; 24]; 24]| -> [[i64; 24]; 24] {
        let mut out = [[0_i64; 24]; 24];
        for i in 0..24 {
            for k in 0..24 {
                if x[i][k] != 0 {
                    for j in 0..24 {
                        out[i][j] += x[i][k] * y[k][j];
                    }
                }
            }
        }
        out
    };
    let a2 = mul(&a, &a);
    let a3 = mul(&a2, &a);
    let a4 = mul(&a3, &a);
    let a5 = mul(&a4, &a);

    let trace = |m: &[[i64; 24]; 24]| -> i64 { (0..24).map(|i| m[i][i]).sum() };
    let mut min_poly_max = 0_i64;
    for i in 0..24 {
        for j in 0..24 {
            let val = a5[i][j] - 6 * a4[i][j] - 32 * a3[i][j] + 96 * a2[i][j] + 256 * a[i][j];
            min_poly_max = min_poly_max.max(val.abs());
        }
    }

    let l0 = complex.d0.transpose() * &complex.d0;
    let l0_eigs = sym_eigs(&l0);

    BoseMesnerAuditReport {
        f_vector: [24, 96, 96, 24],
        euler_characteristic: 24 - 96 + 96 - 24,
        shell_sizes,
        d1_d0_nonzero_entries: d1d0_nz,
        d2_d1_nonzero_entries: d2d1_nz,
        trace_a1: trace(&a),
        trace_a2: trace(&a2),
        trace_a3: trace(&a3),
        trace_a4: trace(&a4),
        minimal_poly_max_abs_entry: min_poly_max,
        laplacian_l0_spectrum: bucket_spectrum(&l0_eigs),
    }
}

fn audit_hodge_convention(
    complex: &Cell24Complex,
    name: &str,
    s0_val: f64,
    s1_val: f64,
    s2_val: f64,
    s3_val: f64,
) -> HodgeConventionReport {
    let star0 = vec![s0_val; 24];
    let star1 = vec![s1_val; 96];
    let star2 = vec![s2_val; 96];
    let star3 = vec![s3_val; 24];
    let spec = compute_hodge_spectra(complex, &star0, &star1, &star2, &star3);

    let count_zero = |v: &[f64]| v.iter().filter(|&&x| x.abs() < 1e-8).count();
    let betti = [
        count_zero(&spec.eig_delta0),
        count_zero(&spec.eig_delta1),
        count_zero(&spec.eig_delta2),
        count_zero(&spec.eig_delta3),
    ];

    let max_diff = |a: &[f64], b: &[f64]| -> f64 {
        a.iter()
            .zip(b.iter())
            .map(|(x, y)| (x - y).abs())
            .fold(0.0_f64, f64::max)
    };
    let pd_03 = max_diff(&spec.eig_delta0, &spec.eig_delta3);
    let pd_12 = max_diff(&spec.eig_delta1, &spec.eig_delta2);

    // Nonzero eigenvalues of Δ_1^{exact} (23 modes) vs nonzero eigenvalues of Δ_0 (23 modes)
    let exact_nz: Vec<f64> = spec
        .eig_delta1_exact
        .iter()
        .copied()
        .filter(|&x| x > 1e-8)
        .collect();
    let d0_nz: Vec<f64> = spec
        .eig_delta0
        .iter()
        .copied()
        .filter(|&x| x > 1e-8)
        .collect();
    assert_eq!(exact_nz.len(), 23);
    assert_eq!(d0_nz.len(), 23);
    let exact_vs_scalar = max_diff(&exact_nz, &d0_nz);

    let t_grid = [0.05, 0.1, 0.25, 0.5, 1.0, 2.0];
    let mut ms_max = 0.0_f64;
    for &t in &t_grid {
        let st = heat_trace(&spec.eig_delta0, t)
            - heat_trace(&spec.eig_delta1, t)
            + heat_trace(&spec.eig_delta2, t)
            - heat_trace(&spec.eig_delta3, t);
        ms_max = ms_max.max(st.abs());
    }

    HodgeConventionReport {
        convention: name.to_string(),
        star_values_at_zero: [s0_val, s1_val, s2_val, s3_val],
        star0_times_star3: s0_val * s3_val,
        star1_times_star2: s1_val * s2_val,
        betti_numbers: betti,
        poincare_duality_0_3_max_diff: pd_03,
        poincare_duality_1_2_max_diff: pd_12,
        exact_1form_vs_scalar_max_diff: exact_vs_scalar,
        mckean_singer_max_abs_supertrace: ms_max,
        delta0_buckets: bucket_spectrum(&spec.eig_delta0),
        delta1_buckets: bucket_spectrum(&spec.eig_delta1),
        delta1_coexact_buckets: bucket_spectrum(&spec.eig_delta1_coexact),
        delta3_buckets: bucket_spectrum(&spec.eig_delta3),
    }
}

/// Computes eigenvalues of `Δ_0(ε) + ξ diag(R_v(ε))` (symmetrized as `S_0(ε) + ξ diag(R_v(ε))`).
pub fn nonminimal_scalar_eigs(s0: &DMatrix<f64>, vertex_r: &[f64], xi: f64) -> Vec<f64> {
    let mut m = s0.clone();
    for i in 0..vertex_r.len() {
        m[(i, i)] += xi * vertex_r[i];
    }
    sym_eigs(&m)
}

/// Exact 1D discrete circle `S^1` Laplacian eigenvalues `4 sin^2(π k / N_t)` (`k = 0..N_t-1`).
fn circle_s1_eigs(n_t: usize) -> Vec<f64> {
    (0..n_t)
        .map(|k| {
            let s = (PI * k as f64 / n_t as f64).sin();
            4.0 * s * s
        })
        .collect()
}

/// Richardson-extrapolated second derivative `f''(0)` for an even function `f(ε)` from `f(0), f(h), f(2h)`:
/// `D(h) = 2 (f(h) - f(0)) / h^2 = f''(0) + (1/12) f''''(0) h^2 + O(h^4)`,
/// so `(4 D(h) - D(2h)) / 3 = f''(0) + O(h^4)`.
pub fn richardson_even_second_deriv(f0: f64, fh: f64, f2h: f64, h: f64) -> f64 {
    let dh = 2.0 * (fh - f0) / (h * h);
    let d2h = 2.0 * (f2h - f0) / (4.0 * h * h);
    (4.0 * dh - d2h) / 3.0
}

/// Runs the complete Pillar 1 audit on `∂C_{24}` and its curved Regge deformations.
pub fn run_hodge_audit() -> HodgeComplexAuditReport {
    let complex = Cell24Complex::build();
    let bose_mesner = audit_bose_mesner(&complex);

    // Spherical S^3 self-dual 24-cell Hodge stars (radius R = 1):
    // |e| = π/3, |f| = 3 arccos(1/3) - π, |c| = π^2 / 12
    let sph_e = PI / 3.0;
    let sph_f = 3.0 * (1.0_f64 / 3.0).acos() - PI;
    let sph_c = PI * PI / 12.0;

    let conventions = vec![
        audit_hodge_convention(&complex, "combinatorial_unit_stars", 1.0, 1.0, 1.0, 1.0),
        audit_hodge_convention(
            &complex,
            "spherical_s3_self_dual",
            sph_c,
            sph_f / sph_e,
            sph_e / sph_f,
            1.0 / sph_c,
        ),
        audit_hodge_convention(
            &complex,
            "piecewise_euclidean_barycentric",
            4.0 / 3.0,
            0.5,
            4.0 / 3.0,
            0.75,
        ),
    ];

    let eps_grid = [0.0, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12];
    let geoms: Vec<CurvedCell24Geometry> = eps_grid
        .iter()
        .map(|&eps| CurvedCell24Geometry::build(&complex, eps))
        .collect();
    let specs: Vec<HodgeSpectraBundle> = geoms
        .iter()
        .map(|g| compute_hodge_spectra(&complex, &g.star0, &g.star1, &g.star2, &g.star3))
        .collect();

    let r0 = geoms[0].mean_scalar_curvature;
    let t_ms = [0.05, 0.25, 0.5, 1.0];
    let mut regge_curve = Vec::with_capacity(eps_grid.len());

    for (idx, g) in geoms.iter().enumerate() {
        let sp = &specs[idx];
        let min_star = g
            .star0
            .iter()
            .chain(g.star1.iter())
            .chain(g.star2.iter())
            .chain(g.star3.iter())
            .copied()
            .fold(f64::INFINITY, f64::min);
        let mut ms_max = 0.0_f64;
        for &t in &t_ms {
            let st = heat_trace(&sp.eig_delta0, t)
                - heat_trace(&sp.eig_delta1, t)
                + heat_trace(&sp.eig_delta2, t)
                - heat_trace(&sp.eig_delta3, t);
            ms_max = ms_max.max(st.abs());
        }
        // Scalar Lichnerowicz-shifted proxy Δ_0 + (1/4) R_v matching per-component continuum α_1 = -1/12 (no discrete spin connection)
        let spinor_eigs = nonminimal_scalar_eigs(&sp.s0_matrix, &g.vertex_scalar_curvature, 0.25);
        regge_curve.push(ReggeDeformationRow {
            epsilon: g.epsilon,
            scale_factor: g.scale_factor,
            total_volume_3d: g.total_volume_3d,
            total_regge_scalar_curvature: g.total_regge_scalar_curvature,
            mean_scalar_curvature: g.mean_scalar_curvature,
            delta_mean_scalar_curvature: g.mean_scalar_curvature - r0,
            min_hodge_star: min_star,
            mckean_singer_max_abs_supertrace: ms_max,
            heat_trace_delta0_t025: heat_trace(&sp.eig_delta0, 0.25),
            heat_trace_delta1_t025: heat_trace(&sp.eig_delta1, 0.25),
            heat_trace_delta1_coexact_t025: heat_trace(&sp.eig_delta1_coexact, 0.25),
            heat_trace_delta2_t025: heat_trace(&sp.eig_delta2, 0.25),
            heat_trace_delta3_t025: heat_trace(&sp.eig_delta3, 0.25),
            heat_trace_spinor_per_comp_t025: heat_trace(&spinor_eigs, 0.25),
        });
    }

    // Exact Richardson second derivative R̄''(0) from ε = 0, 0.02, 0.04
    let r_d2 = richardson_even_second_deriv(
        geoms[0].mean_scalar_curvature,
        geoms[1].mean_scalar_curvature,
        geoms[2].mean_scalar_curvature,
        0.02,
    );

    // Exact t -> 0+ ultraviolet trace limit: -(1/24) Tr(Δ_0)''(0) / R̄''(0)
    let tr_d0 = |idx: usize| -> f64 { specs[idx].eig_delta0.iter().sum() };
    let tr_d0_d2 = richardson_even_second_deriv(tr_d0(0), tr_d0(1), tr_d0(2), 0.02);
    let scalar_uv_trace_limit_t0 = -(tr_d0_d2 / 24.0) / r_d2;

    // Exact t -> 0+ initial xi-slope -(1/24) (∑_v R_v)''(0) / R̄''(0) and Var(R_v') / R̄''(0):
    // Note R_v(ε) = R_0 + R_v' ε + (1/2) R_v'' ε^2 + O(ε^3), where R_v(-ε) is obtained from a negative step.
    let g_neg1 = CurvedCell24Geometry::build(&complex, -0.02);
    let g_neg2 = CurvedCell24Geometry::build(&complex, -0.04);
    let sum_rv = |g: &CurvedCell24Geometry| -> f64 { g.vertex_scalar_curvature.iter().sum() };
    let sum_rv_d2 = richardson_even_second_deriv(sum_rv(&geoms[0]), sum_rv(&geoms[1]), sum_rv(&geoms[2]), 0.02);
    let scalar_xi_initial_slope_t0 = -(sum_rv_d2 / 24.0) / r_d2;
    // Richardson first derivative R_v'(0) = (4 D_1(h) - D_1(2h)) / 3 with D_1(h) = (f(h) - f(-h)) / (2 h)
    let var_rv_prime: f64 = (0..24)
        .map(|v| {
            let d1_h = (geoms[1].vertex_scalar_curvature[v] - g_neg1.vertex_scalar_curvature[v]) / 0.04;
            let d1_2h = (geoms[2].vertex_scalar_curvature[v] - g_neg2.vertex_scalar_curvature[v]) / 0.08;
            let rp = (4.0 * d1_h - d1_2h) / 3.0;
            rp * rp
        })
        .sum::<f64>()
        / 24.0;
    let scalar_curvature_variance_ratio = var_rv_prime / r_d2;

    // Precompute nonminimal scalar & scalar Lichnerowicz-shifted proxy (ξ = 1/4) spectra at ε = 0, 0.02, 0.04
    let s_xi_sixth: Vec<Vec<f64>> = (0..3)
        .map(|i| nonminimal_scalar_eigs(&specs[i].s0_matrix, &geoms[i].vertex_scalar_curvature, 1.0 / 6.0))
        .collect();
    let s_xi_quarter: Vec<Vec<f64>> = (0..3)
        .map(|i| nonminimal_scalar_eigs(&specs[i].s0_matrix, &geoms[i].vertex_scalar_curvature, 0.25))
        .collect();
    let s_xi_half: Vec<Vec<f64>> = (0..3)
        .map(|i| nonminimal_scalar_eigs(&specs[i].s0_matrix, &geoms[i].vertex_scalar_curvature, 0.5))
        .collect();

    let n_t_s1 = 16_usize;
    let s1_eigs = circle_s1_eigs(n_t_s1);

    let t_probe_grid = [0.05, 0.10, 0.20, 0.35, 0.50, 0.75, 1.00, 1.50];
    let mut response_rows = Vec::with_capacity(t_probe_grid.len());

    for &t in &t_probe_grid {
        let k0_0 = heat_trace(&specs[0].eig_delta0, t);
        let k_s1 = heat_trace(&s1_eigs, t);
        let k0_4d_0 = k0_0 * k_s1;

        let extract_c1 = |f0: f64, f1: f64, f2: f64, denom_k: f64| -> f64 {
            let d2 = richardson_even_second_deriv(f0, f1, f2, 0.02);
            (d2 / r_d2) / (t * denom_k)
        };

        let c1_scalar_min = extract_c1(
            heat_trace(&specs[0].eig_delta0, t),
            heat_trace(&specs[1].eig_delta0, t),
            heat_trace(&specs[2].eig_delta0, t),
            k0_0,
        );
        let k_conf_0 = heat_trace(&s_xi_sixth[0], t);
        let c1_scalar_conf = extract_c1(
            k_conf_0,
            heat_trace(&s_xi_sixth[1], t),
            heat_trace(&s_xi_sixth[2], t),
            k_conf_0,
        );
        let k_half_0 = heat_trace(&s_xi_half[0], t);
        let c1_scalar_half = extract_c1(
            k_half_0,
            heat_trace(&s_xi_half[1], t),
            heat_trace(&s_xi_half[2], t),
            k_half_0,
        );
        let k_spinor_0 = heat_trace(&s_xi_quarter[0], t);
        let c1_spinor = extract_c1(
            k_spinor_0,
            heat_trace(&s_xi_quarter[1], t),
            heat_trace(&s_xi_quarter[2], t),
            k_spinor_0,
        );

        // Finite secant xi-slope (c1(1/2) - c1(0)) / 0.5 normalized per operator trace K_xi(t; 0).
        // Because R_v(eps) varies linearly at O(eps) on deformed vertices, c1(xi; t) is nonlinear
        // in xi: its t -> 0+ initial slope is -(1/24)(sum R_v)''/R_bar'' approx -1.4087 (41% steeper
        // than -1 via Cov(|*v|', R_v')), and the +t * xi^2 * Var(R_v') / R_bar'' term bends the
        // secant slope upward and reverses its sign for t >= 0.50:
        let xi_slope = (c1_scalar_half - c1_scalar_min) / 0.5;
        let xi_crit = if xi_slope.abs() > 1e-14 {
            -c1_scalar_min / xi_slope
        } else {
            f64::NAN
        };

        let c1_1form = extract_c1(
            heat_trace(&specs[0].eig_delta1, t),
            heat_trace(&specs[1].eig_delta1, t),
            heat_trace(&specs[2].eig_delta1, t),
            k0_0,
        );
        let c1_1form_coexact = extract_c1(
            heat_trace(&specs[0].eig_delta1_coexact, t),
            heat_trace(&specs[1].eig_delta1_coexact, t),
            heat_trace(&specs[2].eig_delta1_coexact, t),
            k0_0,
        );
        let c1_2form = extract_c1(
            heat_trace(&specs[0].eig_delta2, t),
            heat_trace(&specs[1].eig_delta2, t),
            heat_trace(&specs[2].eig_delta2, t),
            k0_0,
        );
        let c1_3form = extract_c1(
            heat_trace(&specs[0].eig_delta3, t),
            heat_trace(&specs[1].eig_delta3, t),
            heat_trace(&specs[2].eig_delta3, t),
            k0_0,
        );

        // 4D product ∂C_{24}(ε) × S^1:
        // K_0^{(4D)} = K_0^{(3D)} * K_0^{S^1}
        // K_1^{(4D)} = (K_1^{(3D)} + K_0^{(3D)}) * K_0^{S^1}
        // Physical gauge vector (with 2 Faddeev-Popov scalar ghosts):
        // K_{vec}^{(4D)} = K_1^{(4D)} - 2 K_0^{(4D)} = (K_1^{(3D)} - K_0^{(3D)}) * K_0^{S^1}
        let k_vec_4d = |i: usize| {
            (heat_trace(&specs[i].eig_delta1, t) - heat_trace(&specs[i].eig_delta0, t)) * k_s1
        };
        let c1_4d_scalar = extract_c1(
            heat_trace(&specs[0].eig_delta0, t) * k_s1,
            heat_trace(&specs[1].eig_delta0, t) * k_s1,
            heat_trace(&specs[2].eig_delta0, t) * k_s1,
            k0_4d_0,
        );
        let c1_4d_gauge_vec = extract_c1(k_vec_4d(0), k_vec_4d(1), k_vec_4d(2), k0_4d_0);

        response_rows.push(HeatKernelCurvatureResponseRow {
            t,
            scalar_k0_at_zero: k0_0,
            c1_disc_scalar_minimal: c1_scalar_min,
            c1_disc_scalar_conformal_sixth: c1_scalar_conf,
            c1_disc_scalar_xi_slope: xi_slope,
            xi_crit_discrete_zero_crossing: xi_crit,
            c1_disc_hodge_1form_3d: c1_1form,
            c1_disc_hodge_1form_coexact_3d: c1_1form_coexact,
            c1_disc_hodge_2form_3d: c1_2form,
            c1_disc_hodge_3form_3d: c1_3form,
            c1_disc_lichnerowicz_spinor_per_comp: c1_spinor,
            c1_disc_4d_product_scalar: c1_4d_scalar,
            c1_disc_4d_product_gauge_vector: c1_4d_gauge_vec,
            continuum_scalar_minimal_ref: 1.0 / 6.0,
            continuum_1form_3d_ref: -0.5,
            continuum_4d_gauge_vector_with_kabat_ref: -2.0 / 3.0,
            continuum_4d_gauge_vector_bulk_ref: 1.0 / 3.0,
            continuum_lichnerowicz_spinor_per_comp_ref: -1.0 / 12.0,
        });
    }

    HodgeComplexAuditReport {
        bose_mesner,
        conventions,
        regge_deformation_curve: regge_curve,
        regge_curvature_second_deriv_r_bar: r_d2,
        scalar_uv_trace_limit_t0,
        scalar_xi_initial_slope_t0,
        scalar_curvature_variance_ratio_r_prime_sq_over_r_d2: scalar_curvature_variance_ratio,
        heat_kernel_curvature_response: response_rows,
        product_4d_s1_sites: n_t_s1,
        finite_size_honesty_note: "A single 24-vertex polytope has O(1) curvature per simplex (mean R_bar ~ 4.68 at unit edge sqrt(2)), so there is no asymptotic scale separation a^2 << t << R^{-1}. Discrete coefficients c1_disc are reported verbatim without continuum rescaling. Exact McKean-Singer supertrace cancellation holds at every finite t and every curved Regge deformation, whereas the local xi R_v coupling response is nonlinear in xi, covariance-enhanced past -1 at small t (initial t -> 0+ slope -1.4087), and reverses its secant slope sign for t >= 0.50 via the +t xi^2 Var(R_v') / R_bar''(0) curvature-variance term.".to_string(),
    }
}
