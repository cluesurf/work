#![forbid(unsafe_code)]
#![deny(warnings)]

//! Discrete Regge 4-simplex calculus, exact 24-cell (`{3, 4, 3}`) cellular complex,
//! discrete exterior calculus (`DEC`) coboundary operators (`d0`, `d1`, `d2`),
//! circumcentric Hodge stars (`star0`, `star1`, `star2`), discrete Hodge Laplacian
//! spectrum, and 3+1D Gauss-Codazzi / Israel hypersurface junction identities.
//!
//! Pure standard-library Rust with zero external dependencies and zero randomness.

use std::collections::BTreeMap;
use std::f64::consts::PI;

/// Exact integer sparse-or-dense matrix over `i64` for DEC coboundary algebra.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntMatrix {
    pub rows: usize,
    pub cols: usize,
    pub entries: Vec<i64>,
}

impl IntMatrix {
    /// Creates an all-zero `rows x cols` integer matrix.
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            entries: vec![0; rows * cols],
        }
    }

    #[inline]
    pub fn get(&self, row: usize, col: usize) -> i64 {
        self.entries[row * self.cols + col]
    }

    #[inline]
    pub fn set(&mut self, row: usize, col: usize, value: i64) {
        self.entries[row * self.cols + col] = value;
    }

    /// Exact matrix product `self * rhs`.
    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.cols, rhs.rows, "matrix dimensions must align");
        let mut out = Self::zeros(self.rows, rhs.cols);
        for r in 0..self.rows {
            for k in 0..self.cols {
                let lhs_val = self.get(r, k);
                if lhs_val != 0 {
                    for c in 0..rhs.cols {
                        out.entries[r * rhs.cols + c] += lhs_val * rhs.get(k, c);
                    }
                }
            }
        }
        out
    }

    /// Counts all nonzero entries in the matrix.
    pub fn nonzero_count(&self) -> usize {
        self.entries.iter().filter(|&&v| v != 0).count()
    }

    /// Returns true iff every entry is identically zero.
    pub fn is_zero(&self) -> bool {
        self.nonzero_count() == 0
    }
}

/// Exact integer `4 x 4` determinant used to orient octahedral boundary faces on the 24-cell.
pub fn det4_i64(m: [[i64; 4]; 4]) -> i64 {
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

/// Exact integer `3 x 3` determinant.
pub fn det3_i64(m: [[i64; 3]; 3]) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

/// Exact `D_4` root-system vertices `(±1, ±1, 0, 0)` (all 24 vertices of the regular 24-cell).
pub fn d4_vertices() -> Vec<[i64; 4]> {
    let mut vertices = Vec::with_capacity(24);
    for a in 0..4 {
        for b in (a + 1)..4 {
            for &sa in &[1_i64, -1_i64] {
                for &sb in &[1_i64, -1_i64] {
                    let mut v = [0_i64; 4];
                    v[a] = sa;
                    v[b] = sb;
                    vertices.push(v);
                }
            }
        }
    }
    vertices
}

#[inline]
fn dot4_i64(u: [i64; 4], v: [i64; 4]) -> i64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

/// An octahedral 3-cell on the boundary of the regular 24-cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OctahedralCell {
    /// Outward integer normal vector to the supporting hyperplane `normal · x = rhs`.
    pub normal: [i64; 4],
    /// Hyperplane offset `rhs` (`1` for the 8 axial cells, `2` for the 16 diagonal cells).
    pub rhs: i64,
    /// Indices of the 6 vertices lying on this octahedral cell.
    pub vertices: [usize; 6],
    /// Oriented boundary triangles `(face_index, sign)` with `sign in {+1, -1}`.
    pub oriented_faces: [(usize, i64); 8],
}

/// Exact 24-cell boundary cellular complex `(V=24, E=96, F=96, C=24)` with DEC operators.
#[derive(Clone, Debug)]
pub struct Cell24Complex {
    pub vertices: Vec<[i64; 4]>,
    pub edges: Vec<[usize; 2]>,
    pub faces: Vec<[usize; 3]>,
    pub cells: Vec<OctahedralCell>,
    /// `d0 : C^0 -> C^1` (`96 x 24`)
    pub d0: IntMatrix,
    /// `d1 : C^1 -> C^2` (`96 x 96`)
    pub d1: IntMatrix,
    /// `d2 : C^2 -> C^3` (`24 x 96`)
    pub d2: IntMatrix,
}

impl Cell24Complex {
    /// Constructs the regular 24-cell boundary complex directly from the 24 `D_4` vertices.
    pub fn build() -> Self {
        let vertices = d4_vertices();
        assert_eq!(vertices.len(), 24);

        // Edges connect pairs (i < j) at minimal squared distance 2 (inner product u · v = 1).
        let mut edges = Vec::with_capacity(96);
        let mut edge_index = BTreeMap::new();
        for i in 0..vertices.len() {
            for j in (i + 1)..vertices.len() {
                if dot4_i64(vertices[i], vertices[j]) == 1 {
                    let idx = edges.len();
                    edges.push([i, j]);
                    edge_index.insert((i, j), idx);
                }
            }
        }

        // Triangular 2-faces are all equilateral 3-cliques (i < j < k) of pairwise inner product 1.
        let mut faces = Vec::with_capacity(96);
        let mut face_index = BTreeMap::new();
        for i in 0..vertices.len() {
            for j in (i + 1)..vertices.len() {
                if dot4_i64(vertices[i], vertices[j]) != 1 {
                    continue;
                }
                for k in (j + 1)..vertices.len() {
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

        // Supporting hyperplanes of the 24 octahedral facets:
        // 8 axial facets (±e_mu · x = 1) + 16 diagonal facets ((±1, ±1, ±1, ±1) · x = 2).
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
        for (normal, rhs) in hyperplanes {
            let mut cell_verts = Vec::with_capacity(6);
            for (v_idx, &v) in vertices.iter().enumerate() {
                if dot4_i64(normal, v) == rhs {
                    cell_verts.push(v_idx);
                }
            }
            assert_eq!(cell_verts.len(), 6, "each 24-cell facet is an octahedron");
            let mut verts_arr = [0_usize; 6];
            verts_arr.copy_from_slice(&cell_verts);

            let mut oriented = Vec::with_capacity(8);
            for a in 0..6 {
                for b in (a + 1)..6 {
                    for c in (b + 1)..6 {
                        let key = (verts_arr[a], verts_arr[b], verts_arr[c]);
                        if let Some(&f_idx) = face_index.get(&key) {
                            // Outward orientation sign from exact 4x4 determinant det(normal, v_a, v_b, v_c).
                            let det = det4_i64([
                                normal,
                                vertices[key.0],
                                vertices[key.1],
                                vertices[key.2],
                            ]);
                            assert_ne!(det, 0, "octahedral face cannot be degenerate");
                            let sign = if det > 0 { 1 } else { -1 };
                            oriented.push((f_idx, sign));
                        }
                    }
                }
            }
            assert_eq!(oriented.len(), 8, "each octahedron has 8 triangular faces");
            let mut faces_arr = [(0_usize, 0_i64); 8];
            faces_arr.copy_from_slice(&oriented);

            cells.push(OctahedralCell {
                normal,
                rhs,
                vertices: verts_arr,
                oriented_faces: faces_arr,
            });
        }

        // Coboundary d0: 96 x 24
        let mut d0 = IntMatrix::zeros(edges.len(), vertices.len());
        for (e_idx, &[i, j]) in edges.iter().enumerate() {
            d0.set(e_idx, i, -1);
            d0.set(e_idx, j, 1);
        }

        // Coboundary d1: 96 x 96
        let mut d1 = IntMatrix::zeros(faces.len(), edges.len());
        for (f_idx, &[i, j, k]) in faces.iter().enumerate() {
            let e_ij = edge_index[&(i, j)];
            let e_ik = edge_index[&(i, k)];
            let e_jk = edge_index[&(j, k)];
            d1.set(f_idx, e_ij, 1);
            d1.set(f_idx, e_jk, 1);
            d1.set(f_idx, e_ik, -1);
        }

        // Coboundary d2: 24 x 96
        let mut d2 = IntMatrix::zeros(cells.len(), faces.len());
        for (c_idx, cell) in cells.iter().enumerate() {
            for &(f_idx, sign) in &cell.oriented_faces {
                d2.set(c_idx, f_idx, sign);
            }
        }

        Self {
            vertices,
            edges,
            faces,
            cells,
            d0,
            d1,
            d2,
        }
    }

    /// Returns the f-vector `(V, E, F, C)` of the 24-cell boundary.
    pub fn f_vector(&self) -> (usize, usize, usize, usize) {
        (
            self.vertices.len(),
            self.edges.len(),
            self.faces.len(),
            self.cells.len(),
        )
    }

    /// Returns the Euler characteristic `chi = V - E + F - C` (equals `0` for `S^3`).
    pub fn euler_characteristic(&self) -> i64 {
        let (v, e, f, c) = self.f_vector();
        v as i64 - e as i64 + f as i64 - c as i64
    }

    /// Circumcentric diagonal Hodge stars `(star0, star1, star2)` for the regular 24-cell
    /// with `D_4` edge length `l = sqrt(2)`:
    /// - `star0 = |v*| / |v| = (4/3) / 1 = 4/3`
    /// - `star1 = |e*| / |e| = (1/sqrt(2)) / sqrt(2) = 1/2`
    /// - `star2 = |f*| / |f| = (2/sqrt(3)) / (sqrt(3)/2) = 4/3`
    pub fn circumcentric_hodge_stars(&self) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
        let star0 = vec![4.0 / 3.0; self.vertices.len()];
        let star1 = vec![0.5; self.edges.len()];
        let star2 = vec![4.0 / 3.0; self.faces.len()];
        (star0, star1, star2)
    }

    /// Dense `24 x 24` symmetric discrete Hodge 0-form Laplacian `Delta_0 = d0^T star1 d0`.
    pub fn hodge_laplacian_0(&self) -> Vec<Vec<f64>> {
        let n = self.vertices.len();
        let (_, star1, _) = self.circumcentric_hodge_stars();
        let mut lap = vec![vec![0.0_f64; n]; n];
        for (e_idx, &[i, j]) in self.edges.iter().enumerate() {
            let w = star1[e_idx];
            lap[i][i] += w;
            lap[j][j] += w;
            lap[i][j] -= w;
            lap[j][i] -= w;
        }
        lap
    }

    /// Sorted eigenvalues of `Delta_0 = d0^T star1 d0` computed by Jacobi rotations.
    pub fn laplacian_0_spectrum(&self) -> Vec<f64> {
        symmetric_eigenvalues(&self.hodge_laplacian_0(), 1e-14, 20_000)
    }
}

/// Exact oriented 4-simplex (`Delta^4`) chain/cochain complex `(5, 10, 10, 5, 1)`.
#[derive(Clone, Debug)]
pub struct Simplex4Complex {
    pub edges: Vec<[usize; 2]>,
    pub faces: Vec<[usize; 3]>,
    pub tets: Vec<[usize; 4]>,
    /// `d0 : C^0 -> C^1` (`10 x 5`)
    pub d0: IntMatrix,
    /// `d1 : C^1 -> C^2` (`10 x 10`)
    pub d1: IntMatrix,
    /// `d2 : C^2 -> C^3` (`5 x 10`)
    pub d2: IntMatrix,
    /// `d3 : C^3 -> C^4` (`1 x 5`)
    pub d3: IntMatrix,
}

impl Simplex4Complex {
    /// Builds the canonical oriented 4-simplex complex on vertices `{0, 1, 2, 3, 4}`.
    pub fn build() -> Self {
        let mut edges = Vec::with_capacity(10);
        let mut edge_idx = BTreeMap::new();
        for a in 0..5 {
            for b in (a + 1)..5 {
                let idx = edges.len();
                edges.push([a, b]);
                edge_idx.insert((a, b), idx);
            }
        }

        let mut faces = Vec::with_capacity(10);
        let mut face_idx = BTreeMap::new();
        for a in 0..5 {
            for b in (a + 1)..5 {
                for c in (b + 1)..5 {
                    let idx = faces.len();
                    faces.push([a, b, c]);
                    face_idx.insert((a, b, c), idx);
                }
            }
        }

        let mut tets = Vec::with_capacity(5);
        for a in 0..5 {
            for b in (a + 1)..5 {
                for c in (b + 1)..5 {
                    for d in (c + 1)..5 {
                        tets.push([a, b, c, d]);
                    }
                }
            }
        }

        let mut d0 = IntMatrix::zeros(10, 5);
        for (idx, &[a, b]) in edges.iter().enumerate() {
            d0.set(idx, a, -1);
            d0.set(idx, b, 1);
        }

        let mut d1 = IntMatrix::zeros(10, 10);
        for (idx, &[a, b, c]) in faces.iter().enumerate() {
            d1.set(idx, edge_idx[&(b, c)], 1);
            d1.set(idx, edge_idx[&(a, c)], -1);
            d1.set(idx, edge_idx[&(a, b)], 1);
        }

        let mut d2 = IntMatrix::zeros(5, 10);
        for (idx, &[a, b, c, d]) in tets.iter().enumerate() {
            d2.set(idx, face_idx[&(b, c, d)], 1);
            d2.set(idx, face_idx[&(a, c, d)], -1);
            d2.set(idx, face_idx[&(a, b, d)], 1);
            d2.set(idx, face_idx[&(a, b, c)], -1);
        }

        let mut d3 = IntMatrix::zeros(1, 5);
        // Boundary of (0, 1, 2, 3, 4) is +(1,2,3,4) - (0,2,3,4) + (0,1,3,4) - (0,1,2,4) + (0,1,2,3).
        // Ordered tets are: 0:(0,1,2,3), 1:(0,1,2,4), 2:(0,1,3,4), 3:(0,2,3,4), 4:(1,2,3,4).
        d3.set(0, 0, 1);
        d3.set(0, 1, -1);
        d3.set(0, 2, 1);
        d3.set(0, 3, -1);
        d3.set(0, 4, 1);

        Self {
            edges,
            faces,
            tets,
            d0,
            d1,
            d2,
            d3,
        }
    }

    /// Returns the Euler characteristic `5 - 10 + 10 - 5 + 1 = 1`.
    pub fn euler_characteristic(&self) -> i64 {
        5 - self.edges.len() as i64 + self.faces.len() as i64 - self.tets.len() as i64 + 1
    }
}

/// Computes all eigenvalues of a real symmetric matrix via classical Jacobi rotations.
pub fn symmetric_eigenvalues(matrix: &[Vec<f64>], tol: f64, max_sweeps: usize) -> Vec<f64> {
    let n = matrix.len();
    if n == 0 {
        return Vec::new();
    }
    let mut a = matrix.to_vec();
    for _ in 0..max_sweeps {
        let mut max_val = 0.0_f64;
        let mut p = 0;
        let mut q = 1;
        for i in 0..n {
            for j in (i + 1)..n {
                let v = a[i][j].abs();
                if v > max_val {
                    max_val = v;
                    p = i;
                    q = j;
                }
            }
        }
        if max_val <= tol {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;

        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                let new_p = c * akp - s * akq;
                let new_q = s * akp + c * akq;
                a[k][p] = new_p;
                a[p][k] = new_p;
                a[k][q] = new_q;
                a[q][k] = new_q;
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.total_cmp(y));
    eigs
}

/// Gaussian-elimination determinant with partial pivoting for small dense `f64` matrices.
fn det_f64(mut mat: Vec<Vec<f64>>) -> f64 {
    let n = mat.len();
    let mut det = 1.0_f64;
    for col in 0..n {
        let mut pivot_row = col;
        let mut pivot_abs = mat[col][col].abs();
        for (r, row) in mat.iter().enumerate().skip(col + 1) {
            let val = row[col].abs();
            if val > pivot_abs {
                pivot_abs = val;
                pivot_row = r;
            }
        }
        if pivot_abs < 1e-18 {
            return 0.0;
        }
        if pivot_row != col {
            mat.swap(col, pivot_row);
            det = -det;
        }
        let pivot = mat[col][col];
        det *= pivot;
        for r in (col + 1)..n {
            let factor = mat[r][col] / pivot;
            for c in (col + 1)..n {
                mat[r][c] -= factor * mat[col][c];
            }
        }
    }
    det
}

/// Metric geometry of a single Euclidean 4-simplex given by its `5 x 5` symmetric matrix of
/// squared edge lengths `sq_dist[i][j] = ||v_i - v_j||^2`.
#[derive(Clone, Debug)]
pub struct ReggeSimplex4 {
    pub sq_dist: [[f64; 5]; 5],
}

impl ReggeSimplex4 {
    /// Builds a 4-simplex from 5 vertex coordinates in `R^4`.
    pub fn from_vertices(verts: &[[f64; 4]; 5]) -> Self {
        let mut sq_dist = [[0.0_f64; 5]; 5];
        for i in 0..5 {
            for j in (i + 1)..5 {
                let mut s = 0.0;
                for mu in 0..4 {
                    let d = verts[i][mu] - verts[j][mu];
                    s += d * d;
                }
                sq_dist[i][j] = s;
                sq_dist[j][i] = s;
            }
        }
        Self { sq_dist }
    }

    /// Builds a regular 4-simplex with uniform edge length `edge_len`.
    pub fn regular(edge_len: f64) -> Self {
        let s = edge_len * edge_len;
        let mut sq_dist = [[s; 5]; 5];
        for (i, row) in sq_dist.iter_mut().enumerate() {
            row[i] = 0.0;
        }
        Self { sq_dist }
    }

    /// Builds the `6 x 6` bordered Cayley-Menger matrix.
    pub fn cayley_menger_matrix(&self) -> Vec<Vec<f64>> {
        let mut cm = vec![vec![0.0_f64; 6]; 6];
        for i in 1..6 {
            cm[0][i] = 1.0;
            cm[i][0] = 1.0;
        }
        for i in 0..5 {
            for j in 0..5 {
                cm[i + 1][j + 1] = self.sq_dist[i][j];
            }
        }
        cm
    }

    /// Exact squared 4-volume `V_4^2 = -det(CM_4) / 9216`.
    pub fn volume4_sq(&self) -> f64 {
        -det_f64(self.cayley_menger_matrix()) / 9216.0
    }

    /// Exact Euclidean 4-volume `V_4` (returns `None` if degenerate or non-Euclidean).
    pub fn volume4(&self) -> Option<f64> {
        let v2 = self.volume4_sq();
        if v2 >= 0.0 {
            Some(v2.sqrt())
        } else {
            None
        }
    }

    /// Exact area of the triangular hinge opposite vertices `a` and `b` (`a != b`).
    pub fn hinge_area(&self, a: usize, b: usize) -> f64 {
        assert!(a < 5 && b < 5 && a != b);
        let mut tri = [0_usize; 3];
        let mut idx = 0;
        for v in 0..5 {
            if v != a && v != b {
                tri[idx] = v;
                idx += 1;
            }
        }
        let s01 = self.sq_dist[tri[0]][tri[1]];
        let s02 = self.sq_dist[tri[0]][tri[2]];
        let s12 = self.sq_dist[tri[1]][tri[2]];
        let cm2 = vec![
            vec![0.0, 1.0, 1.0, 1.0],
            vec![1.0, 0.0, s01, s02],
            vec![1.0, s01, 0.0, s12],
            vec![1.0, s02, s12, 0.0],
        ];
        (-det_f64(cm2) / 16.0).max(0.0).sqrt()
    }

    /// Exact `(a + 1, b + 1)` cofactor of the `6 x 6` Cayley-Menger matrix.
    fn cayley_menger_cofactor(&self, a: usize, b: usize) -> f64 {
        let cm = self.cayley_menger_matrix();
        let skip_r = a + 1;
        let skip_c = b + 1;
        let mut sub = Vec::with_capacity(5);
        for (r, row) in cm.iter().enumerate() {
            if r == skip_r {
                continue;
            }
            let mut sub_row = Vec::with_capacity(5);
            for (c, &val) in row.iter().enumerate() {
                if c != skip_c {
                    sub_row.push(val);
                }
            }
            sub.push(sub_row);
        }
        let sign = if (skip_r + skip_c) % 2 == 0 {
            1.0
        } else {
            -1.0
        };
        sign * det_f64(sub)
    }

    /// Exact interior dihedral angle `theta_{a,b}` (in radians) between the tetrahedral
    /// facets opposite vertices `a` and `b`, at their shared triangular hinge.
    pub fn dihedral_angle(&self, a: usize, b: usize) -> f64 {
        assert!(a < 5 && b < 5 && a != b);
        let c_aa = self.cayley_menger_cofactor(a, a);
        let c_bb = self.cayley_menger_cofactor(b, b);
        let c_ab = self.cayley_menger_cofactor(a, b);
        assert!(c_aa > 0.0 && c_bb > 0.0, "tetrahedral facets must be non-degenerate");
        let cos_theta = (-c_ab / (c_aa * c_bb).sqrt()).clamp(-1.0, 1.0);
        cos_theta.acos()
    }

    /// Returns all 10 `(a, b, area, dihedral_angle)` hinge pairs for `0 <= a < b < 5`.
    pub fn all_hinges(&self) -> Vec<(usize, usize, f64, f64)> {
        let mut out = Vec::with_capacity(10);
        for a in 0..5 {
            for b in (a + 1)..5 {
                out.push((a, b, self.hinge_area(a, b), self.dihedral_angle(a, b)));
            }
        }
        out
    }
}

/// Deficit angle `epsilon_h = 2*pi - sum(theta_h)` around a 2-dimensional triangular hinge.
pub fn deficit_angle(dihedral_angles: &[f64]) -> f64 {
    2.0 * PI - dihedral_angles.iter().sum::<f64>()
}

/// Discrete Regge Einstein-Hilbert action `S_R = sum_h A_h * epsilon_h`.
pub fn regge_action(hinges: &[(f64, f64)]) -> f64 {
    hinges.iter().map(|&(area, eps)| area * eps).sum()
}

/// Constructs a fan of `k >= 3` Euclidean 4-simplices sharing the triangular hinge
/// `v0=(0,0,0,0), v1=(1,0,0,0), v2=(0,1,0,0)` in `R^4`, with circumferential edge length
/// scaled by `circum_scale` (`1.0` = flat `R^4`, `< 1.0` = positive conical curvature).
pub fn hinge_fan_4simplices(k: usize, circum_scale: f64) -> Vec<ReggeSimplex4> {
    assert!(k >= 3, "a closed fan around a hinge requires at least 3 simplices");
    assert!(circum_scale > 0.0, "circumferential scale must be positive");
    let v0 = [0.0, 0.0, 0.0, 0.0];
    let v1 = [1.0, 0.0, 0.0, 0.0];
    let v2 = [0.0, 1.0, 0.0, 0.0];
    let mut simplices = Vec::with_capacity(k);
    for m in 0..k {
        let a0 = 2.0 * PI * (m as f64) / (k as f64);
        let a1 = 2.0 * PI * ((m + 1) as f64) / (k as f64);
        let p0 = [0.0, 0.0, a0.cos(), a0.sin()];
        let p1 = [0.0, 0.0, a1.cos(), a1.sin()];
        let mut s = ReggeSimplex4::from_vertices(&[v0, v1, v2, p0, p1]);
        // Scale the circumferential edge (3, 4) opposite the hinge (0, 1, 2).
        let scaled_sq = s.sq_dist[3][4] * circum_scale * circum_scale;
        s.sq_dist[3][4] = scaled_sq;
        s.sq_dist[4][3] = scaled_sq;
        simplices.push(s);
    }
    simplices
}

/// Evaluates the Regge Einstein-Hilbert action on the boundary of a regular 5-simplex
/// (`partial Delta^5`, a triangulation of `S^4` with 20 triangular hinges, 3 simplices/hinge).
pub fn boundary_5simplex_regge_action(edge_len: f64) -> (f64, f64) {
    let simplex = ReggeSimplex4::regular(edge_len);
    let area = simplex.hinge_area(0, 1);
    let theta = simplex.dihedral_angle(0, 1);
    let eps = deficit_angle(&[theta, theta, theta]);
    let action = 20.0 * area * eps;
    (eps, action)
}

/// Result of a discrete 3+1D Gauss-Codazzi / Israel hypersurface junction check.
#[derive(Clone, Debug)]
pub struct IsraelJunctionReport {
    /// Extrinsic curvature jump `[K] = K_+ - K_-`.
    pub k_jump: [[f64; 3]; 3],
    /// Lanczos-Israel tensor `[K] - h * tr_h([K])`.
    pub lanczos_tensor: [[f64; 3]; 3],
    /// Trace `tr_h([K])`.
    pub trace_k_jump: f64,
    /// Trace `tr_h([K] - h * tr_h([K]))` (must equal `-2 * trace_k_jump` in `d = 3`).
    pub trace_lanczos: f64,
    /// Surface stress-energy tensor `S = -(1 / (8 pi G)) ([K] - h tr_h([K]))`.
    pub surface_stress: [[f64; 3]; 3],
    /// Max entry error of the `d = 3` trace-reversal recovery `[K] = L - (1/2) h tr_h(L)`.
    pub inverse_recovery_error: f64,
}

/// Computes `3 x 3` matrix inverse via adjugate / determinant.
fn inv3_f64(m: [[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    assert!(det.abs() > 1e-15, "spatial 3-metric must be invertible");
    [
        [
            (m[1][1] * m[2][2] - m[1][2] * m[2][1]) / det,
            (m[0][2] * m[2][1] - m[0][1] * m[2][2]) / det,
            (m[0][1] * m[1][2] - m[0][2] * m[1][1]) / det,
        ],
        [
            (m[1][2] * m[2][0] - m[1][0] * m[2][2]) / det,
            (m[0][0] * m[2][2] - m[0][2] * m[2][0]) / det,
            (m[0][2] * m[1][0] - m[0][0] * m[1][2]) / det,
        ],
        [
            (m[1][0] * m[2][1] - m[1][1] * m[2][0]) / det,
            (m[0][1] * m[2][0] - m[0][0] * m[2][1]) / det,
            (m[0][0] * m[1][1] - m[0][1] * m[1][0]) / det,
        ],
    ]
}

/// Computes `tr_h(T) = sum_{i,j} h^{ij} T_{ij}` for a symmetric `3 x 3` tensor `T`.
pub fn metric_trace_3d(h_inv: [[f64; 3]; 3], t: [[f64; 3]; 3]) -> f64 {
    let mut tr = 0.0;
    for i in 0..3 {
        for j in 0..3 {
            tr += h_inv[i][j] * t[i][j];
        }
    }
    tr
}

/// Evaluates the 3+1D Israel hypersurface junction condition across a 3D hypersurface
/// with induced positive-definite metric `h`, extrinsic curvatures `k_plus` and `k_minus`,
/// and gravitational coupling `eight_pi_g` (`8 * pi * G`).
pub fn israel_junction_3d(
    h: [[f64; 3]; 3],
    k_plus: [[f64; 3]; 3],
    k_minus: [[f64; 3]; 3],
    eight_pi_g: f64,
) -> IsraelJunctionReport {
    assert!(eight_pi_g > 0.0, "8 pi G coupling must be positive");
    let h_inv = inv3_f64(h);
    let mut k_jump = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            k_jump[i][j] = k_plus[i][j] - k_minus[i][j];
        }
    }
    let trace_k_jump = metric_trace_3d(h_inv, k_jump);
    let mut lanczos_tensor = [[0.0; 3]; 3];
    let mut surface_stress = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let l_ij = k_jump[i][j] - h[i][j] * trace_k_jump;
            lanczos_tensor[i][j] = l_ij;
            surface_stress[i][j] = -l_ij / eight_pi_g;
        }
    }
    let trace_lanczos = metric_trace_3d(h_inv, lanczos_tensor);
    let mut max_err = 0.0_f64;
    for i in 0..3 {
        for j in 0..3 {
            let recovered = lanczos_tensor[i][j] - 0.5 * h[i][j] * trace_lanczos;
            let err = (recovered - k_jump[i][j]).abs();
            if err > max_err {
                max_err = err;
            }
        }
    }
    IsraelJunctionReport {
        k_jump,
        lanczos_tensor,
        trace_k_jump,
        trace_lanczos,
        surface_stress,
        inverse_recovery_error: max_err,
    }
}

/// Evaluates the 3+1D Gauss-Codazzi Hamiltonian constraint `R^{(3)} + K^2 - K_{ij} K^{ij}`
/// on a 3D spatial hypersurface with induced metric `h`, scalar curvature `r3`, and
/// extrinsic curvature `k`.
pub fn gauss_codazzi_hamiltonian_density(
    h: [[f64; 3]; 3],
    r3: f64,
    k: [[f64; 3]; 3],
) -> f64 {
    let h_inv = inv3_f64(h);
    let tr_k = metric_trace_3d(h_inv, k);
    let mut k_sq = 0.0;
    for i in 0..3 {
        for j in 0..3 {
            for a in 0..3 {
                for b in 0..3 {
                    k_sq += h_inv[i][a] * h_inv[j][b] * k[i][j] * k[a][b];
                }
            }
        }
    }
    r3 + tr_k * tr_k - k_sq
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cell24_f_vector_and_euler_characteristic() {
        let complex = Cell24Complex::build();
        assert_eq!(complex.f_vector(), (24, 96, 96, 24));
        assert_eq!(complex.euler_characteristic(), 0);
        // Self-duality: (V, E, F, C) == (C, F, E, V).
        let (v, e, f, c) = complex.f_vector();
        assert_eq!((v, e, f, c), (c, f, e, v));
    }

    #[test]
    fn cell24_incidence_counts_are_regular() {
        let complex = Cell24Complex::build();
        // Every vertex has degree 8 (cube vertex figure).
        let mut vert_deg = vec![0_usize; 24];
        for &[i, j] in &complex.edges {
            vert_deg[i] += 1;
            vert_deg[j] += 1;
        }
        assert!(vert_deg.iter().all(|&d| d == 8));

        // Every triangular face belongs to exactly 2 octahedral cells (closed 3-manifold).
        let mut face_cell_count = vec![0_usize; 96];
        for cell in &complex.cells {
            for &(f_idx, _) in &cell.oriented_faces {
                face_cell_count[f_idx] += 1;
            }
        }
        assert!(face_cell_count.iter().all(|&cnt| cnt == 2));

        // Every vertex belongs to exactly 6 octahedral cells (6 square faces of the cube vertex figure).
        let mut vert_cell_count = vec![0_usize; 24];
        for cell in &complex.cells {
            for &v_idx in &cell.vertices {
                vert_cell_count[v_idx] += 1;
            }
        }
        assert!(vert_cell_count.iter().all(|&cnt| cnt == 6));
    }

    #[test]
    fn cell24_coboundaries_satisfy_exact_nilpotency() {
        let complex = Cell24Complex::build();
        let d1_d0 = complex.d1.mul(&complex.d0);
        let d2_d1 = complex.d2.mul(&complex.d1);
        assert_eq!(d1_d0.nonzero_count(), 0);
        assert!(d1_d0.is_zero());
        assert_eq!(d2_d1.nonzero_count(), 0);
        assert!(d2_d1.is_zero());
    }

    #[test]
    fn simplex4_coboundaries_satisfy_exact_nilpotency_and_euler() {
        let complex = Simplex4Complex::build();
        assert_eq!(complex.euler_characteristic(), 1);
        assert_eq!(complex.d1.mul(&complex.d0).nonzero_count(), 0);
        assert_eq!(complex.d2.mul(&complex.d1).nonzero_count(), 0);
        assert_eq!(complex.d3.mul(&complex.d2).nonzero_count(), 0);
    }

    #[test]
    fn cell24_hodge_stars_and_laplacian_exact_spectrum() {
        let complex = Cell24Complex::build();
        let (s0, s1, s2) = complex.circumcentric_hodge_stars();
        assert_eq!(s0.len(), 24);
        assert_eq!(s1.len(), 96);
        assert_eq!(s2.len(), 96);
        assert!((s0[0] - 4.0 / 3.0).abs() < 1e-14);
        assert!((s1[0] - 0.5).abs() < 1e-14);
        assert!((s2[0] - 4.0 / 3.0).abs() < 1e-14);

        // Exact analytical spectrum of Delta_0 = (1/2) L_24cell:
        // 0 (x1), 2 (x4), 4 (x9), 5 (x8), 6 (x2).
        let eigs = complex.laplacian_0_spectrum();
        assert_eq!(eigs.len(), 24);
        let expected: Vec<f64> = [
            vec![0.0; 1],
            vec![2.0; 4],
            vec![4.0; 9],
            vec![5.0; 8],
            vec![6.0; 2],
        ]
        .concat();
        for (got, want) in eigs.iter().zip(expected.iter()) {
            assert!(
                (got - want).abs() < 1e-11,
                "spectrum mismatch: got {got}, expected {want}"
            );
        }
    }

    #[test]
    fn regular_4simplex_volume_and_dihedral_angle_exact() {
        let s = ReggeSimplex4::regular(1.0);
        let v4 = s.volume4().expect("regular 4-simplex has positive 4-volume");
        let expected_v4 = 5.0_f64.sqrt() / 96.0;
        assert!((v4 - expected_v4).abs() < 1e-14);

        let expected_theta = (0.25_f64).acos();
        let expected_area = 3.0_f64.sqrt() / 4.0;
        for (_, _, area, theta) in s.all_hinges() {
            assert!((area - expected_area).abs() < 1e-14);
            assert!((theta - expected_theta).abs() < 1e-14);
        }
    }

    #[test]
    fn flat_hinge_fan_has_zero_deficit_angle() {
        for k in [4_usize, 5, 6, 8] {
            let fan = hinge_fan_4simplices(k, 1.0);
            let angles: Vec<f64> = fan.iter().map(|s| s.dihedral_angle(3, 4)).collect();
            let eps = deficit_angle(&angles);
            assert!(
                eps.abs() < 1e-12,
                "flat fan k={k} must have zero deficit, got {eps}"
            );
            let area = fan[0].hinge_area(3, 4);
            assert!((area - 0.5).abs() < 1e-14);
            let action = regge_action(&[(area, eps)]);
            assert!(action.abs() < 1e-12);
        }
    }

    #[test]
    fn positive_curvature_deficit_scales_monotonically_with_cone_contraction() {
        let k = 6;
        let deltas = [0.02, 0.05, 0.10, 0.20];
        let mut prev_eps = 0.0;
        for &delta in &deltas {
            let fan = hinge_fan_4simplices(k, 1.0 - delta);
            let angles: Vec<f64> = fan.iter().map(|s| s.dihedral_angle(3, 4)).collect();
            let eps = deficit_angle(&angles);
            assert!(eps > prev_eps, "deficit angle must grow with cone contraction");
            // Exact closed form for this symmetric fan: theta = 2 * asin((1 - delta) * sin(pi / k)).
            let exact_theta = 2.0 * ((1.0 - delta) * (PI / (k as f64)).sin()).asin();
            let exact_eps = 2.0 * PI - (k as f64) * exact_theta;
            assert!((eps - exact_eps).abs() < 1e-12);
            prev_eps = eps;
        }
    }

    #[test]
    fn boundary_5simplex_s4_has_positive_regge_action_scaling_as_length_squared() {
        let (eps1, action1) = boundary_5simplex_regge_action(1.0);
        let (eps2, action2) = boundary_5simplex_regge_action(2.5);
        assert!(eps1 > 2.32 && eps1 < 2.34);
        assert!((eps1 - eps2).abs() < 1e-14, "deficit angle is scale-invariant");
        assert!(
            (action2 / action1 - 6.25).abs() < 1e-12,
            "4D Regge action scales as l^2"
        );
    }

    #[test]
    fn schlafli_variational_identity_holds_on_4simplex() {
        let mut s = ReggeSimplex4::regular(1.0);
        // Perturb one edge (0, 1) symmetrically to break degeneracy and test a generic 4-simplex.
        s.sq_dist[0][1] = 1.15;
        s.sq_dist[1][0] = 1.15;
        s.sq_dist[2][3] = 0.92;
        s.sq_dist[3][2] = 0.92;

        let h_step = 1e-6;
        let mut s_plus = s.clone();
        let mut s_minus = s.clone();
        let l01 = s.sq_dist[0][1].sqrt();
        let sp = (l01 + h_step) * (l01 + h_step);
        let sm = (l01 - h_step) * (l01 - h_step);
        s_plus.sq_dist[0][1] = sp;
        s_plus.sq_dist[1][0] = sp;
        s_minus.sq_dist[0][1] = sm;
        s_minus.sq_dist[1][0] = sm;

        let hinges0 = s.all_hinges();
        let hinges_p = s_plus.all_hinges();
        let hinges_m = s_minus.all_hinges();
        let mut schlafli_sum = 0.0;
        for idx in 0..10 {
            let area = hinges0[idx].2;
            let dtheta = (hinges_p[idx].3 - hinges_m[idx].3) / (2.0 * h_step);
            schlafli_sum += area * dtheta;
        }
        assert!(
            schlafli_sum.abs() < 1e-9,
            "Schlafli identity sum_h A_h d(theta_h) must vanish, got {schlafli_sum}"
        );
    }

    #[test]
    fn israel_junction_3d_trace_identity_and_inverse_recovery() {
        // Non-trivial anisotropic positive-definite 3-metric h.
        let h = [
            [2.0, 0.3, -0.1],
            [0.3, 1.5, 0.2],
            [-0.1, 0.2, 1.8],
        ];
        let k_plus = [
            [1.2, 0.4, -0.2],
            [0.4, 0.9, 0.1],
            [-0.2, 0.1, 0.7],
        ];
        let k_minus = [
            [0.5, -0.1, 0.2],
            [-0.1, 0.3, -0.2],
            [0.2, -0.2, 0.4],
        ];
        let report = israel_junction_3d(h, k_plus, k_minus, 8.0 * PI);
        // Exact d = 3 identity: tr_h([K] - h tr_h([K])) = (1 - 3) tr_h([K]) = -2 tr_h([K]).
        assert!(
            (report.trace_lanczos + 2.0 * report.trace_k_jump).abs() < 1e-13,
            "3D Lanczos trace must equal -2 tr_h([K])"
        );
        assert!(report.inverse_recovery_error < 1e-13);

        // Verify trace of surface stress tensor: 8 pi G tr_h(S) = 2 tr_h([K]).
        let h_inv = inv3_f64(h);
        let tr_s = metric_trace_3d(h_inv, report.surface_stress);
        assert!((8.0 * PI * tr_s - 2.0 * report.trace_k_jump).abs() < 1e-13);
    }

    #[test]
    fn gauss_codazzi_hamiltonian_constraint_matches_flat_flrw_friedmann() {
        // Spatially flat FLRW slice: h = a^2 I_3, R^(3) = 0, K_{ij} = H h_{ij}.
        // Then K = 3 H, K_{ij} K^{ij} = 3 H^2, so R^(3) + K^2 - K_{ij} K^{ij} = 6 H^2 (= 16 pi G rho).
        let a = 1.7_f64;
        let h_rate = 0.45_f64;
        let a2 = a * a;
        let h = [[a2, 0.0, 0.0], [0.0, a2, 0.0], [0.0, 0.0, a2]];
        let k = [
            [h_rate * a2, 0.0, 0.0],
            [0.0, h_rate * a2, 0.0],
            [0.0, 0.0, h_rate * a2],
        ];
        let density = gauss_codazzi_hamiltonian_density(h, 0.0, k);
        assert!((density - 6.0 * h_rate * h_rate).abs() < 1e-13);
    }
}
