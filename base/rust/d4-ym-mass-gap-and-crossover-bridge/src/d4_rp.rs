use std::collections::BTreeSet;
use std::f64::consts::PI;

use nalgebra::DMatrix;
use serde::Serialize;

pub fn clean_zero(value: f64) -> f64 {
    if value == 0.0 {
        0.0
    } else {
        value
    }
}

/// Canonical 24 roots of the four-dimensional `D_4` root lattice (`|r|^2 = 2`).
pub fn d4_roots() -> Vec<[i64; 4]> {
    let mut roots = Vec::with_capacity(24);
    for i in 0..4 {
        for j in (i + 1)..4 {
            for si in [-1_i64, 1_i64] {
                for sj in [-1_i64, 1_i64] {
                    let mut v = [0_i64; 4];
                    v[i] = si;
                    v[j] = sj;
                    roots.push(v);
                }
            }
        }
    }
    roots
}

pub fn dot4(a: [i64; 4], b: [i64; 4]) -> i64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]
}

pub fn add4(a: [i64; 4], b: [i64; 4]) -> [i64; 4] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn is_d4_site(x: [i64; 4]) -> bool {
    (x[0] + x[1] + x[2] + x[3]).rem_euclid(2) == 0
}

/// Exact affine reflection `R_{n, c_num / 2}(x)` over `Q^4`, returning `Some(x')` iff `x' in D_4`.
fn reflect_d4_half(x: [i64; 4], normal: [i64; 4], c_twice: i64) -> Option<[i64; 4]> {
    let nn = dot4(normal, normal);
    let xn = dot4(x, normal);
    // x' = x - ((2 * xn - c_twice) / nn) * n
    let num = 2 * xn - c_twice;
    let mut out = [0_i64; 4];
    for mu in 0..4 {
        let delta_num = num * normal[mu];
        if delta_num % nn != 0 {
            return None;
        }
        out[mu] = x[mu] - delta_num / nn;
    }
    if is_d4_site(out) {
        Some(out)
    } else {
        None
    }
}

/// All 24 unordered reflection hyperplane normals of `W(F_4)` (`12` Orbit I + `12` Orbit II).
fn wf4_reflection_normals() -> Vec<(&'static str, [i64; 4])> {
    let mut normals = Vec::with_capacity(24);
    // Orbit I (12 long-root normals): 4 coordinate axes + 8 body diagonals (up to overall sign).
    normals.push(("orbit_1_coordinate", [1, 0, 0, 0]));
    normals.push(("orbit_1_coordinate", [0, 1, 0, 0]));
    normals.push(("orbit_1_coordinate", [0, 0, 1, 0]));
    normals.push(("orbit_1_coordinate", [0, 0, 0, 1]));
    for s1 in [-1_i64, 1_i64] {
        for s2 in [-1_i64, 1_i64] {
            for s3 in [-1_i64, 1_i64] {
                normals.push(("orbit_1_body_diagonal", [1, s1, s2, s3]));
            }
        }
    }
    // Orbit II (12 short-root normals): e_i +/- e_j for 0 <= i < j < 4.
    for i in 0..4 {
        for j in (i + 1)..4 {
            for s in [-1_i64, 1_i64] {
                let mut v = [0_i64; 4];
                v[i] = 1;
                v[j] = s;
                normals.push(("orbit_2_short_root", v));
            }
        }
    }
    normals
}

#[derive(Debug, Clone, Serialize)]
pub struct HyperplaneAuditRow {
    pub orbit_label: String,
    pub normal: [i64; 4],
    pub offset_twice: i64,
    pub preserves_d4: bool,
    pub contains_d4_site: bool,
    pub links_in_plane: usize,
    pub links_cross_self: usize,
    pub links_cross_nonself: usize,
    pub triangles_in_plane: usize,
    pub triangles_cross_self: usize,
    pub triangles_cross_nonself: usize,
    pub squares_in_plane: usize,
    pub squares_cross_self: usize,
    pub squares_cross_nonself: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct OrbitTwoCubeGeometry {
    pub crossing_link_endpoints: [[i64; 4]; 2],
    pub crossing_triangle_count: usize,
    pub mirror_vertex_count: usize,
    pub mirror_cube_edge_count: usize,
    pub mirror_cube_degrees: Vec<usize>,
    pub all_mirror_vertices_on_plane: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TransferMatrixRow {
    pub beta: f64,
    pub max_entry_v: f64,
    pub asymmetry_ratio_v: f64,
    pub trace_v_sq_over_vtv: f64,
    pub min_eigenvalue_t2: f64,
    pub max_eigenvalue_t2: f64,
    pub min_over_max_eigenvalue_t2: f64,
    pub t2_positive_semidefinite: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct AdjointBaryonRow {
    pub beta_fundamental: f64,
    pub beta_adjoint: f64,
    pub c1_over_c0_2o: f64,
    pub direct_link_integral_i00: f64,
    pub expectation_direct: f64,
    pub expectation_character_formula: f64,
    pub formula_residual: f64,
    pub orbit_two_rp_violated: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ActionCharacterAuditRow {
    pub action_name: String,
    pub beta: f64,
    pub c_half_over_c0: f64,
    pub c_one_over_c0: f64,
    pub c_three_halves_over_c0: f64,
    pub c_two_over_c0: f64,
    pub min_character_ratio: f64,
    pub first_negative_twice_spin: Option<usize>,
    pub first_negative_ratio: Option<f64>,
    pub orbit_one_rp_holds: bool,
    pub orbit_two_c_nonneg_holds: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4ReflectionPositivityAudit {
    pub total_wf4_reflection_normals: usize,
    pub orbit_one_normal_count: usize,
    pub orbit_two_normal_count: usize,
    pub all_24_normals_midplane_obstructed: bool,
    pub all_12_orbit_one_zero_crossings: bool,
    pub all_12_orbit_two_self_reflected_triangles: bool,
    pub representative_hyperplanes: Vec<HyperplaneAuditRow>,
    pub orbit_two_cube_geometry: OrbitTwoCubeGeometry,
    pub d3_transfer_matrix_rows: Vec<TransferMatrixRow>,
    pub binary_octahedral_orthogonality_error: f64,
    pub orbit_two_adjoint_baryon_rows: Vec<AdjointBaryonRow>,
    pub action_character_audit_rows: Vec<ActionCharacterAuditRow>,
}

fn local_d4_neighborhood() -> Vec<[i64; 4]> {
    let mut sites = Vec::new();
    for x0 in -2..=2 {
        for x1 in -2..=2 {
            for x2 in -2..=2 {
                for x3 in -2..=2 {
                    let v = [x0, x1, x2, x3];
                    if is_d4_site(v) {
                        sites.push(v);
                    }
                }
            }
        }
    }
    sites
}

fn audit_hyperplane(
    orbit_label: &str,
    normal: [i64; 4],
    offset_twice: i64,
    sites: &[[i64; 4]],
    links: &BTreeSet<[[i64; 4]; 2]>,
    tris: &BTreeSet<[[i64; 4]; 3]>,
    squares: &BTreeSet<[[i64; 4]; 4]>,
) -> HyperplaneAuditRow {
    let mut preserves = true;
    let mut has_site = false;
    for &v in sites {
        if reflect_d4_half(v, normal, offset_twice).is_none() {
            preserves = false;
            break;
        }
        if 2 * dot4(v, normal) == offset_twice {
            has_site = true;
        }
    }
    if !preserves {
        return HyperplaneAuditRow {
            orbit_label: orbit_label.to_string(),
            normal,
            offset_twice,
            preserves_d4: false,
            contains_d4_site: has_site,
            links_in_plane: 0,
            links_cross_self: 0,
            links_cross_nonself: 0,
            triangles_in_plane: 0,
            triangles_cross_self: 0,
            triangles_cross_nonself: 0,
            squares_in_plane: 0,
            squares_cross_self: 0,
            squares_cross_nonself: 0,
        };
    }

    let mut links_in = 0_usize;
    let mut links_self = 0_usize;
    let mut links_nonself = 0_usize;
    for &[u, v] in links {
        let su = 2 * dot4(u, normal) - offset_twice;
        let sv = 2 * dot4(v, normal) - offset_twice;
        if su == 0 && sv == 0 {
            links_in += 1;
        } else if (su > 0 && sv < 0) || (su < 0 && sv > 0) {
            let mut refl = [
                reflect_d4_half(u, normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(v, normal, offset_twice).expect("preserves D4"),
            ];
            refl.sort();
            if refl == [u, v] {
                links_self += 1;
            } else {
                links_nonself += 1;
            }
        }
    }

    let mut tris_in = 0_usize;
    let mut tris_self = 0_usize;
    let mut tris_nonself = 0_usize;
    for &tri in tris {
        let s = [
            2 * dot4(tri[0], normal) - offset_twice,
            2 * dot4(tri[1], normal) - offset_twice,
            2 * dot4(tri[2], normal) - offset_twice,
        ];
        if s.iter().all(|&x| x == 0) {
            tris_in += 1;
        } else if s.iter().any(|&x| x > 0) && s.iter().any(|&x| x < 0) {
            let mut refl = [
                reflect_d4_half(tri[0], normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(tri[1], normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(tri[2], normal, offset_twice).expect("preserves D4"),
            ];
            refl.sort();
            if refl == tri {
                tris_self += 1;
            } else {
                tris_nonself += 1;
            }
        }
    }

    let mut sq_in = 0_usize;
    let mut sq_self = 0_usize;
    let mut sq_nonself = 0_usize;
    for &sq in squares {
        let s = [
            2 * dot4(sq[0], normal) - offset_twice,
            2 * dot4(sq[1], normal) - offset_twice,
            2 * dot4(sq[2], normal) - offset_twice,
            2 * dot4(sq[3], normal) - offset_twice,
        ];
        if s.iter().all(|&x| x == 0) {
            sq_in += 1;
        } else if s.iter().any(|&x| x > 0) && s.iter().any(|&x| x < 0) {
            let mut refl = [
                reflect_d4_half(sq[0], normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(sq[1], normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(sq[2], normal, offset_twice).expect("preserves D4"),
                reflect_d4_half(sq[3], normal, offset_twice).expect("preserves D4"),
            ];
            refl.sort();
            if refl == sq {
                sq_self += 1;
            } else {
                sq_nonself += 1;
            }
        }
    }

    HyperplaneAuditRow {
        orbit_label: orbit_label.to_string(),
        normal,
        offset_twice,
        preserves_d4: true,
        contains_d4_site: has_site,
        links_in_plane: links_in,
        links_cross_self: links_self,
        links_cross_nonself: links_nonself,
        triangles_in_plane: tris_in,
        triangles_cross_self: tris_self,
        triangles_cross_nonself: tris_nonself,
        squares_in_plane: sq_in,
        squares_cross_self: sq_self,
        squares_cross_nonself: sq_nonself,
    }
}

fn verify_orbit_two_cube(roots: &[[i64; 4]]) -> OrbitTwoCubeGeometry {
    // Crossing link across x0 + x1 = 0: u = (-1, 0, 1, 0) [s = -1], v = (0, 1, 1, 0) [s = +1].
    let u = [-1_i64, 0, 1, 0];
    let v = [0_i64, 1, 1, 0];
    let mut mirror_vertices = Vec::new();
    for &r in roots {
        let w = add4(u, r);
        let diff_vw = [w[0] - v[0], w[1] - v[1], w[2] - v[2], w[3] - v[3]];
        if dot4(diff_vw, diff_vw) == 2 {
            mirror_vertices.push(w);
        }
    }
    mirror_vertices.sort();
    let all_on_plane = mirror_vertices.iter().all(|w| w[0] + w[1] == 0);
    let mut degrees = vec![0_usize; mirror_vertices.len()];
    let mut edge_count = 0_usize;
    for i in 0..mirror_vertices.len() {
        for j in (i + 1)..mirror_vertices.len() {
            let d = [
                mirror_vertices[i][0] - mirror_vertices[j][0],
                mirror_vertices[i][1] - mirror_vertices[j][1],
                mirror_vertices[i][2] - mirror_vertices[j][2],
                mirror_vertices[i][3] - mirror_vertices[j][3],
            ];
            if dot4(d, d) == 2 {
                degrees[i] += 1;
                degrees[j] += 1;
                edge_count += 1;
            }
        }
    }
    OrbitTwoCubeGeometry {
        crossing_link_endpoints: [u, v],
        crossing_triangle_count: mirror_vertices.len(),
        mirror_vertex_count: mirror_vertices.len(),
        mirror_cube_edge_count: edge_count,
        mirror_cube_degrees: degrees,
        all_mirror_vertices_on_plane: all_on_plane,
    }
}

/// Exact 32x32 gauge-invariant `Z_2` transfer matrix `V` and two-slice `T_2 = V^T V` for the
/// `(2+1)`-dimensional `D_3` spacetime analogue with periodic `M_1 x M_2 = 2 x 2`
/// two-dimensional spatial slices along `x_0`.
fn audit_d3_transfer_matrices(betas: &[f64]) -> Vec<TransferMatrixRow> {
    let mut sp_vecs = Vec::with_capacity(32);
    for idx in 0..32_usize {
        let bit = |k: usize| -> i32 { if ((idx >> k) & 1) != 0 { 1 } else { -1 } };
        let b0 = bit(0);
        let b1 = bit(1);
        let b2 = bit(2);
        let b3 = bit(3);
        let b4 = bit(4);
        // [h00, h01, h10, h11, v00, v01, v10, v11]
        sp_vecs.push([1_i32, 1, b0, b1, b2, b3, 1, b4]);
    }

    let mut rows = Vec::with_capacity(betas.len());
    for &beta in betas {
        let mut exp_tab = [0.0_f64; 41];
        for (idx, slot) in exp_tab.iter_mut().enumerate() {
            let k = (idx as i32) - 20;
            *slot = (beta * f64::from(k)).exp();
        }
        let mut v_mat = vec![0.0_f64; 32 * 32];
        let mut a_vec = [0.0_f64; 32];
        let mut b_vec = [0.0_f64; 32];

        for bits in 0..(1_u32 << 15) {
            let full = (bits << 1) | 1;
            let sign = |shift: u32| -> i32 { if ((full >> shift) & 1) != 0 { 1 } else { -1 } };
            let d0 = [[sign(0), sign(1)], [sign(2), sign(3)]];
            let d1 = [[sign(4), sign(5)], [sign(6), sign(7)]];
            let d2 = [[sign(8), sign(9)], [sign(10), sign(11)]];
            let d3 = [[sign(12), sign(13)], [sign(14), sign(15)]];

            let up = [
                d3[1][0] * d0[0][0] + d1[1][0] * d2[0][0],
                d3[1][1] * d0[0][1] + d1[1][1] * d2[0][1],
                d3[0][0] * d0[1][0] + d1[0][0] * d2[1][0],
                d3[0][1] * d0[1][1] + d1[0][1] * d2[1][1],
                d2[0][1] * d0[0][0] + d1[0][1] * d3[0][0],
                d2[0][0] * d0[0][1] + d1[0][0] * d3[0][1],
                d2[1][1] * d0[1][0] + d1[1][1] * d3[1][0],
                d2[1][0] * d0[1][1] + d1[1][0] * d3[1][1],
            ];
            let dn = [
                d3[1][0] * d0[1][0] + d1[1][1] * d2[1][1],
                d3[1][1] * d0[1][1] + d1[1][0] * d2[1][0],
                d3[0][0] * d0[0][0] + d1[0][1] * d2[0][1],
                d3[0][1] * d0[0][1] + d1[0][0] * d2[0][0],
                d2[0][1] * d0[0][1] + d1[1][1] * d3[1][1],
                d2[0][0] * d0[0][0] + d1[1][0] * d3[1][0],
                d2[1][1] * d0[1][1] + d1[0][1] * d3[0][1],
                d2[1][0] * d0[1][0] + d1[0][0] * d3[0][0],
            ];

            for i in 0..32 {
                let sv = sp_vecs[i];
                let mut su = 0_i32;
                let mut sd = 0_i32;
                for m in 0..8 {
                    su += sv[m] * up[m];
                    sd += sv[m] * dn[m];
                }
                a_vec[i] = exp_tab[(su + 20) as usize];
                b_vec[i] = exp_tab[(sd + 20) as usize];
            }
            for i in 0..32 {
                let ai = a_vec[i];
                let row_base = i * 32;
                for j in 0..32 {
                    v_mat[row_base + j] += ai * b_vec[j];
                }
            }
        }

        let mut norm_v = 0.0_f64;
        let mut asym = 0.0_f64;
        for i in 0..32 {
            for j in 0..32 {
                let vij = v_mat[i * 32 + j];
                let vji = v_mat[j * 32 + i];
                norm_v = norm_v.max(vij.abs());
                asym = asym.max((vij - vji).abs());
            }
        }

        let v_na = DMatrix::from_row_slice(32, 32, &v_mat);
        let t2 = v_na.transpose() * &v_na;
        let eig = t2.symmetric_eigen();
        let mut min_eig = f64::INFINITY;
        let mut max_eig = f64::NEG_INFINITY;
        for &ev in eig.eigenvalues.iter() {
            min_eig = min_eig.min(ev);
            max_eig = max_eig.max(ev);
        }

        let mut tr_v2 = 0.0_f64;
        let mut tr_vtv = 0.0_f64;
        for i in 0..32 {
            for k in 0..32 {
                tr_v2 += v_mat[i * 32 + k] * v_mat[k * 32 + i];
                tr_vtv += v_mat[i * 32 + k] * v_mat[i * 32 + k];
            }
        }

        rows.push(TransferMatrixRow {
            beta: clean_zero(beta),
            max_entry_v: clean_zero(norm_v),
            asymmetry_ratio_v: clean_zero(asym / norm_v),
            trace_v_sq_over_vtv: clean_zero(tr_v2 / tr_vtv),
            min_eigenvalue_t2: clean_zero(min_eig),
            max_eigenvalue_t2: clean_zero(max_eig),
            min_over_max_eigenvalue_t2: clean_zero(min_eig / max_eig),
            t2_positive_semidefinite: min_eig >= -1e-10 * max_eig,
        });
    }
    rows
}

/// Binary octahedral subgroup `2O` (`|G| = 48`), an exact spherical 7-design on `S^3`.
fn build_binary_octahedral_group() -> Vec<[f64; 4]> {
    let mut elems = Vec::with_capacity(48);
    for idx in 0..4 {
        for s in [-1.0_f64, 1.0_f64] {
            let mut q = [0.0_f64; 4];
            q[idx] = s;
            elems.push(q);
        }
    }
    for s0 in [-0.5_f64, 0.5_f64] {
        for s1 in [-0.5_f64, 0.5_f64] {
            for s2 in [-0.5_f64, 0.5_f64] {
                for s3 in [-0.5_f64, 0.5_f64] {
                    elems.push([s0, s1, s2, s3]);
                }
            }
        }
    }
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    for i in 0..4 {
        for j in (i + 1)..4 {
            for si in [-inv_s2, inv_s2] {
                for sj in [-inv_s2, inv_s2] {
                    let mut q = [0.0_f64; 4];
                    q[i] = si;
                    q[j] = sj;
                    elems.push(q);
                }
            }
        }
    }
    assert_eq!(elems.len(), 48);
    elems
}

fn quat_mul(a: [f64; 4], b: [f64; 4]) -> [f64; 4] {
    [
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    ]
}

fn quat_conj(a: [f64; 4]) -> [f64; 4] {
    [a[0], -a[1], -a[2], -a[3]]
}

fn quat_adj_rot(q: [f64; 4]) -> [[f64; 3]; 3] {
    let [w, x, y, z] = q;
    [
        [
            1.0 - 2.0 * (y * y + z * z),
            2.0 * (x * y - w * z),
            2.0 * (x * z + w * y),
        ],
        [
            2.0 * (x * y + w * z),
            1.0 - 2.0 * (x * x + z * z),
            2.0 * (y * z - w * x),
        ],
        [
            2.0 * (x * z - w * y),
            2.0 * (y * z + w * x),
            1.0 - 2.0 * (x * x + y * y),
        ],
    ]
}

/// Exact binary-octahedral (`2O`, order 48, exact spin-1 Peter-Weyl orthogonality) evaluation of
/// the gauge-invariant Orbit II adjoint-baryon expectation on the minimal three-crossing-triangle
/// subcomplex `(u, v, w_1), (u, v, w_2), (u, v, w_3)` sharing the crossing link `(u, v)`.
/// With mirror paths `P_i : w_i -> w_0` in `s = 0` and
/// `F = (1 / sqrt(6)) eps_{abc} eps_{def} R^{adj}(U_{v w_1} P_1)_{ad} R^{adj}(U_{v w_2} P_2)_{be} R^{adj}(U_{v w_3} P_3)_{cf}`,
/// `det R^{adj}(U_{uv}^{-1}) = 1` and `R^{adj}(P_i)^T R^{adj}(P_i) = I_3` cancel `U_{uv}` and `P_i`
/// identically, yielding `<Theta_II(F) F> = (1/6) * 6 * 6 * I_{00}^3 = 6 * I_{00}^3 = (2/9)(c_1/c_0)^3`.
fn audit_orbit_two_adjoint_baryon() -> (f64, Vec<AdjointBaryonRow>) {
    let group = build_binary_octahedral_group();
    let rots: Vec<[[f64; 3]; 3]> = group.iter().map(|&q| quat_adj_rot(q)).collect();

    let mut orth_err = 0.0_f64;
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                for d in 0..3 {
                    let sum: f64 = rots.iter().map(|r| r[a][b] * r[c][d]).sum();
                    let val = sum / 48.0;
                    let expected = if a == c && b == d { 1.0 / 3.0 } else { 0.0 };
                    orth_err = orth_err.max((val - expected).abs());
                }
            }
        }
    }

    let couplings = [
        (1.0_f64, 0.0_f64),
        (0.5, 1.5),
        (1.0, -1.0),
        (1.0, -2.0),
        (0.0, -2.0),
        (-1.0, 0.0),
    ];
    let mut rows = Vec::with_capacity(couplings.len());
    for (bf, ba) in couplings {
        let weight = |q: [f64; 4]| -> f64 {
            let ct = q[0];
            (bf * ct + ba * (4.0 * ct * ct - 1.0) / 3.0).exp()
        };
        let z1: f64 = group.iter().map(|&g| weight(g)).sum::<f64>() / 48.0;
        let c1_ratio: f64 = group
            .iter()
            .enumerate()
            .map(|(i, &g)| weight(g) * (rots[i][0][0] + rots[i][1][1] + rots[i][2][2]))
            .sum::<f64>()
            / (48.0 * 3.0 * z1);

        let mut direct_i00 = 0.0_f64;
        for (ia, &a) in group.iter().enumerate() {
            let a_inv = quat_conj(a);
            for (ib, &b) in group.iter().enumerate() {
                let u = quat_mul(b, a_inv);
                direct_i00 += weight(u) * rots[ia][0][0] * rots[ib][0][0];
            }
        }
        direct_i00 /= 48.0 * 48.0 * z1;
        let exp_direct = 6.0 * direct_i00.powi(3);
        let exp_formula = (2.0 / 9.0) * c1_ratio.powi(3);
        rows.push(AdjointBaryonRow {
            beta_fundamental: clean_zero(bf),
            beta_adjoint: clean_zero(ba),
            c1_over_c0_2o: clean_zero(c1_ratio),
            direct_link_integral_i00: clean_zero(direct_i00),
            expectation_direct: clean_zero(exp_direct),
            expectation_character_formula: clean_zero(exp_formula),
            formula_residual: clean_zero((exp_direct - exp_formula).abs()),
            orbit_two_rp_violated: exp_direct < -1e-12,
        });
    }
    (clean_zero(orth_err), rows)
}

fn su2_chars_midpoint<F: Fn(f64) -> f64>(weight_fn: F, n_max: usize, quad_n: usize) -> Vec<f64> {
    let h = PI / (quad_n as f64);
    let mut thetas = Vec::with_capacity(quad_n);
    let mut ws = Vec::with_capacity(quad_n);
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        thetas.push(th);
        ws.push(weight_fn(th));
    }
    let c0 = (2.0 / PI)
        * h
        * thetas
            .iter()
            .zip(ws.iter())
            .map(|(&th, &w)| w * th.sin().powi(2))
            .sum::<f64>();
    let mut out = Vec::with_capacity(n_max + 1);
    for n in 0..=n_max {
        let val = (2.0 / PI)
            * h
            * thetas
                .iter()
                .zip(ws.iter())
                .map(|(&th, &w)| w * (((n + 1) as f64) * th).sin() * th.sin())
                .sum::<f64>()
            / ((n + 1) as f64);
        out.push(val / c0);
    }
    out
}

fn audit_action_characters(quad_n: usize) -> Vec<ActionCharacterAuditRow> {
    let mut rows = Vec::new();
    let mut push_row = |name: &str, beta: f64, cs: Vec<f64>| {
        let mut min_c = f64::INFINITY;
        let mut first_neg: Option<(usize, f64)> = None;
        for (n, &c) in cs.iter().enumerate() {
            min_c = min_c.min(c);
            if first_neg.is_none() && c < -1e-10 {
                first_neg = Some((n, c));
            }
        }
        rows.push(ActionCharacterAuditRow {
            action_name: name.to_string(),
            beta: clean_zero(beta),
            c_half_over_c0: clean_zero(cs[1]),
            c_one_over_c0: clean_zero(cs[2]),
            c_three_halves_over_c0: clean_zero(cs[3]),
            c_two_over_c0: clean_zero(cs[4]),
            min_character_ratio: clean_zero(min_c),
            first_negative_twice_spin: first_neg.map(|(n, _)| n),
            first_negative_ratio: first_neg.map(|(_, v)| clean_zero(v)),
            orbit_one_rp_holds: true,
            orbit_two_c_nonneg_holds: first_neg.is_none(),
        });
    };

    // Positive controls: Wilson and Heat-Kernel
    for &beta in &[1.0_f64, 2.0_f64] {
        let cs_w = su2_chars_midpoint(|th| (beta * th.cos()).exp(), 10, quad_n);
        push_row("wilson", beta, cs_w);
    }
    let cs_hk: Vec<f64> = (0..=10)
        .map(|n| (-((n * (n + 2)) as f64) / (2.0 * 1.0)).exp())
        .collect();
    push_row("heat_kernel", 1.0, cs_hk);

    // Negative adjoint (1, -1)
    let cs_neg_adj = su2_chars_midpoint(
        |th| {
            let c = th.cos();
            (1.0 * c - 1.0 * (4.0 * c * c - 1.0) / 3.0).exp()
        },
        10,
        quad_n,
    );
    push_row("negative_adjoint_1_minus1", 1.0, cs_neg_adj);

    // Strict positive-plaquette action 1_{cos theta >= 0} exp(beta cos theta)
    for &beta in &[0.0_f64, 0.5, 1.0, 2.0, 4.0] {
        let cs_pp = su2_chars_midpoint(
            |th| {
                let c = th.cos();
                if c >= 0.0 {
                    (beta * c).exp()
                } else {
                    0.0
                }
            },
            10,
            quad_n,
        );
        push_row("strict_positive_plaquette", beta, cs_pp);
    }

    // Manton action exp(-beta theta^2 / 2)
    for &beta in &[0.5_f64, 1.0, 2.0] {
        let cs_m = su2_chars_midpoint(|th| (-0.5 * beta * th * th).exp(), 10, quad_n);
        push_row("manton", beta, cs_m);
    }
    rows
}

pub fn run_d4_reflection_positivity_audit(smoke: bool) -> D4ReflectionPositivityAudit {
    let roots = d4_roots();
    let sites = local_d4_neighborhood();

    let mut links = BTreeSet::new();
    let mut tris = BTreeSet::new();
    let mut squares = BTreeSet::new();

    for &v in &sites {
        for &r in &roots {
            let mut e = [v, add4(v, r)];
            e.sort();
            links.insert(e);
        }
        for i in 0..roots.len() {
            for j in (i + 1)..roots.len() {
                let dp = dot4(roots[i], roots[j]);
                if dp == 1 {
                    let mut tri = [v, add4(v, roots[i]), add4(v, roots[j])];
                    tri.sort();
                    tris.insert(tri);
                } else if dp == 0 {
                    let mut sq = [
                        v,
                        add4(v, roots[i]),
                        add4(v, roots[j]),
                        add4(v, add4(roots[i], roots[j])),
                    ];
                    sq.sort();
                    squares.insert(sq);
                }
            }
        }
    }

    // Exhaustive check across all 24 W(F_4) reflection normals.
    let normals = wf4_reflection_normals();
    let mut orbit_one_count = 0_usize;
    let mut orbit_two_count = 0_usize;
    let mut all_midplane_obstructed = true;
    let mut all_orbit_one_zero_crossings = true;
    let mut all_orbit_two_self_reflected = true;

    for &(label, normal) in &normals {
        let mid_twice = if label == "orbit_1_body_diagonal" {
            2_i64
        } else {
            1_i64
        };
        let mid_row = audit_hyperplane(label, normal, mid_twice, &sites, &links, &tris, &squares);
        if mid_row.preserves_d4 {
            all_midplane_obstructed = false;
        }
        let zero_row = audit_hyperplane(label, normal, 0, &sites, &links, &tris, &squares);
        if label.starts_with("orbit_1") {
            orbit_one_count += 1;
            if !zero_row.preserves_d4
                || !zero_row.contains_d4_site
                || zero_row.links_cross_self != 0
                || zero_row.links_cross_nonself != 0
                || zero_row.triangles_cross_self != 0
                || zero_row.triangles_cross_nonself != 0
            {
                all_orbit_one_zero_crossings = false;
            }
        } else {
            orbit_two_count += 1;
            if !zero_row.preserves_d4
                || !zero_row.contains_d4_site
                || zero_row.links_cross_nonself != 0
                || zero_row.triangles_cross_nonself != 0
                || zero_row.triangles_cross_self == 0
            {
                all_orbit_two_self_reflected = false;
            }
        }
    }

    let representative_specs: &[(&str, [i64; 4], i64)] = &[
        ("orbit_1_coord_site", [1, 0, 0, 0], 0),
        ("orbit_1_coord_midplane", [1, 0, 0, 0], 1),
        ("orbit_1_body_site", [1, 1, 1, 1], 0),
        ("orbit_1_body_midplane", [1, 1, 1, 1], 2),
        ("orbit_2_short_site_0", [1, 1, 0, 0], 0),
        ("orbit_2_short_midplane", [1, 1, 0, 0], 1),
        ("orbit_2_short_site_1", [1, 1, 0, 0], 2),
    ];
    let representative_hyperplanes = representative_specs
        .iter()
        .map(|&(label, normal, off)| {
            audit_hyperplane(label, normal, off, &sites, &links, &tris, &squares)
        })
        .collect();

    let orbit_two_cube_geometry = verify_orbit_two_cube(&roots);
    let d3_transfer_matrix_rows = audit_d3_transfer_matrices(&[0.2, 0.5, 1.0, -0.5]);
    let (binary_octahedral_orthogonality_error, orbit_two_adjoint_baryon_rows) =
        audit_orbit_two_adjoint_baryon();
    let quad_n = if smoke { 400 } else { 800 };
    let action_character_audit_rows = audit_action_characters(quad_n);

    D4ReflectionPositivityAudit {
        total_wf4_reflection_normals: normals.len(),
        orbit_one_normal_count: orbit_one_count,
        orbit_two_normal_count: orbit_two_count,
        all_24_normals_midplane_obstructed: all_midplane_obstructed,
        all_12_orbit_one_zero_crossings: all_orbit_one_zero_crossings,
        all_12_orbit_two_self_reflected_triangles: all_orbit_two_self_reflected,
        representative_hyperplanes,
        orbit_two_cube_geometry,
        d3_transfer_matrix_rows,
        binary_octahedral_orthogonality_error,
        orbit_two_adjoint_baryon_rows,
        action_character_audit_rows,
    }
}
