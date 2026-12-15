use nalgebra::DMatrix;
use serde::Serialize;
use std::collections::BTreeMap;
use std::f64::consts::PI;

fn dot4i(u: [i64; 4], v: [i64; 4]) -> i64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

fn dot4(u: [f64; 4], v: [f64; 4]) -> f64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

fn sub4(u: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    [u[0] - v[0], u[1] - v[1], u[2] - v[2], u[3] - v[3]]
}

fn add4(u: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    [u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3]]
}

fn scale4(u: [f64; 4], s: f64) -> [f64; 4] {
    [u[0] * s, u[1] * s, u[2] * s, u[3] * s]
}

fn norm4(u: [f64; 4]) -> f64 {
    dot4(u, u).sqrt()
}

fn tri_area4(a: [f64; 4], b: [f64; 4], c: [f64; 4]) -> f64 {
    let u = sub4(b, a);
    let v = sub4(c, a);
    0.5 * (dot4(u, u) * dot4(v, v) - dot4(u, v).powi(2))
        .max(0.0)
        .sqrt()
}

fn tet_vol4(a: [f64; 4], b: [f64; 4], c: [f64; 4], d: [f64; 4]) -> f64 {
    let e = [sub4(b, a), sub4(c, a), sub4(d, a)];
    let g00 = dot4(e[0], e[0]);
    let g01 = dot4(e[0], e[1]);
    let g02 = dot4(e[0], e[2]);
    let g11 = dot4(e[1], e[1]);
    let g12 = dot4(e[1], e[2]);
    let g22 = dot4(e[2], e[2]);
    let det = g00 * (g11 * g22 - g12 * g12) - g01 * (g01 * g22 - g12 * g02)
        + g02 * (g01 * g12 - g11 * g02);
    det.max(0.0).sqrt() / 6.0
}

pub struct Cell24Boundary {
    pub vertices: Vec<[i64; 4]>,
    pub edges: Vec<[usize; 2]>,
    pub faces: Vec<[usize; 3]>,
    pub cells: Vec<Vec<usize>>,
    pub cell_faces: Vec<Vec<usize>>,
    pub face_to_cells: Vec<[usize; 2]>,
    pub edge_index: BTreeMap<[usize; 2], usize>,
    pub d0: DMatrix<f64>,
    pub d1: DMatrix<f64>,
}

pub struct Cell24Geometry {
    pub eps: f64,
    pub positions: Vec<[f64; 4]>,
    pub edge_len: Vec<f64>,
    pub dual_e_areas: Vec<f64>,
    pub face_area: Vec<f64>,
    pub star0: Vec<f64>,
    pub star1: Vec<f64>,
    pub star2: Vec<f64>,
    pub total_int_r: f64,
    pub mean_r: f64,
    pub vertex_r: Vec<f64>,
}

impl Cell24Boundary {
    pub fn build() -> Self {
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
        let mut edges = Vec::with_capacity(96);
        let mut edge_index = BTreeMap::new();
        for i in 0..24 {
            for j in (i + 1)..24 {
                if dot4i(vertices[i], vertices[j]) == 1 {
                    let idx = edges.len();
                    edges.push([i, j]);
                    edge_index.insert([i, j], idx);
                }
            }
        }
        let mut faces = Vec::with_capacity(96);
        let mut face_index = BTreeMap::new();
        for i in 0..24 {
            for j in (i + 1)..24 {
                if dot4i(vertices[i], vertices[j]) != 1 {
                    continue;
                }
                for k in (j + 1)..24 {
                    if dot4i(vertices[i], vertices[k]) == 1 && dot4i(vertices[j], vertices[k]) == 1
                    {
                        let idx = faces.len();
                        faces.push([i, j, k]);
                        face_index.insert([i, j, k], idx);
                    }
                }
            }
        }
        let mut hyperplanes: Vec<([i64; 4], i64)> = Vec::with_capacity(24);
        for axis in 0..4 {
            for &sign in &[1_i64, -1_i64] {
                let mut n = [0_i64; 4];
                n[axis] = sign;
                hyperplanes.push((n, 1));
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
        let mut cell_faces = Vec::with_capacity(24);
        let mut f2c_vec = vec![Vec::new(); 96];
        for (ci, (normal, rhs)) in hyperplanes.into_iter().enumerate() {
            let cv: Vec<usize> = (0..24)
                .filter(|&v| dot4i(normal, vertices[v]) == rhs)
                .collect();
            assert_eq!(cv.len(), 6);
            let mut cf = Vec::with_capacity(8);
            for a in 0..6 {
                for b in (a + 1)..6 {
                    for c in (b + 1)..6 {
                        if let Some(&fi) = face_index.get(&[cv[a], cv[b], cv[c]]) {
                            cf.push(fi);
                            f2c_vec[fi].push(ci);
                        }
                    }
                }
            }
            assert_eq!(cf.len(), 8);
            cells.push(cv);
            cell_faces.push(cf);
        }
        let face_to_cells: Vec<[usize; 2]> = f2c_vec.into_iter().map(|v| [v[0], v[1]]).collect();

        let mut d0 = DMatrix::<f64>::zeros(96, 24);
        for (ei, &[i, j]) in edges.iter().enumerate() {
            d0[(ei, i)] = -1.0;
            d0[(ei, j)] = 1.0;
        }
        let mut d1 = DMatrix::<f64>::zeros(96, 96);
        for (fi, &[i, j, k]) in faces.iter().enumerate() {
            d1[(fi, edge_index[&[i, j]])] = 1.0;
            d1[(fi, edge_index[&[i, k]])] = -1.0;
            d1[(fi, edge_index[&[j, k]])] = 1.0;
        }
        Self {
            vertices,
            edges,
            faces,
            cells,
            cell_faces,
            face_to_cells,
            edge_index,
            d0,
            d1,
        }
    }

    pub fn build_geometry(&self, eps: f64) -> Cell24Geometry {
        let ep = eps.exp();
        let em = (-eps).exp();
        let raw_pos: Vec<[f64; 4]> = self
            .vertices
            .iter()
            .map(|v| {
                [
                    ep * v[0] as f64,
                    ep * v[1] as f64,
                    em * v[2] as f64,
                    em * v[3] as f64,
                ]
            })
            .collect();

        let compute_vols = |pos: &[[f64; 4]]| -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
            let edge_mid: Vec<[f64; 4]> = self
                .edges
                .iter()
                .map(|&[a, b]| scale4(add4(pos[a], pos[b]), 0.5))
                .collect();
            let face_bar: Vec<[f64; 4]> = self
                .faces
                .iter()
                .map(|&[a, b, c]| scale4(add4(add4(pos[a], pos[b]), pos[c]), 1.0 / 3.0))
                .collect();
            let cell_bar: Vec<[f64; 4]> = self
                .cells
                .iter()
                .map(|cv| {
                    let mut acc = [0.0; 4];
                    for &v in cv {
                        acc = add4(acc, pos[v]);
                    }
                    scale4(acc, 1.0 / 6.0)
                })
                .collect();
            let mut c_vols = vec![0.0; 24];
            let mut d0_vols = vec![0.0; 24];
            let mut d1_areas = vec![0.0; 96];
            for (ci, cf) in self.cell_faces.iter().enumerate() {
                let bc = cell_bar[ci];
                for &fi in cf {
                    let bf = face_bar[fi];
                    let [v0, v1, v2] = self.faces[fi];
                    for &[a, b] in &[[v0, v1], [v0, v2], [v1, v2]] {
                        let ei = self.edge_index[&[a, b]];
                        let me = edge_mid[ei];
                        let va = tet_vol4(bc, bf, me, pos[a]);
                        let vb = tet_vol4(bc, bf, me, pos[b]);
                        c_vols[ci] += va + vb;
                        d0_vols[a] += va;
                        d0_vols[b] += vb;
                        d1_areas[ei] += tri_area4(bc, bf, me);
                    }
                }
            }
            let d2_lens: Vec<f64> = (0..96)
                .map(|fi| {
                    let [c0, c1] = self.face_to_cells[fi];
                    let bf = face_bar[fi];
                    norm4(sub4(cell_bar[c0], bf)) + norm4(sub4(cell_bar[c1], bf))
                })
                .collect();
            (c_vols, d0_vols, d1_areas, d2_lens)
        };

        let (raw_cv, _, _, _) = compute_vols(&raw_pos);
        let raw_sum: f64 = raw_cv.iter().sum();
        let scale = (32.0 / raw_sum).cbrt();
        let pos: Vec<[f64; 4]> = raw_pos.iter().map(|&p| scale4(p, scale)).collect();
        let (_, star0, dual_e_areas, dual_f_lens) = compute_vols(&pos);

        let edge_len: Vec<f64> = self
            .edges
            .iter()
            .map(|&[a, b]| norm4(sub4(pos[b], pos[a])))
            .collect();
        let face_area: Vec<f64> = self
            .faces
            .iter()
            .map(|&[a, b, c]| tri_area4(pos[a], pos[b], pos[c]))
            .collect();
        let star1: Vec<f64> = (0..96).map(|e| dual_e_areas[e] / edge_len[e]).collect();
        let star2: Vec<f64> = (0..96).map(|f| dual_f_lens[f] / face_area[f]).collect();

        let mut edge_ang_sum = vec![0.0; 96];
        for (ci, cv) in self.cells.iter().enumerate() {
            for a in 0..6 {
                for b in (a + 1)..6 {
                    if let Some(&ei) = self.edge_index.get(&[cv[a], cv[b]]) {
                        let [va, vb] = self.edges[ei];
                        let u_e = scale4(sub4(pos[vb], pos[va]), 1.0 / edge_len[ei]);
                        let mut trs = Vec::with_capacity(2);
                        for &fi in &self.cell_faces[ci] {
                            let fv = self.faces[fi];
                            if fv.contains(&va) && fv.contains(&vb) {
                                let vc = fv.into_iter().find(|&x| x != va && x != vb).unwrap();
                                let w = sub4(pos[vc], pos[va]);
                                let perp = sub4(w, scale4(u_e, dot4(w, u_e)));
                                trs.push(scale4(perp, 1.0 / norm4(perp)));
                            }
                        }
                        edge_ang_sum[ei] += dot4(trs[0], trs[1]).clamp(-1.0, 1.0).acos();
                    }
                }
            }
        }
        let edge_def: Vec<f64> = edge_ang_sum.iter().map(|&s| 2.0 * PI - s).collect();
        let total_int_r: f64 = (0..96).map(|e| 2.0 * edge_len[e] * edge_def[e]).sum();
        let mut vert_int_r = vec![0.0; 24];
        for (ei, &[a, b]) in self.edges.iter().enumerate() {
            let c = edge_len[ei] * edge_def[ei];
            vert_int_r[a] += c;
            vert_int_r[b] += c;
        }
        let vertex_r: Vec<f64> = (0..24).map(|v| vert_int_r[v] / star0[v]).collect();

        Cell24Geometry {
            eps,
            positions: pos,
            edge_len,
            dual_e_areas,
            face_area,
            star0,
            star1,
            star2,
            total_int_r,
            mean_r: total_int_r / 32.0,
            vertex_r,
        }
    }
}

pub fn bosonic_mode_entropy(nu: f64) -> f64 {
    let np = nu + 0.5;
    let nm = (nu - 0.5).max(0.0);
    let t1 = if np > 1e-15 { np * np.ln() } else { 0.0 };
    let t2 = if nm > 1e-15 { nm * nm.ln() } else { 0.0 };
    t1 - t2
}

pub fn symplectic_eigs(x: &DMatrix<f64>, p: &DMatrix<f64>) -> Vec<f64> {
    let n = x.nrows();
    if n == 0 {
        return Vec::new();
    }
    let xs = 0.5 * (x + x.transpose());
    let ps = 0.5 * (p + p.transpose());
    let ex = xs.symmetric_eigen();
    let mut x_half = DMatrix::<f64>::zeros(n, n);
    for k in 0..n {
        let lam = ex.eigenvalues[k].max(1e-15).sqrt();
        let col = ex.eigenvectors.column(k);
        x_half += lam * (&col * col.transpose());
    }
    let m = &x_half * &ps * &x_half;
    let ms = 0.5 * (&m + m.transpose());
    let mut nus: Vec<f64> = ms
        .symmetric_eigenvalues()
        .iter()
        .map(|&v| v.max(0.25).sqrt())
        .collect();
    nus.sort_by(|a, b| a.total_cmp(b));
    nus
}

#[derive(Debug, Clone, Serialize)]
pub struct Cell24GaugeCutRow {
    pub eps: f64,
    pub mean_r: f64,
    pub cut_dual_area: f64,
    pub n_edges_a: usize,
    pub n_faces_a: usize,
    pub n_bulk_modes: usize,
    pub n_interior_gauss_null: usize,
    pub n_boundary_vertices: usize,
    pub n_edge_center_modes: usize,
    pub min_symplectic_nu_bulk: f64,
    pub s_bulk_maxwell: f64,
    pub half_log_det_sigma_edge: f64,
    pub s_edge_diff_2pi_e: f64,
    pub s_edge_compact_g01: f64,
    pub half_log_det_boundary_lap: f64,
    pub kabat_hk_boundary_t01: f64,
    pub s_scalar_ref_m001: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Cubic3DModeRow {
    pub l_size: usize,
    pub s_maxwell_bulk_per_site: f64,
    pub two_s_scalar_per_site: f64,
    pub s_maxwell_bulk_vs_2scalar_rel_diff: f64,
    pub s_edge_half_log_det_per_site: f64,
    pub boundary_lap_half_log_det_per_site: f64,
    pub sigma_edge_over_sqrt_lam_low_k: f64,
    pub sigma_edge_over_lam_low_k: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EllipticEdgeCheckRow {
    pub l_size: usize,
    pub k_index: usize,
    pub lam_par: f64,
    pub exact_lattice_sigma: f64,
    pub elliptic_formula_sigma: f64,
    pub asymp_log_formula: f64,
    pub rel_err_vs_elliptic: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MutualInformationRow {
    pub l_size: usize,
    pub buffer_d: usize,
    pub i_maxwell_bulk_per_site: f64,
    pub i_maxwell_edge_per_site: f64,
    pub i_maxwell_total_per_site: f64,
    pub two_i_scalar_per_site: f64,
    pub ratio_total_over_2scalar: f64,
    pub ratio_bulk_over_2scalar: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DonnellyWallAudit {
    pub cell24_ball_cut: Vec<Cell24GaugeCutRow>,
    pub cell24_hemisphere_cut: Vec<Cell24GaugeCutRow>,
    pub cell24_hemisphere_ds_bulk_darea: f64,
    pub cell24_hemisphere_ds_edge_darea: f64,
    pub cell24_hemisphere_ds_scalar_darea: f64,
    pub cell24_hemisphere_d2s_bulk_deps2: f64,
    pub cell24_hemisphere_d2s_edge_deps2: f64,
    pub cell24_ball_ds_bulk_darea: f64,
    pub cell24_ball_ds_edge_darea: f64,
    pub cubic_3d_fourier_scaling: Vec<Cubic3DModeRow>,
    pub elliptic_edge_verification: Vec<EllipticEdgeCheckRow>,
    pub mutual_information_maxwell_vs_2scalar: Vec<MutualInformationRow>,
}

fn full_coboundary_split(c_a: &DMatrix<f64>) -> (DMatrix<f64>, DMatrix<f64>, DMatrix<f64>, usize) {
    let nf_a = c_a.nrows();
    let ne_a = c_a.ncols();
    let gram = c_a.transpose() * c_a;
    let gram_sym = 0.5 * (&gram + gram.transpose());
    let eig = gram_sym.symmetric_eigen();

    let mut pos_idx = Vec::new();
    let mut null_idx = Vec::new();
    for k in 0..ne_a {
        if eig.eigenvalues[k] > 1e-9 {
            pos_idx.push(k);
        } else {
            null_idx.push(k);
        }
    }
    let rank = pos_idx.len();
    let kdim = null_idx.len();

    let mut q_proj = DMatrix::<f64>::zeros(rank, nf_a);
    let mut p_proj = DMatrix::<f64>::zeros(rank, ne_a);
    for (a, &k) in pos_idx.iter().enumerate() {
        let sigma = eig.eigenvalues[k].sqrt();
        let v_col = eig.eigenvectors.column(k);
        let u_col = (c_a * &v_col) / sigma;
        let inv_sqrt_s = 1.0 / sigma.sqrt();
        for fi in 0..nf_a {
            q_proj[(a, fi)] = inv_sqrt_s * u_col[fi];
        }
        for ei in 0..ne_a {
            p_proj[(a, ei)] = inv_sqrt_s * v_col[ei];
        }
    }

    let mut v0_proj = DMatrix::<f64>::zeros(kdim, ne_a);
    for (a, &k) in null_idx.iter().enumerate() {
        let v_col = eig.eigenvectors.column(k);
        for ei in 0..ne_a {
            v0_proj[(a, ei)] = v_col[ei];
        }
    }
    (q_proj, p_proj, v0_proj, rank)
}

fn analyze_cell24_maxwell_cut(
    c: &Cell24Boundary,
    g: &Cell24Geometry,
    in_a: &[bool; 24],
) -> Cell24GaugeCutRow {
    let mut td1 = DMatrix::<f64>::zeros(96, 96);
    for f in 0..96 {
        let s2 = g.star2[f].sqrt();
        for e in 0..96 {
            let v = c.d1[(f, e)];
            if v != 0.0 {
                td1[(f, e)] = s2 * v / g.star1[e].sqrt();
            }
        }
    }
    let l1_coex = td1.transpose() * &td1;
    let l1_sym = 0.5 * (&l1_coex + l1_coex.transpose());
    let eig = l1_sym.symmetric_eigen();

    let mut l_half = DMatrix::<f64>::zeros(96, 96);
    let mut l_mhalf = DMatrix::<f64>::zeros(96, 96);
    let mut coex_rank = 0usize;
    for k in 0..96 {
        let lam = eig.eigenvalues[k];
        if lam > 1e-9 {
            coex_rank += 1;
            let col = eig.eigenvectors.column(k);
            let outer = &col * col.transpose();
            l_half += lam.sqrt() * &outer;
            l_mhalf += (1.0 / lam.sqrt()) * &outer;
        }
    }
    assert_eq!(coex_rank, 73);

    let mut s1_half = DMatrix::<f64>::zeros(96, 96);
    let mut s1_mhalf = DMatrix::<f64>::zeros(96, 96);
    for e in 0..96 {
        s1_half[(e, e)] = g.star1[e].sqrt();
        s1_mhalf[(e, e)] = 1.0 / g.star1[e].sqrt();
    }
    let g_ee = 0.5 * &s1_half * &l_half * &s1_half;
    let g_aa = 0.5 * &s1_mhalf * &l_mhalf * &s1_mhalf;
    let g_bb = &c.d1 * &g_aa * c.d1.transpose();

    let mut edges_a = Vec::new();
    let mut cut_edges = Vec::new();
    let mut is_bdry_v = [false; 24];
    for (ei, &[u, v]) in c.edges.iter().enumerate() {
        if in_a[u] && in_a[v] {
            edges_a.push(ei);
        } else if in_a[u] != in_a[v] {
            cut_edges.push(ei);
            if in_a[u] {
                is_bdry_v[u] = true;
            }
            if in_a[v] {
                is_bdry_v[v] = true;
            }
        }
    }
    let faces_a: Vec<usize> = (0..96)
        .filter(|&fi| {
            let [u, v, w] = c.faces[fi];
            in_a[u] && in_a[v] && in_a[w]
        })
        .collect();
    let bdry_verts: Vec<usize> = (0..24).filter(|&v| is_bdry_v[v]).collect();
    let cut_dual_area: f64 = cut_edges.iter().map(|&ei| g.dual_e_areas[ei]).sum();

    let nf_a = faces_a.len();
    let ne_a = edges_a.len();
    let mut c_a = DMatrix::<f64>::zeros(nf_a, ne_a);
    for (ri, &fi) in faces_a.iter().enumerate() {
        for (ci, &ei) in edges_a.iter().enumerate() {
            c_a[(ri, ci)] = c.d1[(fi, ei)];
        }
    }
    let (q_proj, p_proj, v0_proj, rank) = full_coboundary_split(&c_a);
    let kdim = ne_a - rank;

    let g_ee_a = DMatrix::<f64>::from_fn(ne_a, ne_a, |r, col| g_ee[(edges_a[r], edges_a[col])]);
    let g_bb_a = DMatrix::<f64>::from_fn(nf_a, nf_a, |r, col| g_bb[(faces_a[r], faces_a[col])]);

    let x_bulk = &q_proj * &g_bb_a * q_proj.transpose();
    let p_pp = &p_proj * &g_ee_a * p_proj.transpose();
    let p_zz = &v0_proj * &g_ee_a * v0_proj.transpose();
    let p_pz = &p_proj * &g_ee_a * v0_proj.transpose();

    let p_zz_sym = 0.5 * (&p_zz + p_zz.transpose());
    let eig_z = p_zz_sym.symmetric_eigen();
    let mut n_null = 0usize;
    let mut n_pos = 0usize;
    let mut p_zz_pinv = DMatrix::<f64>::zeros(kdim, kdim);
    for k in 0..kdim {
        let lam = eig_z.eigenvalues[k];
        if lam > 1e-10 {
            n_pos += 1;
            let col = eig_z.eigenvectors.column(k);
            p_zz_pinv += (1.0 / lam) * (&col * col.transpose());
        } else {
            n_null += 1;
        }
    }
    assert_eq!(n_pos, bdry_verts.len() - 1);

    let p_bulk_cond = &p_pp - &p_pz * &p_zz_pinv * p_pz.transpose();
    let nus = symplectic_eigs(&x_bulk, &p_bulk_cond);
    let min_nu = nus.first().copied().unwrap_or(0.5);
    let s_bulk: f64 = nus.iter().map(|&nu| bosonic_mode_entropy(nu)).sum();

    let nb = bdry_verts.len();
    let mut b_cut = DMatrix::<f64>::zeros(nb, 96);
    for (bi, &v) in bdry_verts.iter().enumerate() {
        for &ei in &cut_edges {
            b_cut[(bi, ei)] = c.d0[(ei, v)];
        }
    }
    let sigma_edge = &b_cut * &g_ee * b_cut.transpose();
    let sigma_sym = 0.5 * (&sigma_edge + sigma_edge.transpose());
    let eig_edge = sigma_sym.symmetric_eigen();
    let edge_nz: Vec<f64> = eig_edge
        .eigenvalues
        .iter()
        .copied()
        .filter(|&v| v > 1e-10)
        .collect();
    assert_eq!(edge_nz.len(), nb - 1);
    let half_log_det_sigma_edge: f64 = 0.5 * edge_nz.iter().map(|&v| v.ln()).sum::<f64>();
    let s_edge_diff: f64 = 0.5
        * edge_nz
            .iter()
            .map(|&v| (2.0 * PI * std::f64::consts::E * v).ln())
            .sum::<f64>()
        - 0.5 * (nb as f64).ln();
    let g_coupling = 0.1_f64;
    let s_edge_compact_g01 = s_edge_diff - ((nb - 1) as f64) * g_coupling.ln();

    let mut bdry_idx_map = BTreeMap::new();
    for (bi, &v) in bdry_verts.iter().enumerate() {
        bdry_idx_map.insert(v, bi);
    }
    let mut l_bdry = DMatrix::<f64>::zeros(nb, nb);
    for (ei, &[u, v]) in c.edges.iter().enumerate() {
        if let (Some(&bu), Some(&bv)) = (bdry_idx_map.get(&u), bdry_idx_map.get(&v)) {
            let w = g.star1[ei] / (g.star0[u] * g.star0[v]).sqrt();
            l_bdry[(bu, bu)] += g.star1[ei] / g.star0[u];
            l_bdry[(bv, bv)] += g.star1[ei] / g.star0[v];
            l_bdry[(bu, bv)] -= w;
            l_bdry[(bv, bu)] -= w;
        }
    }
    let l_bdry_sym = 0.5 * (&l_bdry + l_bdry.transpose());
    let bdry_eigs: Vec<f64> = l_bdry_sym
        .symmetric_eigenvalues()
        .iter()
        .copied()
        .filter(|&v| v > 1e-9)
        .collect();
    let half_log_det_bdry_lap: f64 = 0.5 * bdry_eigs.iter().map(|&v| v.ln()).sum::<f64>();
    let kabat_hk_t01: f64 = bdry_eigs
        .iter()
        .map(|&lam| {
            let a = 0.1_f64.ln();
            let b = (50.0_f64 / lam.max(0.05)).ln().max(a + 4.0);
            let n_steps = 200;
            let h = (b - a) / (n_steps as f64);
            let mut sum = 0.0;
            for i in 0..=n_steps {
                let u = a + (i as f64) * h;
                let t = u.exp();
                let w = if i == 0 || i == n_steps {
                    1.0
                } else if i % 2 == 1 {
                    4.0
                } else {
                    2.0
                };
                sum += w * (-t * lam).exp();
            }
            -0.5 * sum * h / 3.0
        })
        .sum();

    let mut td0 = DMatrix::<f64>::zeros(96, 24);
    for e in 0..96 {
        let s1 = g.star1[e].sqrt();
        for v in 0..24 {
            let val = c.d0[(e, v)];
            if val != 0.0 {
                td0[(e, v)] = s1 * val / g.star0[v].sqrt();
            }
        }
    }
    let k_scalar = td0.transpose() * &td0 + DMatrix::<f64>::identity(24, 24) * 0.01;
    let ks_sym = 0.5 * (&k_scalar + k_scalar.transpose());
    let eks = ks_sym.symmetric_eigen();
    let mut xs_full = DMatrix::<f64>::zeros(24, 24);
    let mut ps_full = DMatrix::<f64>::zeros(24, 24);
    for k in 0..24 {
        let lam = eks.eigenvalues[k].max(1e-12);
        let col = eks.eigenvectors.column(k);
        let outer = &col * col.transpose();
        xs_full += (0.5 / lam.sqrt()) * &outer;
        ps_full += (0.5 * lam.sqrt()) * &outer;
    }
    let verts_a: Vec<usize> = (0..24).filter(|&v| in_a[v]).collect();
    let na = verts_a.len();
    let xa = DMatrix::<f64>::from_fn(na, na, |r, col| xs_full[(verts_a[r], verts_a[col])]);
    let pa = DMatrix::<f64>::from_fn(na, na, |r, col| ps_full[(verts_a[r], verts_a[col])]);
    let s_scalar: f64 = symplectic_eigs(&xa, &pa)
        .iter()
        .map(|&nu| bosonic_mode_entropy(nu))
        .sum();

    Cell24GaugeCutRow {
        eps: g.eps,
        mean_r: g.mean_r,
        cut_dual_area,
        n_edges_a: ne_a,
        n_faces_a: nf_a,
        n_bulk_modes: rank,
        n_interior_gauss_null: n_null,
        n_boundary_vertices: nb,
        n_edge_center_modes: n_pos,
        min_symplectic_nu_bulk: min_nu,
        s_bulk_maxwell: s_bulk,
        half_log_det_sigma_edge,
        s_edge_diff_2pi_e: s_edge_diff,
        s_edge_compact_g01,
        half_log_det_boundary_lap: half_log_det_bdry_lap,
        kabat_hk_boundary_t01: kabat_hk_t01,
        s_scalar_ref_m001: s_scalar,
    }
}

fn audit_cubic_3d_fourier_maxwell(l: usize) -> Cubic3DModeRow {
    let half = l / 2;
    let mut tot_s_maxwell_bulk = 0.0;
    let mut tot_s_scalar = 0.0;
    let mut tot_edge_half_log_det = 0.0;
    let mut tot_bdry_lap_half_log_det = 0.0;
    let mut low_k_sigma_over_sqrt = 0.0;
    let mut low_k_sigma_over_lam = 0.0;
    let mut min_lam_seen = f64::INFINITY;

    let mut dz = DMatrix::<f64>::zeros(l, l);
    for z in 0..l {
        dz[(z, z)] = -1.0;
        dz[(z, (z + 1) % l)] = 1.0;
    }
    let lz_mat = dz.transpose() * &dz;

    for nx in 0..l {
        for ny in 0..l {
            if nx == 0 && ny == 0 {
                continue;
            }
            let kx = 2.0 * PI * (nx as f64) / (l as f64);
            let ky = 2.0 * PI * (ny as f64) / (l as f64);
            let lam_par = 4.0 * (0.5 * kx).sin().powi(2) + 4.0 * (0.5 * ky).sin().powi(2);
            let s_lam = lam_par.sqrt();

            let k_sc = &lz_mat + DMatrix::<f64>::identity(l, l) * lam_par;
            let e_sc = k_sc.symmetric_eigen();
            let mut x_sc = DMatrix::<f64>::zeros(l, l);
            let mut p_sc = DMatrix::<f64>::zeros(l, l);
            for m in 0..l {
                let ev = e_sc.eigenvalues[m].max(1e-14);
                let col = e_sc.eigenvectors.column(m);
                let out = &col * col.transpose();
                x_sc += (0.5 / ev.sqrt()) * &out;
                p_sc += (0.5 * ev.sqrt()) * &out;
            }
            let x_sc_a = x_sc.view((0, 0), (half, half)).into_owned();
            let p_sc_a = p_sc.view((0, 0), (half, half)).into_owned();
            let s_sc: f64 = symplectic_eigs(&x_sc_a, &p_sc_a)
                .iter()
                .map(|&nu| bosonic_mode_entropy(nu))
                .sum();
            tot_s_scalar += s_sc;

            let mut d1 = DMatrix::<f64>::zeros(l, 2 * l);
            for z in 0..l {
                d1[(z, z)] = -1.0;
                d1[(z, (z + 1) % l)] = 1.0;
                d1[(z, l + z)] = -s_lam;
            }
            let l1_coex = d1.transpose() * &d1;
            let e_m = (0.5 * (&l1_coex + l1_coex.transpose())).symmetric_eigen();
            let mut g_ee = DMatrix::<f64>::zeros(2 * l, 2 * l);
            let mut g_aa = DMatrix::<f64>::zeros(2 * l, 2 * l);
            for m in 0..(2 * l) {
                let ev = e_m.eigenvalues[m];
                if ev > 1e-10 {
                    let col = e_m.eigenvectors.column(m);
                    let out = &col * col.transpose();
                    g_ee += (0.5 * ev.sqrt()) * &out;
                    g_aa += (0.5 / ev.sqrt()) * &out;
                }
            }
            let g_bb = &d1 * &g_aa * d1.transpose();

            let mut edges_a = Vec::with_capacity(2 * half - 1);
            for z in 0..half {
                edges_a.push(z);
            }
            for z in 0..(half - 1) {
                edges_a.push(l + z);
            }
            let nf_a = half - 1;
            let ne_a = edges_a.len();
            let mut c_a = DMatrix::<f64>::zeros(nf_a, ne_a);
            for fi in 0..nf_a {
                for (ci, &ei) in edges_a.iter().enumerate() {
                    c_a[(fi, ci)] = d1[(fi, ei)];
                }
            }
            let (qp, pp, v0, rank) = full_coboundary_split(&c_a);
            assert_eq!(rank, nf_a);
            let kdim = ne_a - rank;

            let g_ee_a = DMatrix::<f64>::from_fn(ne_a, ne_a, |r, c| g_ee[(edges_a[r], edges_a[c])]);
            let g_bb_a = DMatrix::<f64>::from_fn(nf_a, nf_a, |r, c| g_bb[(r, c)]);
            let xb = &qp * &g_bb_a * qp.transpose();
            let p_pp = &pp * &g_ee_a * pp.transpose();
            let p_zz = &v0 * &g_ee_a * v0.transpose();
            let p_pz = &pp * &g_ee_a * v0.transpose();
            let ez = (0.5 * (&p_zz + p_zz.transpose())).symmetric_eigen();
            let mut p_zz_pinv = DMatrix::<f64>::zeros(kdim, kdim);
            let mut n_pos = 0usize;
            for m in 0..kdim {
                let ev = ez.eigenvalues[m];
                if ev > 1e-10 {
                    n_pos += 1;
                    let col = ez.eigenvectors.column(m);
                    p_zz_pinv += (1.0 / ev) * (&col * col.transpose());
                }
            }
            assert_eq!(n_pos, 2);
            let p_cond = &p_pp - &p_pz * &p_zz_pinv * p_pz.transpose();
            let s_long_bulk: f64 = symplectic_eigs(&xb, &p_cond)
                .iter()
                .map(|&nu| bosonic_mode_entropy(nu))
                .sum();
            tot_s_maxwell_bulk += s_sc + s_long_bulk;

            let cut_idx = [l + half - 1, l + l - 1];
            let sig2 = DMatrix::<f64>::from_fn(2, 2, |r, c| g_ee[(cut_idx[r], cut_idx[c])]);
            let e_sig2 = (0.5 * (&sig2 + sig2.transpose())).symmetric_eigen();
            for &ev in e_sig2.eigenvalues.iter() {
                tot_edge_half_log_det += 0.5 * ev.max(1e-15).ln();
            }
            tot_bdry_lap_half_log_det += lam_par.ln();

            if lam_par < min_lam_seen {
                min_lam_seen = lam_par;
                let diag_sig = g_ee[(l + half - 1, l + half - 1)];
                low_k_sigma_over_sqrt = diag_sig / lam_par.sqrt();
                low_k_sigma_over_lam = diag_sig / lam_par;
            }
        }
    }

    let area = (2 * l * l) as f64;
    let s_max_area = tot_s_maxwell_bulk / area;
    let two_s_sc_area = (2.0 * tot_s_scalar) / area;
    let rel_diff = (s_max_area - two_s_sc_area).abs() / two_s_sc_area;

    Cubic3DModeRow {
        l_size: l,
        s_maxwell_bulk_per_site: s_max_area,
        two_s_scalar_per_site: two_s_sc_area,
        s_maxwell_bulk_vs_2scalar_rel_diff: rel_diff,
        s_edge_half_log_det_per_site: tot_edge_half_log_det / area,
        boundary_lap_half_log_det_per_site: tot_bdry_lap_half_log_det / area,
        sigma_edge_over_sqrt_lam_low_k: low_k_sigma_over_sqrt,
        sigma_edge_over_lam_low_k: low_k_sigma_over_lam,
    }
}

fn elliptic_k(m: f64) -> f64 {
    let mut a = 1.0;
    let mut b = (1.0 - m).sqrt();
    for _ in 0..30 {
        let an = 0.5 * (a + b);
        let bn = (a * b).sqrt();
        if (an - bn).abs() < 1e-15 * an {
            a = an;
            break;
        }
        a = an;
        b = bn;
    }
    PI / (2.0 * a)
}

fn audit_elliptic_edge_law() -> Vec<EllipticEdgeCheckRow> {
    let mut rows = Vec::new();
    for &l in &[16usize, 32, 64] {
        for &k in &[1usize, 2, 4] {
            let kx = 2.0 * PI * (k as f64) / (l as f64);
            let lam = 4.0 * (0.5 * kx).sin().powi(2);
            let mut sum = 0.0;
            for nz in 0..l {
                let kz = 2.0 * PI * (nz as f64) / (l as f64);
                let lz = 4.0 * (0.5 * kz).sin().powi(2);
                sum += lam / (lam + lz).sqrt();
            }
            let exact_l = sum / (2.0 * (l as f64));
            let m = 1.0 / (1.0 + 0.25 * lam);
            let ell = (lam / (2.0 * PI * (1.0 + 0.25 * lam).sqrt())) * elliptic_k(m);
            let asymp = (lam / (2.0 * PI)) * (8.0 / lam.sqrt()).ln();
            let rel_err = (exact_l - ell).abs() / ell;
            rows.push(EllipticEdgeCheckRow {
                l_size: l,
                k_index: k,
                lam_par: lam,
                exact_lattice_sigma: exact_l,
                elliptic_formula_sigma: ell,
                asymp_log_formula: asymp,
                rel_err_vs_elliptic: rel_err,
            });
        }
    }
    rows
}

fn audit_mutual_information_maxwell_vs_2scalar(smoke: bool) -> Vec<MutualInformationRow> {
    let configs: &[(usize, usize, usize)] = if smoke {
        &[(12, 4, 1), (16, 5, 2)]
    } else {
        &[(12, 4, 1), (16, 5, 1), (16, 5, 2), (20, 6, 2)]
    };
    let mut rows = Vec::new();
    for &(l, w, d) in configs {
        let mut dz = DMatrix::<f64>::zeros(l, l);
        for z in 0..l {
            dz[(z, z)] = -1.0;
            dz[(z, (z + 1) % l)] = 1.0;
        }
        let lz_mat = dz.transpose() * &dz;

        let sites_a: Vec<usize> = (0..w).collect();
        let sites_c: Vec<usize> = ((w + d)..(2 * w + d)).collect();
        let mut sites_ac = sites_a.clone();
        sites_ac.extend_from_slice(&sites_c);

        let scalar_s = |x: &DMatrix<f64>, p: &DMatrix<f64>, sites: &[usize]| -> f64 {
            let n = sites.len();
            let xs = DMatrix::<f64>::from_fn(n, n, |r, c| x[(sites[r], sites[c])]);
            let ps = DMatrix::<f64>::from_fn(n, n, |r, c| p[(sites[r], sites[c])]);
            symplectic_eigs(&xs, &ps)
                .iter()
                .map(|&nu| bosonic_mode_entropy(nu))
                .sum()
        };

        let maxwell_long_s = |d1: &DMatrix<f64>,
                              g_ee: &DMatrix<f64>,
                              g_bb: &DMatrix<f64>,
                              intervals: &[(usize, usize)]|
         -> (f64, f64) {
            let mut edges_sub = Vec::new();
            let mut faces_sub = Vec::new();
            let mut cut_z_links = Vec::new();
            for &(start, end) in intervals {
                for z in start..end {
                    edges_sub.push(z);
                }
                for z in start..(end - 1) {
                    edges_sub.push(l + z);
                    faces_sub.push(z);
                }
                cut_z_links.push(l + (start + l - 1) % l);
                cut_z_links.push(l + end - 1);
            }
            let nf = faces_sub.len();
            let ne = edges_sub.len();
            let mut c_sub = DMatrix::<f64>::zeros(nf, ne);
            for (ri, &fi) in faces_sub.iter().enumerate() {
                for (ci, &ei) in edges_sub.iter().enumerate() {
                    c_sub[(ri, ci)] = d1[(fi, ei)];
                }
            }
            let (qp, pp, v0, rank) = full_coboundary_split(&c_sub);
            let kdim = ne - rank;
            let gee_sub =
                DMatrix::<f64>::from_fn(ne, ne, |r, c| g_ee[(edges_sub[r], edges_sub[c])]);
            let gbb_sub =
                DMatrix::<f64>::from_fn(nf, nf, |r, c| g_bb[(faces_sub[r], faces_sub[c])]);
            let xb = &qp * &gbb_sub * qp.transpose();
            let p_pp = &pp * &gee_sub * pp.transpose();
            let p_zz = &v0 * &gee_sub * v0.transpose();
            let p_pz = &pp * &gee_sub * v0.transpose();
            let ez = (0.5 * (&p_zz + p_zz.transpose())).symmetric_eigen();
            let mut pinv = DMatrix::<f64>::zeros(kdim, kdim);
            for m in 0..kdim {
                if ez.eigenvalues[m] > 1e-10 {
                    let col = ez.eigenvectors.column(m);
                    pinv += (1.0 / ez.eigenvalues[m]) * (&col * col.transpose());
                }
            }
            let p_cond = &p_pp - &p_pz * &pinv * p_pz.transpose();
            let s_bulk: f64 = symplectic_eigs(&xb, &p_cond)
                .iter()
                .map(|&nu| bosonic_mode_entropy(nu))
                .sum();

            let nc = cut_z_links.len();
            let sig_c =
                DMatrix::<f64>::from_fn(nc, nc, |r, c| g_ee[(cut_z_links[r], cut_z_links[c])]);
            let es = (0.5 * (&sig_c + sig_c.transpose())).symmetric_eigen();
            let s_edge: f64 = 0.5
                * es.eigenvalues
                    .iter()
                    .filter(|&&v| v > 1e-12)
                    .map(|&v| v.ln())
                    .sum::<f64>();
            (s_bulk, s_edge)
        };

        let mut i_sc = 0.0;
        let mut i_long_bulk = 0.0;
        let mut i_long_edge = 0.0;

        for nx in 0..l {
            for ny in 0..l {
                if nx == 0 && ny == 0 {
                    continue;
                }
                let kx = 2.0 * PI * (nx as f64) / (l as f64);
                let ky = 2.0 * PI * (ny as f64) / (l as f64);
                let lam_par = 4.0 * (0.5 * kx).sin().powi(2) + 4.0 * (0.5 * ky).sin().powi(2);
                let s_lam = lam_par.sqrt();

                let k_sc = &lz_mat + DMatrix::<f64>::identity(l, l) * lam_par;
                let e_sc = k_sc.symmetric_eigen();
                let mut x_sc = DMatrix::<f64>::zeros(l, l);
                let mut p_sc = DMatrix::<f64>::zeros(l, l);
                for m in 0..l {
                    let ev = e_sc.eigenvalues[m].max(1e-14);
                    let col = e_sc.eigenvectors.column(m);
                    let out = &col * col.transpose();
                    x_sc += (0.5 / ev.sqrt()) * &out;
                    p_sc += (0.5 * ev.sqrt()) * &out;
                }
                let sa = scalar_s(&x_sc, &p_sc, &sites_a);
                let sc = scalar_s(&x_sc, &p_sc, &sites_c);
                let sac = scalar_s(&x_sc, &p_sc, &sites_ac);
                i_sc += sa + sc - sac;

                let mut d1 = DMatrix::<f64>::zeros(l, 2 * l);
                for z in 0..l {
                    d1[(z, z)] = -1.0;
                    d1[(z, (z + 1) % l)] = 1.0;
                    d1[(z, l + z)] = -s_lam;
                }
                let l1 = d1.transpose() * &d1;
                let em = (0.5 * (&l1 + l1.transpose())).symmetric_eigen();
                let mut g_ee = DMatrix::<f64>::zeros(2 * l, 2 * l);
                let mut g_aa = DMatrix::<f64>::zeros(2 * l, 2 * l);
                for m in 0..(2 * l) {
                    let ev = em.eigenvalues[m];
                    if ev > 1e-10 {
                        let col = em.eigenvectors.column(m);
                        let out = &col * col.transpose();
                        g_ee += (0.5 * ev.sqrt()) * &out;
                        g_aa += (0.5 / ev.sqrt()) * &out;
                    }
                }
                let g_bb = &d1 * &g_aa * d1.transpose();

                let (ba, ea) = maxwell_long_s(&d1, &g_ee, &g_bb, &[(0, w)]);
                let (bc, ec) = maxwell_long_s(&d1, &g_ee, &g_bb, &[(w + d, 2 * w + d)]);
                let (bac, eac) =
                    maxwell_long_s(&d1, &g_ee, &g_bb, &[(0, w), (w + d, 2 * w + d)]);
                i_long_bulk += ba + bc - bac;
                i_long_edge += ea + ec - eac;
            }
        }
        let area = (l * l) as f64;
        let i_max_bulk = (i_sc + i_long_bulk) / area;
        let i_max_edge = i_long_edge / area;
        let i_max_tot = i_max_bulk + i_max_edge;
        let two_sc = 2.0 * i_sc / area;
        rows.push(MutualInformationRow {
            l_size: l,
            buffer_d: d,
            i_maxwell_bulk_per_site: i_max_bulk,
            i_maxwell_edge_per_site: i_max_edge,
            i_maxwell_total_per_site: i_max_tot,
            two_i_scalar_per_site: two_sc,
            ratio_total_over_2scalar: i_max_tot / two_sc,
            ratio_bulk_over_2scalar: i_max_bulk / two_sc,
        });
    }
    rows
}

pub fn run_donnelly_wall_audit(smoke: bool) -> DonnellyWallAudit {
    let c = Cell24Boundary::build();

    let mut ball_a = [false; 24];
    let v_center = c.vertices[0];
    for i in 0..24 {
        if dot4i(c.vertices[i], v_center) >= 1 {
            ball_a[i] = true;
        }
    }

    let mut hemi_a = [false; 24];
    for (i, v) in c.vertices.iter().enumerate() {
        if v[0] > 0 || (v[0] == 0 && v[1] > 0) || (v[0] == 0 && v[1] == 0 && v[2] > 0) {
            hemi_a[i] = true;
        }
    }
    assert_eq!(hemi_a.iter().filter(|&&b| b).count(), 12);

    let eps_list = [-0.08, -0.04, 0.0, 0.04, 0.08];
    let mut ball_rows = Vec::new();
    let mut hemi_rows = Vec::new();
    for &eps in &eps_list {
        let g = c.build_geometry(eps);
        ball_rows.push(analyze_cell24_maxwell_cut(&c, &g, &ball_a));
        hemi_rows.push(analyze_cell24_maxwell_cut(&c, &g, &hemi_a));
    }

    let h = 0.04;
    let d1 = |f_m: f64, f_p: f64| (f_p - f_m) / (2.0 * h);
    let d2 = |f_m: f64, f_0: f64, f_p: f64| (f_p - 2.0 * f_0 + f_m) / (h * h);

    let b_da = d1(ball_rows[1].cut_dual_area, ball_rows[3].cut_dual_area);
    let b_ds_bulk = d1(ball_rows[1].s_bulk_maxwell, ball_rows[3].s_bulk_maxwell) / b_da;
    let b_ds_edge = d1(
        ball_rows[1].half_log_det_sigma_edge,
        ball_rows[3].half_log_det_sigma_edge,
    ) / b_da;

    let h_da = d1(hemi_rows[1].cut_dual_area, hemi_rows[3].cut_dual_area);
    let h_ds_bulk = d1(hemi_rows[1].s_bulk_maxwell, hemi_rows[3].s_bulk_maxwell) / h_da;
    let h_ds_edge = d1(
        hemi_rows[1].half_log_det_sigma_edge,
        hemi_rows[3].half_log_det_sigma_edge,
    ) / h_da;
    let h_ds_scal = d1(
        hemi_rows[1].s_scalar_ref_m001,
        hemi_rows[3].s_scalar_ref_m001,
    ) / h_da;

    let h_d2_bulk = d2(
        hemi_rows[1].s_bulk_maxwell,
        hemi_rows[2].s_bulk_maxwell,
        hemi_rows[3].s_bulk_maxwell,
    );
    let h_d2_edge = d2(
        hemi_rows[1].half_log_det_sigma_edge,
        hemi_rows[2].half_log_det_sigma_edge,
        hemi_rows[3].half_log_det_sigma_edge,
    );

    let cubic_sizes: &[usize] = if smoke { &[8, 12] } else { &[8, 12, 16] };
    let cubic_scaling: Vec<Cubic3DModeRow> = cubic_sizes
        .iter()
        .map(|&l| audit_cubic_3d_fourier_maxwell(l))
        .collect();

    let elliptic_edge_verification = audit_elliptic_edge_law();
    let mutual_information_maxwell_vs_2scalar =
        audit_mutual_information_maxwell_vs_2scalar(smoke);

    DonnellyWallAudit {
        cell24_ball_cut: ball_rows,
        cell24_hemisphere_cut: hemi_rows,
        cell24_hemisphere_ds_bulk_darea: h_ds_bulk,
        cell24_hemisphere_ds_edge_darea: h_ds_edge,
        cell24_hemisphere_ds_scalar_darea: h_ds_scal,
        cell24_hemisphere_d2s_bulk_deps2: h_d2_bulk,
        cell24_hemisphere_d2s_edge_deps2: h_d2_edge,
        cell24_ball_ds_bulk_darea: b_ds_bulk,
        cell24_ball_ds_edge_darea: b_ds_edge,
        cubic_3d_fourier_scaling: cubic_scaling,
        elliptic_edge_verification,
        mutual_information_maxwell_vs_2scalar,
    }
}
