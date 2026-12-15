use nalgebra::DMatrix;
use serde::Serialize;
use std::collections::BTreeMap;
use std::f64::consts::PI;

fn dot5(a: [f64; 5], b: [f64; 5]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3] + a[4] * b[4]
}

fn sub5(a: [f64; 5], b: [f64; 5]) -> [f64; 5] {
    [
        a[0] - b[0],
        a[1] - b[1],
        a[2] - b[2],
        a[3] - b[3],
        a[4] - b[4],
    ]
}

fn add5(a: [f64; 5], b: [f64; 5]) -> [f64; 5] {
    [
        a[0] + b[0],
        a[1] + b[1],
        a[2] + b[2],
        a[3] + b[3],
        a[4] + b[4],
    ]
}

fn scale5(a: [f64; 5], s: f64) -> [f64; 5] {
    [a[0] * s, a[1] * s, a[2] * s, a[3] * s, a[4] * s]
}

fn norm5(a: [f64; 5]) -> f64 {
    dot5(a, a).sqrt()
}

fn det3(m: [[f64; 3]; 3]) -> f64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

fn det4(m: [[f64; 4]; 4]) -> f64 {
    let mut tot = 0.0;
    for col in 0..4 {
        let mut sub = [[0.0; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for c in 0..4 {
                if c != col {
                    sub[r - 1][sc] = m[r][c];
                    sc += 1;
                }
            }
        }
        let sgn = if col % 2 == 0 { 1.0 } else { -1.0 };
        tot += sgn * m[0][col] * det3(sub);
    }
    tot
}

fn tri_area5(a: [f64; 5], b: [f64; 5], c: [f64; 5]) -> f64 {
    let u = sub5(b, a);
    let v = sub5(c, a);
    let uu = dot5(u, u);
    let vv = dot5(v, v);
    let uv = dot5(u, v);
    0.5 * (uu * vv - uv * uv).max(0.0).sqrt()
}

fn tet_vol5(a: [f64; 5], b: [f64; 5], c: [f64; 5], d: [f64; 5]) -> f64 {
    let e = [sub5(b, a), sub5(c, a), sub5(d, a)];
    let mut g = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            g[i][j] = dot5(e[i], e[j]);
        }
    }
    det3(g).max(0.0).sqrt() / 6.0
}

fn simp4_vol5(a: [f64; 5], b: [f64; 5], c: [f64; 5], d: [f64; 5], p: [f64; 5]) -> f64 {
    let e = [sub5(b, a), sub5(c, a), sub5(d, a), sub5(p, a)];
    let mut g = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            g[i][j] = dot5(e[i], e[j]);
        }
    }
    det4(g).max(0.0).sqrt() / 24.0
}

/// Exact 4D dihedral angle inside 4-simplex `(h0, h1, h2, p, q)` at triangular hinge `(h0, h1, h2)`.
fn dihedral_angle_4d(
    h0: [f64; 5],
    h1: [f64; 5],
    h2: [f64; 5],
    p: [f64; 5],
    q: [f64; 5],
) -> f64 {
    let e1 = sub5(h1, h0);
    let u1 = scale5(e1, 1.0 / norm5(e1));
    let e2 = sub5(h2, h0);
    let e2_perp = sub5(e2, scale5(u1, dot5(e2, u1)));
    let u2 = scale5(e2_perp, 1.0 / norm5(e2_perp));

    let project_perp = |x: [f64; 5]| -> [f64; 5] {
        let w = sub5(x, h0);
        let w1 = sub5(w, scale5(u1, dot5(w, u1)));
        let w2 = sub5(w1, scale5(u2, dot5(w1, u2)));
        scale5(w2, 1.0 / norm5(w2))
    };
    let np = project_perp(p);
    let nq = project_perp(q);
    dot5(np, nq).clamp(-1.0, 1.0).acos()
}

pub struct Simplicial4Complex {
    pub base_coords: Vec<[f64; 5]>,
    pub edges: Vec<[usize; 2]>,
    pub faces: Vec<[usize; 3]>,
    pub tets: Vec<[usize; 4]>,
    pub simplices4: Vec<[usize; 5]>,
    pub edge_index: BTreeMap<[usize; 2], usize>,
    pub face_index: BTreeMap<[usize; 3], usize>,
    pub tet_index: BTreeMap<[usize; 4], usize>,
    pub d0: DMatrix<f64>,
    pub d1: DMatrix<f64>,
    pub d2: DMatrix<f64>,
    pub d3: DMatrix<f64>,
    pub nilpotency_errors: [usize; 3],
}

impl Simplicial4Complex {
    pub fn build_f4_bipyramid_s4() -> Self {
        let mut verts_eq: Vec<[f64; 4]> = Vec::with_capacity(48);
        let mut verts_c24_i: Vec<[i64; 4]> = Vec::with_capacity(24);
        for a in 0..4 {
            for b in (a + 1)..4 {
                for &sa in &[1_i64, -1_i64] {
                    for &sb in &[1_i64, -1_i64] {
                        let mut v = [0_i64; 4];
                        v[a] = sa;
                        v[b] = sb;
                        verts_c24_i.push(v);
                        verts_eq.push([v[0] as f64, v[1] as f64, v[2] as f64, v[3] as f64]);
                    }
                }
            }
        }
        assert_eq!(verts_c24_i.len(), 24);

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
        assert_eq!(hyperplanes.len(), 24);

        let dot4i =
            |u: [i64; 4], v: [i64; 4]| u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];

        let mut eq_tets: Vec<[usize; 4]> = Vec::with_capacity(192);
        for (c_idx, (normal, rhs)) in hyperplanes.into_iter().enumerate() {
            let center_id = 24 + c_idx;
            let mut c_verts = Vec::with_capacity(6);
            for (v_idx, &v) in verts_c24_i.iter().enumerate() {
                if dot4i(normal, v) == rhs {
                    c_verts.push(v_idx);
                }
            }
            assert_eq!(c_verts.len(), 6);
            let mut sum = [0.0; 4];
            for &v in &c_verts {
                for k in 0..4 {
                    sum[k] += verts_eq[v][k];
                }
            }
            let nrm =
                (sum[0] * sum[0] + sum[1] * sum[1] + sum[2] * sum[2] + sum[3] * sum[3]).sqrt();
            let rad = 2.0_f64.sqrt();
            verts_eq.push([
                sum[0] * rad / nrm,
                sum[1] * rad / nrm,
                sum[2] * rad / nrm,
                sum[3] * rad / nrm,
            ]);

            let mut tri_count = 0usize;
            for a in 0..6 {
                for b in (a + 1)..6 {
                    if dot4i(verts_c24_i[c_verts[a]], verts_c24_i[c_verts[b]]) != 1 {
                        continue;
                    }
                    for c in (b + 1)..6 {
                        if dot4i(verts_c24_i[c_verts[a]], verts_c24_i[c_verts[c]]) == 1
                            && dot4i(verts_c24_i[c_verts[b]], verts_c24_i[c_verts[c]]) == 1
                        {
                            let mut t = [c_verts[a], c_verts[b], c_verts[c], center_id];
                            t.sort_unstable();
                            eq_tets.push(t);
                            tri_count += 1;
                        }
                    }
                }
            }
            assert_eq!(tri_count, 8);
        }
        assert_eq!(eq_tets.len(), 192);

        let mut base_coords = Vec::with_capacity(50);
        for v in &verts_eq {
            base_coords.push([v[0], v[1], v[2], v[3], 0.0]);
        }
        let rad = 2.0_f64.sqrt();
        base_coords.push([0.0, 0.0, 0.0, 0.0, rad]);
        base_coords.push([0.0, 0.0, 0.0, 0.0, -rad]);

        let mut simplices4: Vec<[usize; 5]> = Vec::with_capacity(384);
        for &t in &eq_tets {
            for &pole in &[48usize, 49usize] {
                let mut s = [t[0], t[1], t[2], t[3], pole];
                s.sort_unstable();
                simplices4.push(s);
            }
        }
        simplices4.sort_unstable();
        assert_eq!(simplices4.len(), 384);

        let mut edge_index = BTreeMap::new();
        let mut face_index = BTreeMap::new();
        let mut tet_index = BTreeMap::new();
        for &s in &simplices4 {
            for i in 0..5 {
                for j in (i + 1)..5 {
                    edge_index.entry([s[i], s[j]]).or_insert(0);
                    for k in (j + 1)..5 {
                        face_index.entry([s[i], s[j], s[k]]).or_insert(0);
                        for l in (k + 1)..5 {
                            tet_index.entry([s[i], s[j], s[k], s[l]]).or_insert(0);
                        }
                    }
                }
            }
        }
        let edges: Vec<[usize; 2]> = edge_index.keys().copied().collect();
        for (idx, &k) in edges.iter().enumerate() {
            edge_index.insert(k, idx);
        }
        let faces: Vec<[usize; 3]> = face_index.keys().copied().collect();
        for (idx, &k) in faces.iter().enumerate() {
            face_index.insert(k, idx);
        }
        let tets: Vec<[usize; 4]> = tet_index.keys().copied().collect();
        for (idx, &k) in tets.iter().enumerate() {
            tet_index.insert(k, idx);
        }

        assert_eq!(base_coords.len(), 50);
        assert_eq!(edges.len(), 336);
        assert_eq!(faces.len(), 864);
        assert_eq!(tets.len(), 960);
        assert_eq!(simplices4.len(), 384);

        let mut d0 = DMatrix::<f64>::zeros(edges.len(), base_coords.len());
        let mut d0_i = vec![vec![0_i8; base_coords.len()]; edges.len()];
        for (ei, &[a, b]) in edges.iter().enumerate() {
            d0[(ei, a)] = -1.0;
            d0[(ei, b)] = 1.0;
            d0_i[ei][a] = -1;
            d0_i[ei][b] = 1;
        }

        let mut d1 = DMatrix::<f64>::zeros(faces.len(), edges.len());
        let mut d1_i = vec![vec![0_i8; edges.len()]; faces.len()];
        for (fi, &[a, b, c]) in faces.iter().enumerate() {
            let e0 = edge_index[&[b, c]];
            let e1 = edge_index[&[a, c]];
            let e2 = edge_index[&[a, b]];
            d1[(fi, e0)] = 1.0;
            d1[(fi, e1)] = -1.0;
            d1[(fi, e2)] = 1.0;
            d1_i[fi][e0] = 1;
            d1_i[fi][e1] = -1;
            d1_i[fi][e2] = 1;
        }

        let mut d2 = DMatrix::<f64>::zeros(tets.len(), faces.len());
        let mut d2_i = vec![vec![0_i8; faces.len()]; tets.len()];
        for (ti, &[a, b, c, d]) in tets.iter().enumerate() {
            let sub = [
                ([b, c, d], 1_i8),
                ([a, c, d], -1_i8),
                ([a, b, d], 1_i8),
                ([a, b, c], -1_i8),
            ];
            for (f, sgn) in sub {
                let fi = face_index[&f];
                d2[(ti, fi)] = sgn as f64;
                d2_i[ti][fi] = sgn;
            }
        }

        let mut d3 = DMatrix::<f64>::zeros(simplices4.len(), tets.len());
        let mut d3_i = vec![vec![0_i8; tets.len()]; simplices4.len()];
        for (si, &s) in simplices4.iter().enumerate() {
            let pts: [[f64; 5]; 5] = [
                base_coords[s[0]],
                base_coords[s[1]],
                base_coords[s[2]],
                base_coords[s[3]],
                base_coords[s[4]],
            ];
            let mat5 = nalgebra::Matrix5::from_fn(|r, c| pts[r][c]);
            let orient: i8 = if mat5.determinant() > 0.0 { 1 } else { -1 };
            let sub = [
                ([s[1], s[2], s[3], s[4]], 1_i8),
                ([s[0], s[2], s[3], s[4]], -1_i8),
                ([s[0], s[1], s[3], s[4]], 1_i8),
                ([s[0], s[1], s[2], s[4]], -1_i8),
                ([s[0], s[1], s[2], s[3]], 1_i8),
            ];
            for (t, sgn) in sub {
                let ti = tet_index[&t];
                let val = orient * sgn;
                d3[(si, ti)] = val as f64;
                d3_i[si][ti] = val;
            }
        }

        let mut nz10 = 0usize;
        for f in 0..faces.len() {
            for v in 0..base_coords.len() {
                let mut acc = 0_i32;
                for e in 0..edges.len() {
                    if d1_i[f][e] != 0 && d0_i[e][v] != 0 {
                        acc += (d1_i[f][e] as i32) * (d0_i[e][v] as i32);
                    }
                }
                if acc != 0 {
                    nz10 += 1;
                }
            }
        }
        let mut nz21 = 0usize;
        for t in 0..tets.len() {
            for e in 0..edges.len() {
                let mut acc = 0_i32;
                for f in 0..faces.len() {
                    if d2_i[t][f] != 0 && d1_i[f][e] != 0 {
                        acc += (d2_i[t][f] as i32) * (d1_i[f][e] as i32);
                    }
                }
                if acc != 0 {
                    nz21 += 1;
                }
            }
        }
        let mut nz32 = 0usize;
        for s in 0..simplices4.len() {
            for f in 0..faces.len() {
                let mut acc = 0_i32;
                for t in 0..tets.len() {
                    if d3_i[s][t] != 0 && d2_i[t][f] != 0 {
                        acc += (d3_i[s][t] as i32) * (d2_i[t][f] as i32);
                    }
                }
                if acc != 0 {
                    nz32 += 1;
                }
            }
        }

        Self {
            base_coords,
            edges,
            faces,
            tets,
            simplices4,
            edge_index,
            face_index,
            tet_index,
            d0,
            d1,
            d2,
            d3,
            nilpotency_errors: [nz10, nz21, nz32],
        }
    }
}

pub struct Curved4DGeometry {
    pub eps: f64,
    pub h_pole: f64,
    pub total_vol4: f64,
    pub face_areas: Vec<f64>,
    pub face_deficits: Vec<f64>,
    pub regge_action_sum_a_eps: f64,
    pub total_regge_int_r: f64,
    pub mean_scalar_curvature: f64,
    pub vertex_scalar_curvature: Vec<f64>,
    pub star0: Vec<f64>,
    pub star1: Vec<f64>,
    pub star2: Vec<f64>,
    pub star3: Vec<f64>,
    pub star4: Vec<f64>,
}

impl Curved4DGeometry {
    pub fn build(c: &Simplicial4Complex, eps: f64, h_pole: f64, target_vol4: f64) -> Self {
        let ep = eps.exp();
        let em = (-eps).exp();
        let raw_pos: Vec<[f64; 5]> = c
            .base_coords
            .iter()
            .map(|p| [ep * p[0], ep * p[1], em * p[2], em * p[3], h_pole * p[4]])
            .collect();

        let raw_vol: f64 = c
            .simplices4
            .iter()
            .map(|s| {
                simp4_vol5(
                    raw_pos[s[0]],
                    raw_pos[s[1]],
                    raw_pos[s[2]],
                    raw_pos[s[3]],
                    raw_pos[s[4]],
                )
            })
            .sum();
        let scale = (target_vol4 / raw_vol).powf(0.25);
        let pos: Vec<[f64; 5]> = raw_pos.iter().map(|&p| scale5(p, scale)).collect();

        let edge_len: Vec<f64> = c
            .edges
            .iter()
            .map(|&[a, b]| norm5(sub5(pos[b], pos[a])))
            .collect();
        let face_areas: Vec<f64> = c
            .faces
            .iter()
            .map(|&[a, b, d]| tri_area5(pos[a], pos[b], pos[d]))
            .collect();
        let tet_vols: Vec<f64> = c
            .tets
            .iter()
            .map(|&[a, b, d, e]| tet_vol5(pos[a], pos[b], pos[d], pos[e]))
            .collect();
        let simp_vols: Vec<f64> = c
            .simplices4
            .iter()
            .map(|s| simp4_vol5(pos[s[0]], pos[s[1]], pos[s[2]], pos[s[3]], pos[s[4]]))
            .collect();
        let total_vol4: f64 = simp_vols.iter().sum();

        let edge_mid: Vec<[f64; 5]> = c
            .edges
            .iter()
            .map(|&[a, b]| scale5(add5(pos[a], pos[b]), 0.5))
            .collect();
        let face_bar: Vec<[f64; 5]> = c
            .faces
            .iter()
            .map(|&[a, b, d]| scale5(add5(add5(pos[a], pos[b]), pos[d]), 1.0 / 3.0))
            .collect();
        let tet_bar: Vec<[f64; 5]> = c
            .tets
            .iter()
            .map(|&[a, b, d, e]| scale5(add5(add5(pos[a], pos[b]), add5(pos[d], pos[e])), 0.25))
            .collect();
        let simp_bar: Vec<[f64; 5]> = c
            .simplices4
            .iter()
            .map(|s| {
                let mut acc = [0.0; 5];
                for &v in s {
                    acc = add5(acc, pos[v]);
                }
                scale5(acc, 0.2)
            })
            .collect();

        let mut dual0 = vec![0.0; c.base_coords.len()];
        let mut dual1 = vec![0.0; c.edges.len()];
        let mut dual2 = vec![0.0; c.faces.len()];
        let mut dual3 = vec![0.0; c.tets.len()];
        let mut face_angle_sum = vec![0.0; c.faces.len()];

        for (si, &s) in c.simplices4.iter().enumerate() {
            let bs = simp_bar[si];
            for i in 0..5 {
                for j in (i + 1)..5 {
                    for k in (j + 1)..5 {
                        let fi = c.face_index[&[s[i], s[j], s[k]]];
                        let mut rem = [0usize; 2];
                        let mut ri = 0;
                        for r in 0..5 {
                            if r != i && r != j && r != k {
                                rem[ri] = s[r];
                                ri += 1;
                            }
                        }
                        face_angle_sum[fi] += dihedral_angle_4d(
                            pos[s[i]],
                            pos[s[j]],
                            pos[s[k]],
                            pos[rem[0]],
                            pos[rem[1]],
                        );
                    }
                }
            }

            let tet_subs = [
                [s[1], s[2], s[3], s[4]],
                [s[0], s[2], s[3], s[4]],
                [s[0], s[1], s[3], s[4]],
                [s[0], s[1], s[2], s[4]],
                [s[0], s[1], s[2], s[3]],
            ];
            for t in tet_subs {
                let ti = c.tet_index[&t];
                let bt = tet_bar[ti];
                dual3[ti] += norm5(sub5(bs, bt));

                let face_subs = [
                    [t[1], t[2], t[3]],
                    [t[0], t[2], t[3]],
                    [t[0], t[1], t[3]],
                    [t[0], t[1], t[2]],
                ];
                for f in face_subs {
                    let fi = c.face_index[&f];
                    let bf = face_bar[fi];
                    dual2[fi] += tri_area5(bs, bt, bf);

                    let edge_subs = [[f[0], f[1]], [f[0], f[2]], [f[1], f[2]]];
                    for e in edge_subs {
                        let ei = c.edge_index[&e];
                        let me = edge_mid[ei];
                        dual1[ei] += tet_vol5(bs, bt, bf, me);
                        dual0[e[0]] += simp4_vol5(bs, bt, bf, me, pos[e[0]]);
                        dual0[e[1]] += simp4_vol5(bs, bt, bf, me, pos[e[1]]);
                    }
                }
            }
        }

        let star0 = dual0;
        let star1: Vec<f64> = (0..c.edges.len()).map(|i| dual1[i] / edge_len[i]).collect();
        let star2: Vec<f64> = (0..c.faces.len())
            .map(|i| dual2[i] / face_areas[i])
            .collect();
        let star3: Vec<f64> = (0..c.tets.len()).map(|i| dual3[i] / tet_vols[i]).collect();
        let star4: Vec<f64> = (0..c.simplices4.len())
            .map(|i| 1.0 / simp_vols[i])
            .collect();

        let face_deficits: Vec<f64> = face_angle_sum.iter().map(|&a| 2.0 * PI - a).collect();
        let regge_action_sum_a_eps: f64 = (0..c.faces.len())
            .map(|fi| face_areas[fi] * face_deficits[fi])
            .sum();
        let total_regge_int_r = 2.0 * regge_action_sum_a_eps;
        let mean_scalar_curvature = total_regge_int_r / total_vol4;

        let mut vert_int_r = vec![0.0; c.base_coords.len()];
        for (fi, &[a, b, d]) in c.faces.iter().enumerate() {
            let share = (2.0 / 3.0) * face_areas[fi] * face_deficits[fi];
            vert_int_r[a] += share;
            vert_int_r[b] += share;
            vert_int_r[d] += share;
        }
        let vertex_scalar_curvature: Vec<f64> = (0..c.base_coords.len())
            .map(|v| vert_int_r[v] / star0[v])
            .collect();

        Self {
            eps,
            h_pole,
            total_vol4,
            face_areas,
            face_deficits,
            regge_action_sum_a_eps,
            total_regge_int_r,
            mean_scalar_curvature,
            vertex_scalar_curvature,
            star0,
            star1,
            star2,
            star3,
            star4,
        }
    }
}

fn weighted_d(d: &DMatrix<f64>, s_dom: &[f64], s_cod: &[f64]) -> DMatrix<f64> {
    let m = d.nrows();
    let n = d.ncols();
    let mut out = DMatrix::<f64>::zeros(m, n);
    for r in 0..m {
        let sc = s_cod[r].sqrt();
        for c in 0..n {
            let v = d[(r, c)];
            if v != 0.0 {
                out[(r, c)] = sc * v / s_dom[c].sqrt();
            }
        }
    }
    out
}

fn sym_eigs(m: &DMatrix<f64>) -> Vec<f64> {
    let sym = 0.5 * (m + m.transpose());
    let mut vals: Vec<f64> = sym.symmetric_eigenvalues().iter().copied().collect();
    vals.sort_by(|a, b| a.total_cmp(b));
    vals
}

fn heat_tr(eigs: &[f64], t: f64) -> f64 {
    eigs.iter().map(|&l| (-t * l).exp()).sum()
}

#[derive(Debug, Clone, Serialize)]
pub struct Regge4DDeformationRow {
    pub eps: f64,
    pub h_pole: f64,
    pub total_vol4: f64,
    pub total_regge_int_r: f64,
    pub mean_scalar_curvature: f64,
    pub min_deficit: f64,
    pub max_deficit: f64,
    pub betti_4d: Option<[usize; 5]>,
    pub mckean_singer_chi_err_t025: Option<f64>,
    pub exact_ghost_cancel_max_diff: f64,
    pub tr_l0_t025: f64,
    pub tr_l1_t025: f64,
    pub tr_l1_coex_t025: f64,
    pub tr_vec_phys_t025: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Curved4DResponseRow {
    pub t: f64,
    pub c1_scalar_xi0: f64,
    pub c1_scalar_xi1_6: f64,
    pub c1_scalar_xi1_2: f64,
    pub c1_spinor_proxy_xi1_4: f64,
    pub c1_vector_phys_4d: f64,
    pub c1_coexact_1form_4d: f64,
    pub xi_zero_crossing_4d: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Simplicial4DReggeAudit {
    pub f_vector_4d: [usize; 5],
    pub euler_char_4d: i64,
    pub nilpotency_errors: [usize; 3],
    pub schlafli_sum_a_deps_eps_err: f64,
    pub schlafli_sum_a_deps_h_err: f64,
    pub regge_rows: Vec<Regge4DDeformationRow>,
    pub curvature_response_c1_eps: Vec<Curved4DResponseRow>,
}

fn richardson_even_d2(f0: f64, fh: f64, f2h: f64, h: f64) -> f64 {
    let dh = 2.0 * (fh - f0) / (h * h);
    let d2h = 2.0 * (f2h - f0) / (4.0 * h * h);
    (4.0 * dh - d2h) / 3.0
}

pub fn run_simplicial_4d_regge_audit(smoke: bool) -> Simplicial4DReggeAudit {
    let c = Simplicial4Complex::build_f4_bipyramid_s4();
    let target_vol4 = 100.0;

    let dh = 1e-5;
    let g_e0 = Curved4DGeometry::build(&c, 0.05, 1.0, target_vol4);
    let g_ep = Curved4DGeometry::build(&c, 0.05 + dh, 1.0, target_vol4);
    let g_em = Curved4DGeometry::build(&c, 0.05 - dh, 1.0, target_vol4);
    let schlafli_eps: f64 = (0..c.faces.len())
        .map(|fi| {
            g_e0.face_areas[fi] * (g_ep.face_deficits[fi] - g_em.face_deficits[fi]) / (2.0 * dh)
        })
        .sum();
    let g_h0 = Curved4DGeometry::build(&c, 0.0, 1.0, target_vol4);
    let g_hp = Curved4DGeometry::build(&c, 0.0, 1.0 + dh, target_vol4);
    let g_hm = Curved4DGeometry::build(&c, 0.0, 1.0 - dh, target_vol4);
    let schlafli_h: f64 = (0..c.faces.len())
        .map(|fi| {
            g_h0.face_areas[fi] * (g_hp.face_deficits[fi] - g_hm.face_deficits[fi]) / (2.0 * dh)
        })
        .sum();

    let eps_list: &[f64] = if smoke {
        &[0.0, 0.03, 0.06, 0.08]
    } else {
        &[0.0, 0.03, 0.06, 0.08, 0.12]
    };
    let mut rows = Vec::new();
    let mut eigs_l0_by_eps: Vec<Vec<f64>> = Vec::new();
    let mut eigs_l1_by_eps: Vec<Vec<f64>> = Vec::new();
    let mut eigs_l1c_by_eps: Vec<Vec<f64>> = Vec::new();
    let mut s0_mats: Vec<DMatrix<f64>> = Vec::new();
    let mut geoms: Vec<Curved4DGeometry> = Vec::new();

    for (idx, &eps) in eps_list.iter().enumerate() {
        let g = Curved4DGeometry::build(&c, eps, 1.0, target_vol4);
        let a0 = weighted_d(&c.d0, &g.star0, &g.star1);
        let a1 = weighted_d(&c.d1, &g.star1, &g.star2);

        let l0 = a0.transpose() * &a0;
        let l1_ex = &a0 * a0.transpose();
        let l1_co = a1.transpose() * &a1;
        let l1 = &l1_ex + &l1_co;

        let e0 = sym_eigs(&l0);
        let e1 = sym_eigs(&l1);
        let e1_ex = sym_eigs(&l1_ex);
        let e1_co = sym_eigs(&l1_co);

        let e0_nz: Vec<f64> = e0.iter().copied().filter(|&x| x > 1e-8).collect();
        let e1_ex_nz: Vec<f64> = e1_ex.iter().copied().filter(|&x| x > 1e-8).collect();
        assert_eq!(e0_nz.len(), 49);
        assert_eq!(e1_ex_nz.len(), 49);
        let ghost_diff = e0_nz
            .iter()
            .zip(e1_ex_nz.iter())
            .map(|(x, y)| (x - y).abs())
            .fold(0.0_f64, f64::max);

        let run_full_ms = if smoke { idx == 0 } else { idx == 0 || idx == 3 };
        let (betti_opt, ms_err_opt) = if run_full_ms {
            let a2 = weighted_d(&c.d2, &g.star2, &g.star3);
            let a3 = weighted_d(&c.d3, &g.star3, &g.star4);
            let l2 = &a1 * a1.transpose() + a2.transpose() * &a2;
            let l3 = &a2 * a2.transpose() + a3.transpose() * &a3;
            let l4 = &a3 * a3.transpose();
            let e2 = sym_eigs(&l2);
            let e3 = sym_eigs(&l3);
            let e4 = sym_eigs(&l4);
            let cz = |v: &[f64]| v.iter().filter(|&&x| x.abs() < 1e-7).count();
            let betti = [cz(&e0), cz(&e1), cz(&e2), cz(&e3), cz(&e4)];
            let t = 0.25;
            let chi_t = heat_tr(&e0, t) - heat_tr(&e1, t) + heat_tr(&e2, t) - heat_tr(&e3, t)
                + heat_tr(&e4, t);
            (Some(betti), Some((chi_t - 2.0).abs()))
        } else {
            (None, None)
        };

        let t = 0.25;
        let tr0 = heat_tr(&e0, t);
        let tr1 = heat_tr(&e1, t);
        let tr1c = heat_tr(&e1_co, t);
        let min_d = g.face_deficits.iter().copied().fold(f64::INFINITY, f64::min);
        let max_d = g
            .face_deficits
            .iter()
            .copied()
            .fold(f64::NEG_INFINITY, f64::max);

        rows.push(Regge4DDeformationRow {
            eps,
            h_pole: 1.0,
            total_vol4: g.total_vol4,
            total_regge_int_r: g.total_regge_int_r,
            mean_scalar_curvature: g.mean_scalar_curvature,
            min_deficit: min_d,
            max_deficit: max_d,
            betti_4d: betti_opt,
            mckean_singer_chi_err_t025: ms_err_opt,
            exact_ghost_cancel_max_diff: ghost_diff,
            tr_l0_t025: tr0,
            tr_l1_t025: tr1,
            tr_l1_coex_t025: tr1c,
            tr_vec_phys_t025: tr1 - 2.0 * tr0,
        });

        eigs_l0_by_eps.push(e0);
        eigs_l1_by_eps.push(e1);
        eigs_l1c_by_eps.push(e1_co);
        s0_mats.push(l0);
        geoms.push(g);
    }

    let r_d2 = richardson_even_d2(
        geoms[0].mean_scalar_curvature,
        geoms[1].mean_scalar_curvature,
        geoms[2].mean_scalar_curvature,
        0.03,
    );
    let nonmin_eigs = |idx: usize, xi: f64| -> Vec<f64> {
        let mut m = s0_mats[idx].clone();
        for v in 0..50 {
            m[(v, v)] += xi * geoms[idx].vertex_scalar_curvature[v];
        }
        sym_eigs(&m)
    };
    let s_xi16: Vec<Vec<f64>> = (0..3).map(|i| nonmin_eigs(i, 1.0 / 6.0)).collect();
    let s_xi14: Vec<Vec<f64>> = (0..3).map(|i| nonmin_eigs(i, 0.25)).collect();
    let s_xi12: Vec<Vec<f64>> = (0..3).map(|i| nonmin_eigs(i, 0.5)).collect();

    let t_grid = [0.05, 0.10, 0.25, 0.50, 1.00];
    let mut resp_rows = Vec::new();
    for &t in &t_grid {
        let k0 = heat_tr(&eigs_l0_by_eps[0], t);
        let extract = |f0: f64, f1: f64, f2: f64, denom: f64| -> f64 {
            let d2 = richardson_even_d2(f0, f1, f2, 0.03);
            (d2 / r_d2) / (t * denom)
        };
        let c1_0 = extract(
            heat_tr(&eigs_l0_by_eps[0], t),
            heat_tr(&eigs_l0_by_eps[1], t),
            heat_tr(&eigs_l0_by_eps[2], t),
            k0,
        );
        let k16 = heat_tr(&s_xi16[0], t);
        let c1_16 = extract(k16, heat_tr(&s_xi16[1], t), heat_tr(&s_xi16[2], t), k16);
        let k14 = heat_tr(&s_xi14[0], t);
        let c1_14 = extract(k14, heat_tr(&s_xi14[1], t), heat_tr(&s_xi14[2], t), k14);
        let k12 = heat_tr(&s_xi12[0], t);
        let c1_12 = extract(k12, heat_tr(&s_xi12[1], t), heat_tr(&s_xi12[2], t), k12);

        let v0 = heat_tr(&eigs_l1_by_eps[0], t) - 2.0 * heat_tr(&eigs_l0_by_eps[0], t);
        let v1 = heat_tr(&eigs_l1_by_eps[1], t) - 2.0 * heat_tr(&eigs_l0_by_eps[1], t);
        let v2 = heat_tr(&eigs_l1_by_eps[2], t) - 2.0 * heat_tr(&eigs_l0_by_eps[2], t);
        let c1_vec = extract(v0, v1, v2, k0);
        let c1_co = extract(
            heat_tr(&eigs_l1c_by_eps[0], t),
            heat_tr(&eigs_l1c_by_eps[1], t),
            heat_tr(&eigs_l1c_by_eps[2], t),
            k0,
        );
        let slope = (c1_12 - c1_0) / 0.5;
        let xi_zero = -c1_0 / slope;
        resp_rows.push(Curved4DResponseRow {
            t,
            c1_scalar_xi0: c1_0,
            c1_scalar_xi1_6: c1_16,
            c1_scalar_xi1_2: c1_12,
            c1_spinor_proxy_xi1_4: c1_14,
            c1_vector_phys_4d: c1_vec,
            c1_coexact_1form_4d: c1_co,
            xi_zero_crossing_4d: xi_zero,
        });
    }

    Simplicial4DReggeAudit {
        f_vector_4d: [50, 336, 864, 960, 384],
        euler_char_4d: 50 - 336 + 864 - 960 + 384,
        nilpotency_errors: c.nilpotency_errors,
        schlafli_sum_a_deps_eps_err: schlafli_eps,
        schlafli_sum_a_deps_h_err: schlafli_h,
        regge_rows: rows,
        curvature_response_c1_eps: resp_rows,
    }
}
