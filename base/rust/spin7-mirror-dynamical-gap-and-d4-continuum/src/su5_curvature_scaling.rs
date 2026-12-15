//! Exact sparse block-split `(-, +)` `O(lambda^3)` `SU(5)` overlap curvature scaling across
//! `L = 2, 3, 4` on oblique `D_4` versus orthogonal `Z^4`, exact all-lattice `O(lambda^0)`
//! cancellation audit, exact oblique 2-form Hodge decomposition, and apples-to-apples orthogonal
//! Euclidean `[0, 4)^4` `D_4` (`V = 128`) versus `Z^4` (`V = 256`) comparison across ASD `(1,1)`,
//! NSD `(2,1)`, and `Q = 0` `(1,0)` sectors.

use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::thread;

use serde::Serialize;

use crate::linalg::{euclidean_gammas, hermitian_eig_fast, mat_adj, mat_mul_par, mat_mul_sq, C64};

fn d4_pos_roots_12() -> [[i32; 4]; 12] {
    [
        [1, 1, 0, 0],
        [1, -1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, -1],
        [1, 0, 1, 0],
        [1, 0, -1, 0],
        [0, 1, 0, 1],
        [0, 1, 0, -1],
        [1, 0, 0, 1],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, -1, 0],
    ]
}

fn d4_to_simple_basis(x: [i32; 4]) -> [i32; 4] {
    let c3 = x[3];
    let c2 = x[2] - c3;
    let diff = x[1] - c2;
    let sum = x[0];
    [(sum + diff) / 2, (sum - diff) / 2, c2, c3]
}

fn torus_flux_phase(l: i32, c: [i32; 4], dc: [i32; 4], m01: i32, m23: i32) -> f64 {
    let cn = [c[0] + dc[0], c[1] + dc[1], c[2] + dc[2], c[3] + dc[3]];
    let nw = [
        cn[0].div_euclid(l),
        cn[1].div_euclid(l),
        cn[2].div_euclid(l),
        cn[3].div_euclid(l),
    ];
    let cm = [
        cn[0].rem_euclid(l),
        cn[1].rem_euclid(l),
        cn[2].rem_euclid(l),
        cn[3].rem_euclid(l),
    ];
    let lf = l as f64;
    let phi01 = 2.0 * PI * (m01 as f64) / (lf * lf);
    let phi23 = 2.0 * PI * (m23 as f64) / (lf * lf);
    let bdy01 = 2.0 * PI * (m01 as f64) / lf;
    let bdy23 = 2.0 * PI * (m23 as f64) / lf;
    let th01 = -(phi01 * (c[0] as f64 + 0.5 * dc[0] as f64) * (dc[1] as f64)
        - bdy01 * ((nw[0] * cm[1]) as f64));
    let th23 = phi23 * (c[2] as f64 + 0.5 * dc[2] as f64) * (dc[3] as f64)
        - bdy23 * ((nw[2] * cm[3]) as f64);
    th01 + th23
}

struct LatticeTorus {
    n_sites: usize,
    is_d4: bool,
    l_side: i32,
    flux_coords: Vec<[i32; 4]>,
    theta_coords: Vec<[f64; 4]>,
    hops: Vec<Vec<(usize, [i32; 4], [i32; 4], [f64; 4])>>,
    hop_fwd: Vec<[[C64; 4]; 4]>,
    hop_bwd: Vec<[[C64; 4]; 4]>,
}

fn make_hop_spinors(
    is_d4: bool,
    r_w: f64,
    dirs: &[[i32; 4]],
) -> (Vec<[[C64; 4]; 4]>, Vec<[[C64; 4]; 4]>) {
    let (gammas, g5) = euclidean_gammas();
    let (ww, wd) = if is_d4 { (r_w / 6.0, 1.0 / 6.0) } else { (r_w, 1.0) };
    let mut hf = Vec::with_capacity(dirs.len());
    let mut hb = Vec::with_capacity(dirs.len());
    for &r in dirs {
        let mut rs = [[C64::ZERO; 4]; 4];
        for mu in 0..4 {
            if r[mu] != 0 {
                for sa in 0..4 {
                    for sb in 0..4 {
                        rs[sa][sb] = rs[sa][sb].add(gammas[mu][sa][sb].scale(r[mu] as f64));
                    }
                }
            }
        }
        let mut sf = [[C64::ZERO; 4]; 4];
        let mut sbw = [[C64::ZERO; 4]; 4];
        for sa in 0..4 {
            for sb in 0..4 {
                let id = if sa == sb {
                    C64::new(ww, 0.0)
                } else {
                    C64::ZERO
                };
                sf[sa][sb] = rs[sa][sb].scale(wd).sub(id).scale(0.5 * g5[sa]);
                sbw[sa][sb] = rs[sa][sb].scale(-wd).sub(id).scale(0.5 * g5[sa]);
            }
        }
        hf.push(sf);
        hb.push(sbw);
    }
    (hf, hb)
}

fn build_oblique_d4_torus(l: i32, r_w: f64) -> LatticeTorus {
    let d4_basis = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]];
    let mut flux_coords = Vec::new();
    let mut theta_coords = Vec::new();
    let mut idx = BTreeMap::new();
    for c0 in 0..l {
        for c1 in 0..l {
            for c2 in 0..l {
                for c3 in 0..l {
                    let id = flux_coords.len();
                    let c = [c0, c1, c2, c3];
                    let mut th = [0.0; 4];
                    for k in 0..4 {
                        for mu in 0..4 {
                            th[mu] += (c[k] * d4_basis[k][mu]) as f64 * (PI / (l as f64));
                        }
                    }
                    flux_coords.push(c);
                    theta_coords.push(th);
                    idx.insert(c, id);
                }
            }
        }
    }
    let n_sites = flux_coords.len();
    let roots = d4_pos_roots_12();
    let (hop_fwd, hop_bwd) = make_hop_spinors(true, r_w, &roots);
    let mut hops = vec![Vec::with_capacity(12); n_sites];
    for sid in 0..n_sites {
        let c = flux_coords[sid];
        for &r in &roots {
            let dc = d4_to_simple_basis(r);
            let cn = [
                (c[0] + dc[0]).rem_euclid(l),
                (c[1] + dc[1]).rem_euclid(l),
                (c[2] + dc[2]).rem_euclid(l),
                (c[3] + dc[3]).rem_euclid(l),
            ];
            let dth = [
                (r[0] as f64) * (PI / (l as f64)),
                (r[1] as f64) * (PI / (l as f64)),
                (r[2] as f64) * (PI / (l as f64)),
                (r[3] as f64) * (PI / (l as f64)),
            ];
            hops[sid].push((idx[&cn], r, dc, dth));
        }
    }
    LatticeTorus {
        n_sites,
        is_d4: true,
        l_side: l,
        flux_coords,
        theta_coords,
        hops,
        hop_fwd,
        hop_bwd,
    }
}

fn build_ortho_box_torus(is_d4: bool, l_box: i32, r_w: f64) -> LatticeTorus {
    let mut flux_coords = Vec::new();
    let mut theta_coords = Vec::new();
    let mut idx = BTreeMap::new();
    for x0 in 0..l_box {
        for x1 in 0..l_box {
            for x2 in 0..l_box {
                for x3 in 0..l_box {
                    if is_d4 && (x0 + x1 + x2 + x3) % 2 != 0 {
                        continue;
                    }
                    let id = flux_coords.len();
                    let c = [x0, x1, x2, x3];
                    flux_coords.push(c);
                    theta_coords.push([
                        (x0 as f64) * 2.0 * PI / (l_box as f64),
                        (x1 as f64) * 2.0 * PI / (l_box as f64),
                        (x2 as f64) * 2.0 * PI / (l_box as f64),
                        (x3 as f64) * 2.0 * PI / (l_box as f64),
                    ]);
                    idx.insert(c, id);
                }
            }
        }
    }
    let dirs: Vec<[i32; 4]> = if is_d4 {
        d4_pos_roots_12().to_vec()
    } else {
        vec![[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    };
    let (hop_fwd, hop_bwd) = make_hop_spinors(is_d4, r_w, &dirs);
    let n_sites = flux_coords.len();
    let mut hops = vec![Vec::with_capacity(dirs.len()); n_sites];
    for sid in 0..n_sites {
        let c = flux_coords[sid];
        for &r in &dirs {
            let cn = [
                (c[0] + r[0]).rem_euclid(l_box),
                (c[1] + r[1]).rem_euclid(l_box),
                (c[2] + r[2]).rem_euclid(l_box),
                (c[3] + r[3]).rem_euclid(l_box),
            ];
            let dth = [
                (r[0] as f64) * 2.0 * PI / (l_box as f64),
                (r[1] as f64) * 2.0 * PI / (l_box as f64),
                (r[2] as f64) * 2.0 * PI / (l_box as f64),
                (r[3] as f64) * 2.0 * PI / (l_box as f64),
            ];
            hops[sid].push((idx[&cn], r, r, dth));
        }
    }
    LatticeTorus {
        n_sites,
        is_d4,
        l_side: l_box,
        flux_coords,
        theta_coords,
        hops,
        hop_fwd,
        hop_bwd,
    }
}

fn su5_generators() -> Vec<[C64; 25]> {
    let mut gens = Vec::with_capacity(24);
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut g_sym = [C64::ZERO; 25];
            g_sym[a * 5 + b] = C64::I;
            g_sym[b * 5 + a] = C64::I;
            gens.push(g_sym);
            let mut g_anti = [C64::ZERO; 25];
            g_anti[a * 5 + b] = C64::ONE;
            g_anti[b * 5 + a] = C64::new(-1.0, 0.0);
            gens.push(g_anti);
        }
    }
    for k in 1..5usize {
        let mut g_cart = [C64::ZERO; 25];
        let norm = (2.0 / ((k * (k + 1)) as f64)).sqrt();
        for j in 0..k {
            g_cart[j * 5 + j] = C64::new(0.0, norm);
        }
        g_cart[k * 5 + k] = C64::new(0.0, -(k as f64) * norm);
        gens.push(g_cart);
    }
    gens
}

fn eval_continuum_a_parts(
    gens: &[[C64; 25]],
    p: [f64; 4],
) -> ([[C64; 25]; 4], [[C64; 25]; 4], [[C64; 25]; 4]) {
    let mut a0 = [[C64::ZERO; 25]; 4];
    let mut a1 = [[C64::ZERO; 25]; 4];
    let mut a2 = [[C64::ZERO; 25]; 4];
    let add_g = |dst: &mut [C64; 25], gi: usize, cf: f64| {
        for k in 0..25 {
            dst[k] = dst[k].add(gens[gi][k].scale(cf));
        }
    };
    add_g(&mut a0[0], 0, 0.14 * p[1].cos());
    add_g(&mut a1[0], 0, 0.25);
    add_g(&mut a0[1], 1, 0.12 * p[2].sin());
    add_g(&mut a2[1], 1, 0.22);
    add_g(&mut a0[2], 3, 0.13 * p[3].cos());
    add_g(&mut a1[2], 3, -0.20);
    add_g(&mut a0[3], 6, 0.15 * p[0].sin());
    add_g(&mut a2[3], 6, 0.24);
    add_g(&mut a0[0], 6, 0.15 * p[0].sin());
    add_g(&mut a0[1], 7, 0.11 * (p[0] + p[3]).cos());
    add_g(&mut a0[2], 7, -0.11 * (p[0] + p[3]).cos());
    add_g(&mut a0[3], 10, 0.13 * (p[1] + p[2]).sin());
    add_g(&mut a1[1], 10, 0.18);
    add_g(&mut a0[2], 14, 0.14 * p[2].cos());
    add_g(&mut a0[0], 14, -0.14 * p[2].cos());
    add_g(&mut a2[0], 14, 0.21);
    add_g(&mut a0[1], 15, 0.12 * p[1].sin());
    add_g(&mut a0[3], 15, 0.12 * p[1].sin());
    add_g(&mut a0[2], 18, 0.13 * (p[0] - p[2]).cos());
    add_g(&mut a2[2], 18, -0.19);
    add_g(&mut a0[0], 19, 0.11 * (p[1] - p[3]).sin());
    add_g(&mut a1[3], 19, 0.17);
    add_g(&mut a0[0], 23, 0.16 * (0.5 + 0.5 * p[0].cos()));
    add_g(&mut a0[1], 23, 0.16 * (0.5 + 0.5 * p[0].cos()));
    add_g(&mut a0[2], 23, 0.16 * (0.5 + 0.5 * p[0].cos()));
    add_g(&mut a1[2], 23, 0.20);
    add_g(&mut a0[3], 23, -0.16 * (0.5 + 0.5 * p[0].cos()));
    add_g(&mut a2[3], 23, 0.20);
    (a0, a1, a2)
}

fn su5_rep_fivebar_alg(x5: &[C64; 25]) -> Vec<C64> {
    x5.iter().map(|z| z.conj()).collect()
}

fn su5_rep_ten_alg(x5: &[C64; 25]) -> Vec<C64> {
    let mut pairs = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            pairs.push((i, j));
        }
    }
    let mut out = vec![C64::ZERO; 100];
    for (r, &(i, j)) in pairs.iter().enumerate() {
        for (c, &(k, l)) in pairs.iter().enumerate() {
            let mut v = C64::ZERO;
            if j == l {
                v = v.add(x5[i * 5 + k]);
            }
            if i == k {
                v = v.add(x5[j * 5 + l]);
            }
            if j == k {
                v = v.sub(x5[i * 5 + l]);
            }
            if i == l {
                v = v.sub(x5[j * 5 + k]);
            }
            out[r * 10 + c] = v;
        }
    }
    out
}

struct ScalarSpec {
    evals: Vec<f64>,
    n_neg: usize,
    n_pos: usize,
    e_neg: Vec<f64>,
    e_pos: Vec<f64>,
    q_neg: Vec<C64>,
    q_pos: Vec<C64>,
    q_neg_adj: Vec<C64>,
    q_pos_adj: Vec<C64>,
}

struct SplitBlock {
    mm: Vec<C64>,
    mp: Vec<C64>,
    pm: Vec<C64>,
    pp: Vec<C64>,
}

fn build_scalar_spec(
    torus: &LatticeTorus,
    q_charge: i32,
    r_w: f64,
    m_bare: f64,
    m01: i32,
    m23: i32,
) -> ScalarSpec {
    let (_, g5) = euclidean_gammas();
    let dim = torus.n_sites * 4;
    let mut hw = vec![C64::ZERO; dim * dim];
    let (ww, n_pos) = if torus.is_d4 {
        (r_w / 6.0, 12.0)
    } else {
        (r_w, 4.0)
    };
    let dm = n_pos * ww - m_bare;
    for x in 0..torus.n_sites {
        for s in 0..4 {
            let i = x * 4 + s;
            hw[i * dim + i] = C64::new(dm * g5[s], 0.0);
        }
        for (h_idx, &(y, _, dc, _)) in torus.hops[x].iter().enumerate() {
            let ur = if q_charge == 0 {
                C64::ONE
            } else {
                let th = (q_charge as f64)
                    * torus_flux_phase(torus.l_side, torus.flux_coords[x], dc, m01, m23);
                C64::new(th.cos(), th.sin())
            };
            let ua = ur.conj();
            let sf = &torus.hop_fwd[h_idx];
            let sbw = &torus.hop_bwd[h_idx];
            for sa in 0..4 {
                for sb in 0..4 {
                    hw[(x * 4 + sa) * dim + (y * 4 + sb)] =
                        hw[(x * 4 + sa) * dim + (y * 4 + sb)].add(sf[sa][sb].mul(ur));
                    hw[(y * 4 + sa) * dim + (x * 4 + sb)] =
                        hw[(y * 4 + sa) * dim + (x * 4 + sb)].add(sbw[sa][sb].mul(ua));
                }
            }
        }
    }
    let (evals, qm) = hermitian_eig_fast(dim, &hw);
    let n_neg = evals.iter().filter(|&&e| e < 0.0).count();
    let n_pos = dim - n_neg;
    let mut q_neg = vec![C64::ZERO; dim * n_neg];
    let mut q_pos = vec![C64::ZERO; dim * n_pos];
    for r in 0..dim {
        for c in 0..n_neg {
            q_neg[r * n_neg + c] = qm[r * dim + c];
        }
        for c in 0..n_pos {
            q_pos[r * n_pos + c] = qm[r * dim + (n_neg + c)];
        }
    }
    let q_neg_adj = mat_adj(dim, n_neg, &q_neg);
    let q_pos_adj = mat_adj(dim, n_pos, &q_pos);
    ScalarSpec {
        e_neg: evals[..n_neg].to_vec(),
        e_pos: evals[n_neg..].to_vec(),
        evals,
        n_neg,
        n_pos,
        q_neg,
        q_pos,
        q_neg_adj,
        q_pos_adj,
    }
}

fn apply_delta_hw_to_mat<F>(
    torus: &LatticeTorus,
    n_cols: usize,
    q_in: &[C64],
    entry_fwd_bwd: F,
) -> Vec<C64>
where
    F: Fn(usize, usize) -> (C64, C64),
{
    let dim = torus.n_sites * 4;
    let mut out = vec![C64::ZERO; dim * n_cols];
    for x in 0..torus.n_sites {
        for (h_idx, &(y, _, _, _)) in torus.hops[x].iter().enumerate() {
            let (df, db) = entry_fwd_bwd(x, h_idx);
            if df.norm_sqr() > 1e-32 {
                let sf = &torus.hop_fwd[h_idx];
                for sa in 0..4 {
                    let row_x = (x * 4 + sa) * n_cols;
                    for sb in 0..4 {
                        let w = sf[sa][sb].mul(df);
                        if w.norm_sqr() == 0.0 {
                            continue;
                        }
                        let row_y = (y * 4 + sb) * n_cols;
                        for col in 0..n_cols {
                            out[row_x + col] = out[row_x + col].add(w.mul(q_in[row_y + col]));
                        }
                    }
                }
            }
            if db.norm_sqr() > 1e-32 {
                let sbw = &torus.hop_bwd[h_idx];
                for sa in 0..4 {
                    let row_y = (y * 4 + sa) * n_cols;
                    for sb in 0..4 {
                        let w = sbw[sa][sb].mul(db);
                        if w.norm_sqr() == 0.0 {
                            continue;
                        }
                        let row_x = (x * 4 + sb) * n_cols;
                        for col in 0..n_cols {
                            out[row_y + col] = out[row_y + col].add(w.mul(q_in[row_x + col]));
                        }
                    }
                }
            }
        }
    }
    out
}

fn evaluate_rep_curvature(
    torus: &LatticeTorus,
    gens: &[[C64; 25]],
    specs: &[ScalarSpec; 3],
    m01: i32,
    m23: i32,
    is_ten: bool,
) -> (f64, f64) {
    let nc = if is_ten { 10usize } else { 5usize };
    let color_q: Vec<usize> = if !is_ten {
        vec![0, 2, 1, 1, 1]
    } else {
        vec![1, 2, 2, 2, 0, 0, 0, 1, 1, 1]
    };
    let n_hops = torus.hops[0].len();
    let mut du0 = vec![vec![Vec::new(); n_hops]; torus.n_sites];
    let mut du1 = vec![vec![Vec::new(); n_hops]; torus.n_sites];
    let mut du2 = vec![vec![Vec::new(); n_hops]; torus.n_sites];
    let mut du01 = vec![vec![Vec::new(); n_hops]; torus.n_sites];
    let mut du02 = vec![vec![Vec::new(); n_hops]; torus.n_sites];

    let shift = [0.23, 0.41, 0.59, 0.77];
    for x in 0..torus.n_sites {
        let base_th = torus.theta_coords[x];
        for (h_idx, &(_, r, dc, dth)) in torus.hops[x].iter().enumerate() {
            let th_flux = torus_flux_phase(torus.l_side, torus.flux_coords[x], dc, m01, m23);
            let mut u_diag = vec![C64::ONE; nc];
            for c in 0..nc {
                let q = match color_q[c] {
                    0 => -1.0,
                    2 => 1.0,
                    _ => 0.0,
                };
                u_diag[c] = C64::new((q * th_flux).cos(), (q * th_flux).sin());
            }
            let mid = [
                base_th[0] + 0.5 * dth[0] + shift[0],
                base_th[1] + 0.5 * dth[1] + shift[1],
                base_th[2] + 0.5 * dth[2] + shift[2],
                base_th[3] + 0.5 * dth[3] + shift[3],
            ];
            let (a0, a1, a2) = eval_continuum_a_parts(gens, mid);
            let mut x0 = [C64::ZERO; 25];
            let mut x1 = [C64::ZERO; 25];
            let mut x2 = [C64::ZERO; 25];
            for mu in 0..4 {
                if r[mu] != 0 {
                    let rf = r[mu] as f64;
                    for k in 0..25 {
                        x0[k] = x0[k].add(a0[mu][k].scale(rf));
                        x1[k] = x1[k].add(a1[mu][k].scale(rf));
                        x2[k] = x2[k].add(a2[mu][k].scale(rf));
                    }
                }
            }
            let r0 = if is_ten {
                su5_rep_ten_alg(&x0)
            } else {
                su5_rep_fivebar_alg(&x0)
            };
            let r1 = if is_ten {
                su5_rep_ten_alg(&x1)
            } else {
                su5_rep_fivebar_alg(&x1)
            };
            let r2 = if is_ten {
                su5_rep_ten_alg(&x2)
            } else {
                su5_rep_fivebar_alg(&x2)
            };
            let r0r1 = mat_mul_sq(nc, &r0, &r1);
            let r1r0 = mat_mul_sq(nc, &r1, &r0);
            let r01: Vec<C64> = (0..(nc * nc))
                .map(|k| r0r1[k].add(r1r0[k]).scale(0.5))
                .collect();
            let r0r2 = mat_mul_sq(nc, &r0, &r2);
            let r2r0 = mat_mul_sq(nc, &r2, &r0);
            let r02: Vec<C64> = (0..(nc * nc))
                .map(|k| r0r2[k].add(r2r0[k]).scale(0.5))
                .collect();
            let left_u = |m: &[C64]| -> Vec<C64> {
                let mut out = vec![C64::ZERO; nc * nc];
                for a in 0..nc {
                    for b in 0..nc {
                        out[a * nc + b] = u_diag[a].mul(m[a * nc + b]);
                    }
                }
                out
            };
            du0[x][h_idx] = left_u(&r0);
            du1[x][h_idx] = left_u(&r1);
            du2[x][h_idx] = left_u(&r2);
            du01[x][h_idx] = left_u(&r01);
            du02[x][h_idx] = left_u(&r02);
        }
    }

    let dim = torus.n_sites * 4;
    let build_split_table =
        |du: &[Vec<Vec<C64>>], need_diag: bool| -> Vec<Vec<Option<SplitBlock>>> {
            let mut tbl: Vec<Vec<Option<SplitBlock>>> =
                (0..nc).map(|_| (0..nc).map(|_| None).collect()).collect();
            for c1 in 0..nc {
                for c2 in c1..nc {
                    let mut any_nz = false;
                    for x in 0..torus.n_sites {
                        for h_idx in 0..n_hops {
                            if du[x][h_idx][c1 * nc + c2].norm_sqr() > 1e-32
                                || du[x][h_idx][c2 * nc + c1].norm_sqr() > 1e-32
                            {
                                any_nz = true;
                                break;
                            }
                        }
                        if any_nz {
                            break;
                        }
                    }
                    if !any_nz {
                        continue;
                    }
                    let s1 = &specs[color_q[c1]];
                    let s2 = &specs[color_q[c2]];
                    let w_pos = apply_delta_hw_to_mat(torus, s2.n_pos, &s2.q_pos, |x, h| {
                        (du[x][h][c1 * nc + c2], du[x][h][c2 * nc + c1].conj())
                    });
                    let mp = mat_mul_par(s1.n_neg, dim, s2.n_pos, &s1.q_neg_adj, &w_pos);
                    let pp = if need_diag {
                        mat_mul_par(s1.n_pos, dim, s2.n_pos, &s1.q_pos_adj, &w_pos)
                    } else {
                        Vec::new()
                    };
                    let (mm, pm) = if c1 == c2 && !need_diag {
                        (Vec::new(), mat_adj(s1.n_neg, s2.n_pos, &mp))
                    } else {
                        let w_neg = apply_delta_hw_to_mat(torus, s2.n_neg, &s2.q_neg, |x, h| {
                            (du[x][h][c1 * nc + c2], du[x][h][c2 * nc + c1].conj())
                        });
                        let mm = if need_diag {
                            mat_mul_par(s1.n_neg, dim, s2.n_neg, &s1.q_neg_adj, &w_neg)
                        } else {
                            Vec::new()
                        };
                        let pm = if c1 == c2 {
                            mat_adj(s1.n_neg, s2.n_pos, &mp)
                        } else {
                            mat_mul_par(s1.n_pos, dim, s2.n_neg, &s1.q_pos_adj, &w_neg)
                        };
                        (mm, pm)
                    };
                    if c1 != c2 {
                        tbl[c2][c1] = Some(SplitBlock {
                            mm: if need_diag {
                                mat_adj(s1.n_neg, s2.n_neg, &mm)
                            } else {
                                Vec::new()
                            },
                            pp: if need_diag {
                                mat_adj(s1.n_pos, s2.n_pos, &pp)
                            } else {
                                Vec::new()
                            },
                            mp: mat_adj(s1.n_pos, s2.n_neg, &pm),
                            pm: mat_adj(s1.n_neg, s2.n_pos, &mp),
                        });
                    }
                    tbl[c1][c2] = Some(SplitBlock { mm, mp, pm, pp });
                }
            }
            tbl
        };

    let a0 = build_split_table(&du0, true);
    let a1 = build_split_table(&du1, true);
    let a2 = build_split_table(&du2, true);
    let a01 = build_split_table(&du01, false);
    let a02 = build_split_table(&du02, false);

    let make_p_mp_pm =
        |atbl: &[Vec<Option<SplitBlock>>]| -> Vec<Vec<Option<(Vec<C64>, Vec<C64>)>>> {
            let mut p: Vec<Vec<Option<(Vec<C64>, Vec<C64>)>>> =
                (0..nc).map(|_| (0..nc).map(|_| None).collect()).collect();
            for c1 in 0..nc {
                let s1 = &specs[color_q[c1]];
                for c2 in 0..nc {
                    let Some(ref blk) = atbl[c1][c2] else {
                        continue;
                    };
                    let s2 = &specs[color_q[c2]];
                    let mut p_mp = vec![C64::ZERO; s1.n_neg * s2.n_pos];
                    for m in 0..s1.n_neg {
                        let am = -s1.e_neg[m];
                        for n in 0..s2.n_pos {
                            p_mp[m * s2.n_pos + n] =
                                blk.mp[m * s2.n_pos + n].scale(-1.0 / (am + s2.e_pos[n]));
                        }
                    }
                    let mut p_pm = vec![C64::ZERO; s1.n_pos * s2.n_neg];
                    for m in 0..s1.n_pos {
                        let am = s1.e_pos[m];
                        for n in 0..s2.n_neg {
                            p_pm[m * s2.n_neg + n] =
                                blk.pm[m * s2.n_neg + n].scale(-1.0 / (am - s2.e_neg[n]));
                        }
                    }
                    p[c1][c2] = Some((p_mp, p_pm));
                }
            }
            p
        };

    let p0p = make_p_mp_pm(&a0);
    let p1 = make_p_mp_pm(&a1);
    let p2 = make_p_mp_pm(&a2);

    let mut omega0 = 0.0f64;
    for c1 in 0..nc {
        let s1 = &specs[color_q[c1]];
        for c2 in 0..nc {
            let (Some((ref x_mp, _)), Some((_, ref y_pm))) = (&p1[c1][c2], &p2[c2][c1]) else {
                continue;
            };
            let s2 = &specs[color_q[c2]];
            let mut tr_im = 0.0;
            for m in 0..s1.n_neg {
                for n in 0..s2.n_pos {
                    tr_im += x_mp[m * s2.n_pos + n].mul(y_pm[n * s1.n_neg + m]).im;
                }
            }
            omega0 -= 2.0 * tr_im;
        }
    }

    let eval_term_b = |ak: &[Vec<Option<SplitBlock>>],
                       pk: &[Vec<Option<(Vec<C64>, Vec<C64>)>>],
                       a0k: &[Vec<Option<SplitBlock>>],
                       p_other: &[Vec<Option<(Vec<C64>, Vec<C64>)>>],
                       sign_out: f64|
     -> f64 {
        let mut acc = 0.0f64;
        for c1 in 0..nc {
            let s1 = &specs[color_q[c1]];
            for c2 in 0..nc {
                let Some((_, ref po_pm)) = p_other[c2][c1] else {
                    continue;
                };
                let s2 = &specs[color_q[c2]];
                let sz = s1.n_neg * s2.n_pos;
                let mut num = vec![C64::ZERO; sz];
                if let Some(ref blk) = a0k[c1][c2] {
                    for i in 0..sz {
                        num[i] = num[i].sub(blk.mp[i]);
                    }
                }
                for c3 in 0..nc {
                    let s3 = &specs[color_q[c3]];
                    if let (Some(ref b0), Some((ref y_mp, _))) = (&a0[c1][c3], &pk[c3][c2]) {
                        let prod = mat_mul_par(s1.n_neg, s3.n_neg, s2.n_pos, &b0.mm, y_mp);
                        for i in 0..sz {
                            num[i] = num[i].add(prod[i]);
                        }
                    }
                    if let (Some(ref bk), Some((ref y_mp, _))) = (&ak[c1][c3], &p0p[c3][c2]) {
                        let prod = mat_mul_par(s1.n_neg, s3.n_neg, s2.n_pos, &bk.mm, y_mp);
                        for i in 0..sz {
                            num[i] = num[i].add(prod[i]);
                        }
                    }
                    if let (Some((ref x_mp, _)), Some(ref bk)) = (&p0p[c1][c3], &ak[c3][c2]) {
                        let prod = mat_mul_par(s1.n_neg, s3.n_pos, s2.n_pos, x_mp, &bk.pp);
                        for i in 0..sz {
                            num[i] = num[i].sub(prod[i]);
                        }
                    }
                    if let (Some((ref x_mp, _)), Some(ref b0)) = (&pk[c1][c3], &a0[c3][c2]) {
                        let prod = mat_mul_par(s1.n_neg, s3.n_pos, s2.n_pos, x_mp, &b0.pp);
                        for i in 0..sz {
                            num[i] = num[i].sub(prod[i]);
                        }
                    }
                }
                let mut tr_im = 0.0f64;
                for m in 0..s1.n_neg {
                    let am = -s1.e_neg[m];
                    for n in 0..s2.n_pos {
                        let x_mn = num[m * s2.n_pos + n].scale(1.0 / (am + s2.e_pos[n]));
                        tr_im += x_mn.mul(po_pm[n * s1.n_neg + m]).im;
                    }
                }
                acc += sign_out * 2.0 * tr_im;
            }
        }
        acc
    };

    let tb1 = eval_term_b(&a1, &p1, &a01, &p2, -1.0);
    let tb2 = eval_term_b(&a2, &p2, &a02, &p1, 1.0);
    (omega0, tb1 + tb2)
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxHodgeSummary {
    pub oblique_d4_f_plus_sq: f64,
    pub oblique_d4_f_minus_sq: f64,
    pub oblique_d4_total_action_sq: f64,
    pub oblique_d4_topological_density: f64,
    pub oblique_d4_bogomolnyi_excess_fraction: f64,
    pub orthogonal_box_f_plus_sq: f64,
    pub orthogonal_box_f_minus_sq: f64,
    pub orthogonal_box_total_action_sq: f64,
    pub orthogonal_box_topological_density: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CurvatureScalingRow {
    pub label: String,
    pub lattice: String,
    pub geometry: String,
    pub side_length: i32,
    pub site_count: usize,
    pub mass_m0: f64,
    pub flux_pair: [i32; 2],
    pub index_ten: i32,
    pub index_fivebar: i32,
    pub min_abs_h_plus: f64,
    pub omega0_sum_abs: f64,
    pub omega1_ten: f64,
    pub omega1_fivebar: f64,
    pub omega1_sum: f64,
    pub ratio_ten_over_fivebar: f64,
    pub mixing_alpha: f64,
    pub relative_residual_abs_sum_over_ten: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Su5CurvatureScalingReport {
    pub flux_hodge_summary: FluxHodgeSummary,
    pub max_omega0_cancellation_error: f64,
    pub torus_scaling_rows: Vec<CurvatureScalingRow>,
    pub orthogonal_box4_comparison_rows: Vec<CurvatureScalingRow>,
}

fn run_single_torus_case(
    label: &str,
    lattice: &str,
    geometry: &str,
    torus: &LatticeTorus,
    r_w: f64,
    m_bare: f64,
    m01: i32,
    m23: i32,
    gens: &[[C64; 25]],
) -> CurvatureScalingRow {
    let (s_m, s_0, s_p) = thread::scope(|scope| {
        let h_m = scope.spawn(|| build_scalar_spec(torus, -1, r_w, m_bare, m01, m23));
        let h_0 = scope.spawn(|| build_scalar_spec(torus, 0, r_w, m_bare, m01, m23));
        let h_p = scope.spawn(|| build_scalar_spec(torus, 1, r_w, m_bare, m01, m23));
        (h_m.join().unwrap(), h_0.join().unwrap(), h_p.join().unwrap())
    });
    let ind_of = |s: &ScalarSpec| -> i32 { (s.n_neg as i32 - s.n_pos as i32) / 2 };
    let min_abs = s_p
        .evals
        .iter()
        .map(|e| e.abs())
        .fold(f64::INFINITY, f64::min);
    let i5 = ind_of(&s_p) + ind_of(&s_m) + 3 * ind_of(&s_0);
    let i10 = 3 * ind_of(&s_p) + 3 * ind_of(&s_m) + 4 * ind_of(&s_0);
    let specs = [s_m, s_0, s_p];
    let (o5_0, o5_1) = evaluate_rep_curvature(torus, gens, &specs, m01, m23, false);
    let (o10_0, o10_1) = evaluate_rep_curvature(torus, gens, &specs, m01, m23, true);
    let sum = o10_1 + o5_1;
    let rat = o10_1 / o5_1;
    let alpha = (-1.0 - rat) / (3.0 - rat);
    CurvatureScalingRow {
        label: label.to_string(),
        lattice: lattice.to_string(),
        geometry: geometry.to_string(),
        side_length: torus.l_side,
        site_count: torus.n_sites,
        mass_m0: m_bare,
        flux_pair: [m01, m23],
        index_ten: i10,
        index_fivebar: i5,
        min_abs_h_plus: min_abs,
        omega0_sum_abs: (o10_0 + o5_0).abs(),
        omega1_ten: o10_1,
        omega1_fivebar: o5_1,
        omega1_sum: sum,
        ratio_ten_over_fivebar: rat,
        mixing_alpha: alpha,
        relative_residual_abs_sum_over_ten: sum.abs() / o10_1.abs().max(1e-30),
    }
}

pub fn run_su5_curvature_scaling_audit(smoke: bool) -> Su5CurvatureScalingReport {
    let gens = su5_generators();
    let mut torus_scaling_rows = Vec::new();
    let mut orthogonal_box4_comparison_rows = Vec::new();
    let mut max_o0_err = 0.0f64;

    // 1. L = 2 -> 3 -> 4 scaling on oblique D_4 vs orthogonal Z^4.
    let scaling_ls: &[i32] = if smoke { &[2, 3] } else { &[2, 3, 4] };
    let configs: &[(&str, &str, bool, f64)] = if smoke {
        &[
            ("D4_oblique_M1.0", "D_4", true, 1.0),
            ("Z4_ortho_M1.4", "Z^4", false, 1.4),
        ]
    } else {
        &[
            ("D4_oblique_M1.0", "D_4", true, 1.0),
            ("D4_oblique_M0.8", "D_4", true, 0.8),
            ("Z4_ortho_M1.4", "Z^4", false, 1.4),
            ("Z4_ortho_M1.0", "Z^4", false, 1.0),
        ]
    };
    for &(prefix, lat, is_d4, m0) in configs {
        for &l in scaling_ls {
            // Skip oblique D_4 M=0.8 at L=2 where Wilson mass hits near-zero eigenvalue.
            if is_d4 && (m0 - 0.8).abs() < 1e-9 && l == 2 {
                continue;
            }
            let torus = if is_d4 {
                build_oblique_d4_torus(l, 1.0)
            } else {
                build_ortho_box_torus(false, l, 1.0)
            };
            let geom = if is_d4 { "oblique_simple_root" } else { "orthogonal_box" };
            let row = run_single_torus_case(
                &format!("{prefix}_L{l}"),
                lat,
                geom,
                &torus,
                1.0,
                m0,
                1,
                1,
                &gens,
            );
            if row.omega0_sum_abs > max_o0_err {
                max_o0_err = row.omega0_sum_abs;
            }
            torus_scaling_rows.push(row);
        }
    }

    // 2. Apples-to-apples orthogonal Euclidean box [0, 4)^4 comparison:
    //    D_4 (V = 128) vs Z^4 (V = 256) across ASD (1,1), NSD (2,1), and Q = 0 (1,0).
    let d4_box4 = build_ortho_box_torus(true, 4, 1.0);
    let box4_d4_cases: &[(&str, f64, i32, i32)] = if smoke {
        &[
            ("D4_ortho4_ASD_M1.0", 1.0, 1, 1),
            ("D4_ortho4_NSD_M1.0", 1.0, 2, 1),
        ]
    } else {
        &[
            ("D4_ortho4_ASD_M0.8", 0.8, 1, 1),
            ("D4_ortho4_ASD_M1.0", 1.0, 1, 1),
            ("D4_ortho4_NSD_M1.0", 1.0, 2, 1),
            ("D4_ortho4_Q0_M1.0", 1.0, 1, 0),
        ]
    };
    for &(lbl, m0, m01, m23) in box4_d4_cases {
        let row = run_single_torus_case(
            lbl,
            "D_4",
            "orthogonal_box",
            &d4_box4,
            1.0,
            m0,
            m01,
            m23,
            &gens,
        );
        if row.omega0_sum_abs > max_o0_err {
            max_o0_err = row.omega0_sum_abs;
        }
        orthogonal_box4_comparison_rows.push(row);
    }

    if !smoke {
        // Reuse exact already-computed orthogonal Z^4 [0, 4)^4 ASD rows from scaling table.
        for &(src_lbl, dst_lbl) in &[
            ("Z4_ortho_M1.4_L4", "Z4_ortho4_ASD_M1.4"),
            ("Z4_ortho_M1.0_L4", "Z4_ortho4_ASD_M1.0"),
        ] {
            if let Some(found) = torus_scaling_rows.iter().find(|r| r.label == src_lbl) {
                let mut cloned = found.clone();
                cloned.label = dst_lbl.to_string();
                orthogonal_box4_comparison_rows.push(cloned);
            }
        }
        let z4_box4 = build_ortho_box_torus(false, 4, 1.0);
        for &(lbl, m0, m01, m23) in &[
            ("Z4_ortho4_NSD_M1.4", 1.4, 2, 1),
            ("Z4_ortho4_Q0_M1.4", 1.4, 1, 0),
        ] {
            let row = run_single_torus_case(
                lbl,
                "Z^4",
                "orthogonal_box",
                &z4_box4,
                1.0,
                m0,
                m01,
                m23,
                &gens,
            );
            if row.omega0_sum_abs > max_o0_err {
                max_o0_err = row.omega0_sum_abs;
            }
            orthogonal_box4_comparison_rows.push(row);
        }
    }

    Su5CurvatureScalingReport {
        flux_hodge_summary: FluxHodgeSummary {
            oblique_d4_f_plus_sq: 11.0 / 8.0,
            oblique_d4_f_minus_sq: 3.0 / 8.0,
            oblique_d4_total_action_sq: 7.0 / 4.0,
            oblique_d4_topological_density: 1.0,
            oblique_d4_bogomolnyi_excess_fraction: 0.75,
            orthogonal_box_f_plus_sq: 0.0,
            orthogonal_box_f_minus_sq: 2.0,
            orthogonal_box_total_action_sq: 2.0,
            orthogonal_box_topological_density: -2.0,
        },
        max_omega0_cancellation_error: max_o0_err,
        torus_scaling_rows,
        orthogonal_box4_comparison_rows,
    }
}
