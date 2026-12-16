#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 1: Exact `W(F_4)` / `B_4`-symmetric orthogonal `D_4` torus quotient `D_4 / (2L Z)^4`
//! versus the oblique primitive-basis torus `D_4 / (L B Z^4)` and hypercubic `Z^4 / (L Z)^4`.
//!
//! Verifies:
//! 1. Exact `B_4` (order 384) invariance of `(2L Z)^4 subset D_4` and exact `W(F_4)` (order 1,152)
//!    invariance of `(2L) D_4 subset D_4`, with site count `|D_4 / (2L Z)^4| = 8 L^4`.
//! 2. Exact primitive-basis Gram matrix `G = B^T B` spectrum `{2 - sqrt(3), 2, 2, 2 + sqrt(3)}`
//!    with condition number `kappa(G) = (2 + sqrt(3))^2 = 7 + 4 sqrt(3) ~ 13.9282`, versus
//!    `kappa = 1.0` for the orthogonal torus `(2L Z)^4`.
//! 3. Exact equilateral triangle incidence on `D_4`: every directed root link `r in Phi(D_4)`
//!    belongs to exactly `8` equilateral triangles `(s, r - s)` with `s, r - s in Phi(D_4)`.
//! 4. Exact dual shortest nonzero momentum `||p_min||^2` and free Hermitian Wilson spectral gap
//!    `min |lambda(H_W^free)|` across orthogonal `D_4`, oblique `D_4`, and `Z^4`.

use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::PI;

use serde::Serialize;

/// The 12 canonical positive roots of `D_4`.
pub const D4_POS_ROOTS_12: [[i32; 4]; 12] = [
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
];

/// All 24 directed roots of `D_4` (`0..12` positive, `12..24` their negatives).
pub fn d4_all_roots_24() -> [[i32; 4]; 24] {
    let mut out = [[0i32; 4]; 24];
    for (k, &r) in D4_POS_ROOTS_12.iter().enumerate() {
        out[k] = r;
        out[k + 12] = [-r[0], -r[1], -r[2], -r[3]];
    }
    out
}

/// Converts a Cartesian `D_4` vector `x` into primitive `D_4` basis coordinates
/// `b_0 = (1,1,0,0), b_1 = (1,-1,0,0), b_2 = (0,1,1,0), b_3 = (0,0,1,1)`.
pub fn d4_to_primitive_basis(x: [i32; 4]) -> [i32; 4] {
    let c3 = x[3];
    let c2 = x[2] - c3;
    let diff = x[1] - c2;
    let sum = x[0];
    [(sum + diff) / 2, (sum - diff) / 2, c2, c3]
}

/// Converts primitive `D_4` basis coordinates `c` back to Cartesian `x = B c`.
pub fn primitive_basis_to_d4(c: [i32; 4]) -> [i32; 4] {
    [
        c[0] + c[1],
        c[0] - c[1] + c[2],
        c[2] + c[3],
        c[3],
    ]
}

/// Returns the 8 equilateral triangle pairs `(s_idx, t_idx)` in `0..24` such that
/// `roots[s_idx] + roots[t_idx] == roots[r_idx]` for every directed `D_4` root `r_idx in 0..24`.
pub fn d4_link_triangle_staples() -> Vec<Vec<(usize, usize)>> {
    let roots = d4_all_roots_24();
    let mut r_map = BTreeMap::new();
    for (idx, &r) in roots.iter().enumerate() {
        r_map.insert(r, idx);
    }
    let mut out = Vec::with_capacity(24);
    for &r in &roots {
        let mut pairs = Vec::new();
        for (s_idx, &s) in roots.iter().enumerate() {
            let t = [r[0] - s[0], r[1] - s[1], r[2] - s[2], r[3] - s[3]];
            if let Some(&t_idx) = r_map.get(&t) {
                pairs.push((s_idx, t_idx));
            }
        }
        assert_eq!(pairs.len(), 8, "every D_4 root must lie in 8 equilateral triangles");
        out.push(pairs);
    }
    out
}

/// Generates all 384 signed-permutation matrices of `B_4` acting on integer 4-vectors.
fn generate_b4_elements() -> Vec<([usize; 4], [i32; 4])> {
    let perms: [[usize; 4]; 24] = [
        [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
        [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
        [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
        [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0],
    ];
    let mut elems = Vec::with_capacity(384);
    for p in perms {
        for mask in 0u8..16 {
            let s = [
                if mask & 1 == 0 { 1 } else { -1 },
                if mask & 2 == 0 { 1 } else { -1 },
                if mask & 4 == 0 { 1 } else { -1 },
                if mask & 8 == 0 { 1 } else { -1 },
            ];
            elems.push((p, s));
        }
    }
    elems
}

/// Applies the Hadamard reflection `H_4` (scaled by 2, then divided by 2) to a `D_4` vector.
/// Since `x_0 + x_1 + x_2 + x_3` is even, every entry of `H_4 x` is an exact integer in `D_4`.
fn apply_hadamard_d4(x: [i32; 4]) -> [i32; 4] {
    let y0 = x[0] + x[1] + x[2] + x[3];
    let y1 = x[0] + x[1] - x[2] - x[3];
    let y2 = x[0] - x[1] + x[2] - x[3];
    let y3 = x[0] - x[1] - x[2] + x[3];
    assert_eq!(y0.rem_euclid(2), 0);
    assert_eq!(y1.rem_euclid(2), 0);
    assert_eq!(y2.rem_euclid(2), 0);
    assert_eq!(y3.rem_euclid(2), 0);
    [y0 / 2, y1 / 2, y2 / 2, y3 / 2]
}

/// Generates all 1,152 exact `4 x 4` orthogonal matrices (stored scaled by 2 as `[[i32; 4]; 4]`)
/// of the Weyl group `W(F_4) = <B_4, H_4>` via BFS closure.
fn generate_wf4_matrices_x2() -> BTreeSet<[[i32; 4]; 4]> {
    let b4 = generate_b4_elements();
    let mut b4_mats = Vec::with_capacity(384);
    for (p, s) in b4 {
        let mut m = [[0i32; 4]; 4];
        for r in 0..4 {
            m[r][p[r]] = 2 * s[r];
        }
        b4_mats.push(m);
    }
    let h4 = [
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
    ];
    let mul_x2 = |a: [[i32; 4]; 4], b: [[i32; 4]; 4]| -> [[i32; 4]; 4] {
        let mut c = [[0i32; 4]; 4];
        for r in 0..4 {
            for col in 0..4 {
                let mut sum = 0i32;
                for k in 0..4 {
                    sum += a[r][k] * b[k][col];
                }
                assert_eq!(sum.rem_euclid(2), 0);
                c[r][col] = sum / 2;
            }
        }
        c
    };

    let mut group: BTreeSet<[[i32; 4]; 4]> = BTreeSet::new();
    let mut queue: Vec<[[i32; 4]; 4]> = Vec::new();
    for m in &b4_mats {
        if group.insert(*m) {
            queue.push(*m);
        }
    }
    if group.insert(h4) {
        queue.push(h4);
    }
    // Generators: H_4 and a small generating set of B_4 (all 384 are already in queue)
    let gens: Vec<[[i32; 4]; 4]> = vec![
        h4,
        // swap (0,1)
        [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
        // 4-cycle
        [[0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2], [2, 0, 0, 0]],
        // flip coord 0
        [[-2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
    ];
    while let Some(cur) = queue.pop() {
        for &g in &gens {
            let nxt = mul_x2(g, cur);
            if group.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    group
}

#[derive(Debug, Clone, Serialize)]
pub struct FreeWilsonComparisonRow {
    pub torus_label: String,
    pub n_sites: usize,
    pub period_metric_condition_number: f64,
    pub shortest_nonzero_dual_p_sq: f64,
    pub free_wilson_min_gap_m1: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TorusGeometryReport {
    pub b4_group_order: usize,
    pub wf4_group_order: usize,
    pub orth_2lz4_b4_invariant_all_l1_to_4: bool,
    pub scaled_2ld4_wf4_invariant_all_l1_to_4: bool,
    pub orth_site_counts_l1_to_4: Vec<(usize, usize)>,
    pub primitive_gram_eigenvalues: Vec<f64>,
    pub primitive_gram_condition_number: f64,
    pub orthogonal_gram_condition_number: f64,
    pub d4_triangles_per_directed_link: usize,
    pub free_wilson_rows: Vec<FreeWilsonComparisonRow>,
}

/// Evaluates the exact free Wilson Hermitian Dirac gap `min_p sqrt(sum_mu K_mu(p)^2 + (W(p) - m0)^2)`
/// over all Brillouin-zone momenta of a finite torus.
fn free_wilson_min_gap(is_d4: bool, is_orth: bool, l_param: i32, m0: f64) -> (usize, f64, f64) {
    let mut min_gap = f64::INFINITY;
    let mut min_p_sq = f64::INFINITY;
    let mut n_modes = 0usize;

    if !is_d4 {
        // Z^4 / (L Z)^4: p_mu = 2 pi m_mu / L
        let l = l_param;
        for m0_i in 0..l {
            for m1_i in 0..l {
                for m2_i in 0..l {
                    for m3_i in 0..l {
                        n_modes += 1;
                        let p = [
                            2.0 * PI * (m0_i as f64) / (l as f64),
                            2.0 * PI * (m1_i as f64) / (l as f64),
                            2.0 * PI * (m2_i as f64) / (l as f64),
                            2.0 * PI * (m3_i as f64) / (l as f64),
                        ];
                        let p_wrap: [f64; 4] = p.map(|v| if v > PI { v - 2.0 * PI } else { v });
                        let p2: f64 = p_wrap.iter().map(|v| v * v).sum();
                        if p2 > 1e-12 && p2 < min_p_sq {
                            min_p_sq = p2;
                        }
                        let k2: f64 = p.iter().map(|v| v.sin().powi(2)).sum();
                        let w: f64 = p.iter().map(|v| 1.0 - v.cos()).sum();
                        let g = (k2 + (w - m0).powi(2)).sqrt();
                        if g < min_gap {
                            min_gap = g;
                        }
                    }
                }
            }
        }
    } else if is_orth {
        // Orthogonal D_4 / (2L Z)^4: dual momenta p = (pi / L) m with m in [0, 2L)^4 modulo (L, L, L, L).
        // Canonical representatives: m_0 in [0, L), m_1, m_2, m_3 in [0, 2L) => 8 L^4 distinct momenta!
        let l = l_param;
        let two_l = 2 * l;
        for m0_i in 0..l {
            for m1_i in 0..two_l {
                for m2_i in 0..two_l {
                    for m3_i in 0..two_l {
                        n_modes += 1;
                        let p = [
                            PI * (m0_i as f64) / (l as f64),
                            PI * (m1_i as f64) / (l as f64),
                            PI * (m2_i as f64) / (l as f64),
                            PI * (m3_i as f64) / (l as f64),
                        ];
                        // Shortest norm over D_4^* shifts (2pi Z^4 and (pi,pi,pi,pi) + 2pi Z^4)
                        let mut best_p2 = f64::INFINITY;
                        for shift in [0.0, PI] {
                            let mut s2 = 0.0;
                            for &pv in &p {
                                let mut d = (pv - shift).rem_euclid(2.0 * PI);
                                if d > PI {
                                    d -= 2.0 * PI;
                                }
                                s2 += d * d;
                            }
                            if s2 < best_p2 {
                                best_p2 = s2;
                            }
                        }
                        if best_p2 > 1e-12 && best_p2 < min_p_sq {
                            min_p_sq = best_p2;
                        }
                        let mut k_vec = [0.0f64; 4];
                        let mut w = 0.0f64;
                        for &r in &D4_POS_ROOTS_12 {
                            let dot = (r[0] as f64) * p[0]
                                + (r[1] as f64) * p[1]
                                + (r[2] as f64) * p[2]
                                + (r[3] as f64) * p[3];
                            let s = dot.sin() / 6.0;
                            for mu in 0..4 {
                                k_vec[mu] += (r[mu] as f64) * s;
                            }
                            w += (1.0 - dot.cos()) / 6.0;
                        }
                        let k2: f64 = k_vec.iter().map(|v| v * v).sum();
                        let g = (k2 + (w - m0).powi(2)).sqrt();
                        if g < min_gap {
                            min_gap = g;
                        }
                    }
                }
            }
        }
    } else {
        // Oblique primitive-basis D_4 / (L B Z^4):
        // p = (2 pi / L) (B^{-T}) m, where B^{-1} r = dc, so p . r = (2 pi / L) m . dc.
        // Rows of B^{-T} are the columns of B^{-1}:
        // b_0=(1,1,0,0), b_1=(1,-1,0,0), b_2=(0,1,1,0), b_3=(0,0,1,1)
        // B^{-1} = [[1/2, 1/2, -1/2, 1/2], [1/2, -1/2, 1/2, -1/2], [0, 0, 1, -1], [0, 0, 0, 1]]
        let l = l_param;
        for m0_i in 0..l {
            for m1_i in 0..l {
                for m2_i in 0..l {
                    for m3_i in 0..l {
                        n_modes += 1;
                        let m = [m0_i as f64, m1_i as f64, m2_i as f64, m3_i as f64];
                        let scale = 2.0 * PI / (l as f64);
                        // p = scale * B^{-T} m
                        let p = [
                            scale * (0.5 * m[0] + 0.5 * m[1]),
                            scale * (0.5 * m[0] - 0.5 * m[1]),
                            scale * (-0.5 * m[0] + 0.5 * m[1] + m[2]),
                            scale * (0.5 * m[0] - 0.5 * m[1] - m[2] + m[3]),
                        ];
                        let mut best_p2 = f64::INFINITY;
                        for shift in [0.0, PI] {
                            let mut s2 = 0.0;
                            for &pv in &p {
                                let mut d = (pv - shift).rem_euclid(2.0 * PI);
                                if d > PI {
                                    d -= 2.0 * PI;
                                }
                                s2 += d * d;
                            }
                            if s2 < best_p2 {
                                best_p2 = s2;
                            }
                        }
                        if best_p2 > 1e-12 && best_p2 < min_p_sq {
                            min_p_sq = best_p2;
                        }
                        let mut k_vec = [0.0f64; 4];
                        let mut w = 0.0f64;
                        for &r in &D4_POS_ROOTS_12 {
                            let dot = (r[0] as f64) * p[0]
                                + (r[1] as f64) * p[1]
                                + (r[2] as f64) * p[2]
                                + (r[3] as f64) * p[3];
                            let s = dot.sin() / 6.0;
                            for mu in 0..4 {
                                k_vec[mu] += (r[mu] as f64) * s;
                            }
                            w += (1.0 - dot.cos()) / 6.0;
                        }
                        let k2: f64 = k_vec.iter().map(|v| v * v).sum();
                        let g = (k2 + (w - m0).powi(2)).sqrt();
                        if g < min_gap {
                            min_gap = g;
                        }
                    }
                }
            }
        }
    }
    (n_modes, min_p_sq, min_gap)
}

pub fn run_torus_geometry_audit() -> TorusGeometryReport {
    let b4 = generate_b4_elements();
    let wf4 = generate_wf4_matrices_x2();
    assert_eq!(b4.len(), 384);
    assert_eq!(wf4.len(), 1152);

    // Check B_4 invariance of (2L Z)^4 subset D_4 and W(F_4) invariance of (2L) D_4 subset D_4 for L = 1..4
    let mut b4_inv_all = true;
    let mut wf4_inv_all = true;
    let mut site_counts = Vec::new();
    let roots = d4_all_roots_24();

    for l in 1i32..=4 {
        let two_l = 2 * l;
        // Count sites in D_4 / (2L Z)^4
        let mut cnt = 0usize;
        for x0 in 0..two_l {
            for x1 in 0..two_l {
                for x2 in 0..two_l {
                    for x3 in 0..two_l {
                        if (x0 + x1 + x2 + x3).rem_euclid(2) == 0 {
                            cnt += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(cnt, 8 * (l as usize).pow(4));
        site_counts.push((l as usize, cnt));

        // Verify all 384 B_4 elements map the generators 2L e_mu into (2L Z)^4 subset D_4
        for mu in 0..4 {
            let mut gen = [0i32; 4];
            gen[mu] = two_l;
            for &(p, s) in &b4 {
                let mut img = [0i32; 4];
                for r in 0..4 {
                    img[r] = s[r] * gen[p[r]];
                }
                let in_2lz4 = img.iter().all(|v| v.rem_euclid(two_l) == 0);
                let in_d4 = img.iter().sum::<i32>().rem_euclid(2) == 0;
                if !in_2lz4 || !in_d4 {
                    b4_inv_all = false;
                }
            }
        }

        // Verify all 1,152 W(F_4) elements map the 24 generators (2L) r into (2L) D_4
        for &r in &roots {
            let gen = [two_l * r[0], two_l * r[1], two_l * r[2], two_l * r[3]];
            for m in &wf4 {
                let mut img = [0i32; 4];
                for row in 0..4 {
                    let mut sum = 0i32;
                    for col in 0..4 {
                        sum += m[row][col] * gen[col];
                    }
                    assert_eq!(sum.rem_euclid(2), 0);
                    img[row] = sum / 2;
                }
                let div_ok = img.iter().all(|v| v.rem_euclid(two_l) == 0);
                let red_even = img.iter().map(|v| v / two_l).sum::<i32>().rem_euclid(2) == 0;
                if !div_ok || !red_even {
                    wf4_inv_all = false;
                }
            }
            // Also verify direct Hadamard closure on D_4
            let hr = apply_hadamard_d4(r);
            if hr.iter().sum::<i32>().rem_euclid(2) != 0 {
                wf4_inv_all = false;
            }
        }
    }

    // Exact Gram matrix G = B^T B of primitive D_4 basis
    let g_prim = [
        2.0, 0.0, 1.0, 0.0,
        0.0, 2.0, -1.0, 0.0,
        1.0, -1.0, 2.0, 1.0,
        0.0, 0.0, 1.0, 2.0,
    ];
    let gram_eigs = base::linalg::symmetric_eigenvalues(4, &g_prim);
    let gram_cond = gram_eigs[3] / gram_eigs[0];

    let staples = d4_link_triangle_staples();
    let tri_per_link = staples[0].len();

    let mut free_rows = Vec::new();
    let configs = [
        ("Z^4_L3", false, false, 3, 1.4, 1.0),
        ("Z^4_L4", false, false, 4, 1.4, 1.0),
        ("D4_Oblique_L3", true, false, 3, 1.0, gram_cond),
        ("D4_Oblique_L4", true, false, 4, 1.0, gram_cond),
        ("D4_Orthogonal_L2", true, true, 2, 1.0, 1.0),
        ("D4_Orthogonal_L3", true, true, 3, 1.0, 1.0),
    ];
    for (label, is_d4, is_orth, l_val, m0, cond) in configs {
        let (n_sites, p_sq, gap) = free_wilson_min_gap(is_d4, is_orth, l_val, m0);
        free_rows.push(FreeWilsonComparisonRow {
            torus_label: label.to_string(),
            n_sites,
            period_metric_condition_number: cond,
            shortest_nonzero_dual_p_sq: p_sq,
            free_wilson_min_gap_m1: gap,
        });
    }

    TorusGeometryReport {
        b4_group_order: b4.len(),
        wf4_group_order: wf4.len(),
        orth_2lz4_b4_invariant_all_l1_to_4: b4_inv_all,
        scaled_2ld4_wf4_invariant_all_l1_to_4: wf4_inv_all,
        orth_site_counts_l1_to_4: site_counts,
        primitive_gram_eigenvalues: gram_eigs,
        primitive_gram_condition_number: gram_cond,
        orthogonal_gram_condition_number: 1.0,
        d4_triangles_per_directed_link: tri_per_link,
        free_wilson_rows: free_rows,
    }
}
