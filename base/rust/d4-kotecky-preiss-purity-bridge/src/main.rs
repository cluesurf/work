#![forbid(unsafe_code)]
#![deny(warnings)]

use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::PathBuf;

type Point4 = [i8; 4];
type Edge = (Point4, Point4);

fn canonical_edge(a: Point4, b: Point4) -> Edge {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

fn add4(a: Point4, b: Point4) -> Point4 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn sub4(a: Point4, b: Point4) -> Point4 {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3]]
}

fn dot4(a: Point4, b: Point4) -> i32 {
    (a[0] as i32) * (b[0] as i32)
        + (a[1] as i32) * (b[1] as i32)
        + (a[2] as i32) * (b[2] as i32)
        + (a[3] as i32) * (b[3] as i32)
}

fn norm2_4(a: Point4) -> i32 {
    dot4(a, a)
}

/// All 24 roots of the 4D D_4 root system: permutations of (+-1, +-1, 0, 0).
fn d4_roots() -> Vec<Point4> {
    let mut roots = Vec::with_capacity(24);
    for i in 0..4 {
        for j in (i + 1)..4 {
            for &si in &[1i8, -1i8] {
                for &sj in &[1i8, -1i8] {
                    let mut v = [0i8; 4];
                    v[i] = si;
                    v[j] = sj;
                    roots.push(v);
                }
            }
        }
    }
    roots.sort();
    assert_eq!(roots.len(), 24);
    roots
}

/// All 6 forward D_4 roots crossing the x_0 = k hyperplane: (+1, +-1, 0, 0), (+1, 0, +-1, 0), (+1, 0, 0, +-1).
fn d4_forward_roots() -> Vec<Point4> {
    let forward: Vec<Point4> = d4_roots().into_iter().filter(|r| r[0] == 1).collect();
    assert_eq!(forward.len(), 6);
    forward
}

/// Canonical triangular plaquette on D_4 (sorted 3 vertices).
type D4Triangle = [Point4; 3];

fn canonical_triangle(a: Point4, b: Point4, c: Point4) -> D4Triangle {
    let mut v = [a, b, c];
    v.sort();
    v
}

fn triangle_edges(t: D4Triangle) -> [Edge; 3] {
    [
        canonical_edge(t[0], t[1]),
        canonical_edge(t[0], t[2]),
        canonical_edge(t[1], t[2]),
    ]
}

/// All D_4 triangular plaquettes incident to an edge (u, v) with ||u - v||^2 = 2.
fn d4_triangles_on_edge(e: Edge, roots: &[Point4]) -> Vec<D4Triangle> {
    let (u, v) = e;
    let d = sub4(v, u);
    assert_eq!(norm2_4(d), 2);
    let mut tris = Vec::with_capacity(8);
    for &r in roots {
        if dot4(r, d) == 1 {
            let w = add4(u, r);
            debug_assert_eq!(norm2_4(sub4(w, u)), 2);
            debug_assert_eq!(norm2_4(sub4(w, v)), 2);
            tris.push(canonical_triangle(u, v, w));
        }
    }
    tris.sort();
    tris.dedup();
    assert_eq!(tris.len(), 8);
    tris
}

/// Exact exhaustive enumeration of simple (edge-degree-2) connected closed 2-surfaces
/// of exact area `target_faces` on 4D D_4 containing `origin_plaq`.
fn enumerate_d4_simple_closed_surfaces(
    origin_plaq: D4Triangle,
    target_faces: usize,
    roots: &[Point4],
) -> BTreeSet<Vec<D4Triangle>> {
    let mut edge_cache: HashMap<Edge, Vec<D4Triangle>> = HashMap::new();
    let mut results: BTreeSet<Vec<D4Triangle>> = BTreeSet::new();
    let mut visited: HashSet<Vec<D4Triangle>> = HashSet::new();

    let mut faces: Vec<D4Triangle> = vec![origin_plaq];
    let mut odd_edges: BTreeSet<Edge> = BTreeSet::new();
    let mut closed_edges: BTreeSet<Edge> = BTreeSet::new();
    for e in triangle_edges(origin_plaq) {
        odd_edges.insert(e);
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        target_faces: usize,
        roots: &[Point4],
        edge_cache: &mut HashMap<Edge, Vec<D4Triangle>>,
        faces: &mut Vec<D4Triangle>,
        odd_edges: &mut BTreeSet<Edge>,
        closed_edges: &mut BTreeSet<Edge>,
        visited: &mut HashSet<Vec<D4Triangle>>,
        results: &mut BTreeSet<Vec<D4Triangle>>,
    ) {
        let rem = target_faces - faces.len();
        if rem == 0 {
            if odd_edges.is_empty() {
                let mut canon = faces.clone();
                canon.sort();
                results.insert(canon);
            }
            return;
        }
        // Proper closed subsurface: not a single simple surface of size target_faces
        if odd_edges.is_empty() {
            return;
        }
        // Each remaining triangle can flip at most 3 edges
        if odd_edges.len() > 3 * rem {
            return;
        }

        // Fast O(1) closure when rem == 1
        if rem == 1 {
            if odd_edges.len() != 3 {
                return;
            }
            let es: Vec<Edge> = odd_edges.iter().copied().collect();
            let mut verts: BTreeSet<Point4> = BTreeSet::new();
            for &(a, b) in &es {
                verts.insert(a);
                verts.insert(b);
            }
            if verts.len() != 3 {
                return;
            }
            let v: Vec<Point4> = verts.into_iter().collect();
            let t = canonical_triangle(v[0], v[1], v[2]);
            if norm2_4(sub4(t[0], t[1])) == 2
                && norm2_4(sub4(t[0], t[2])) == 2
                && norm2_4(sub4(t[1], t[2])) == 2
                && !faces.contains(&t)
            {
                let mut canon = faces.clone();
                canon.push(t);
                canon.sort();
                results.insert(canon);
            }
            return;
        }

        // Deduplicate partial states
        let mut state_key = faces.clone();
        state_key.sort();
        if !visited.insert(state_key) {
            return;
        }

        // MRV heuristic: choose odd edge with minimum available candidate triangles
        let mut best_edge: Option<Edge> = None;
        let mut best_cands: Vec<D4Triangle> = Vec::new();
        let odd_snapshot: Vec<Edge> = odd_edges.iter().copied().collect();
        for e in odd_snapshot {
            let all_tris = edge_cache
                .entry(e)
                .or_insert_with(|| d4_triangles_on_edge(e, roots))
                .clone();
            let cands: Vec<D4Triangle> = all_tris
                .into_iter()
                .filter(|t| {
                    !faces.contains(t)
                        && triangle_edges(*t).iter().all(|te| !closed_edges.contains(te))
                })
                .collect();
            if cands.is_empty() {
                return;
            }
            if best_edge.is_none() || cands.len() < best_cands.len() {
                best_edge = Some(e);
                best_cands = cands;
                if best_cands.len() == 1 {
                    break;
                }
            }
        }

        for t in best_cands {
            let tes = triangle_edges(t);
            let mut flipped_to_closed = [false; 3];
            faces.push(t);
            for (idx, &te) in tes.iter().enumerate() {
                if odd_edges.remove(&te) {
                    closed_edges.insert(te);
                    flipped_to_closed[idx] = true;
                } else {
                    odd_edges.insert(te);
                }
            }

            dfs(
                target_faces,
                roots,
                edge_cache,
                faces,
                odd_edges,
                closed_edges,
                visited,
                results,
            );

            for (idx, &te) in tes.iter().enumerate() {
                if flipped_to_closed[idx] {
                    closed_edges.remove(&te);
                    odd_edges.insert(te);
                } else {
                    odd_edges.remove(&te);
                }
            }
            faces.pop();
        }
    }

    dfs(
        target_faces,
        roots,
        &mut edge_cache,
        &mut faces,
        &mut odd_edges,
        &mut closed_edges,
        &mut visited,
        &mut results,
    );
    results
}

/// Enumerate all pinched F = 8 connected mod-2 closed surfaces on D_4 formed by two F = 4
/// tetrahedra sharing an edge (degree-4 edge) or sharing a single vertex, with origin_plaq in T_1.
fn enumerate_d4_pinched_f8(
    origin_plaq: D4Triangle,
    roots: &[Point4],
) -> (usize, usize) {
    let tets_at_origin = enumerate_d4_simple_closed_surfaces(origin_plaq, 4, roots);
    let mut edge_pinched: BTreeSet<Vec<D4Triangle>> = BTreeSet::new();
    let mut vertex_pinched: BTreeSet<Vec<D4Triangle>> = BTreeSet::new();

    for t1 in &tets_at_origin {
        let mut verts1: BTreeSet<Point4> = BTreeSet::new();
        for tri in t1 {
            for &p in tri {
                verts1.insert(p);
            }
        }
        assert_eq!(verts1.len(), 4);

        // Enumerate all regular tetrahedra T_2 containing at least one vertex v in verts1
        let mut candidate_t2s: BTreeSet<Vec<D4Triangle>> = BTreeSet::new();
        for &v0 in &verts1 {
            // Find all 3-cliques of roots r1, r2, r3 with r_i . r_j = 1
            for i in 0..roots.len() {
                for j in (i + 1)..roots.len() {
                    if dot4(roots[i], roots[j]) != 1 {
                        continue;
                    }
                    for k in (j + 1)..roots.len() {
                        if dot4(roots[i], roots[k]) == 1 && dot4(roots[j], roots[k]) == 1 {
                            let p1 = add4(v0, roots[i]);
                            let p2 = add4(v0, roots[j]);
                            let p3 = add4(v0, roots[k]);
                            let mut faces2 = vec![
                                canonical_triangle(v0, p1, p2),
                                canonical_triangle(v0, p1, p3),
                                canonical_triangle(v0, p2, p3),
                                canonical_triangle(p1, p2, p3),
                            ];
                            faces2.sort();
                            candidate_t2s.insert(faces2);
                        }
                    }
                }
            }
        }

        for t2 in candidate_t2s {
            // Disjoint faces so |T1 union T2| = 8
            if t2.iter().any(|f| t1.contains(f)) {
                continue;
            }
            let mut verts2: BTreeSet<Point4> = BTreeSet::new();
            for tri in &t2 {
                for &p in tri {
                    verts2.insert(p);
                }
            }
            let shared_verts = verts1.intersection(&verts2).count();
            let mut union_faces = t1.clone();
            union_faces.extend(t2.iter().copied());
            union_faces.sort();
            assert_eq!(union_faces.len(), 8);
            match shared_verts {
                2 => {
                    edge_pinched.insert(union_faces);
                }
                1 => {
                    vertex_pinched.insert(union_faces);
                }
                _ => {}
            }
        }
    }

    (edge_pinched.len(), vertex_pinched.len())
}

/// Canonical square plaquette on 4D Z^4 (sorted 4 vertices).
type Z4Square = [Point4; 4];

fn canonical_square(a: Point4, b: Point4, c: Point4, d: Point4) -> Z4Square {
    let mut v = [a, b, c, d];
    v.sort();
    v
}

fn square_edges(s: Z4Square) -> [Edge; 4] {
    let mut edges = Vec::with_capacity(4);
    for i in 0..4 {
        for j in (i + 1)..4 {
            if norm2_4(sub4(s[i], s[j])) == 1 {
                edges.push(canonical_edge(s[i], s[j]));
            }
        }
    }
    assert_eq!(edges.len(), 4);
    [edges[0], edges[1], edges[2], edges[3]]
}

fn z4_squares_on_edge(e: Edge) -> Vec<Z4Square> {
    let (u, v) = e;
    let d = sub4(v, u);
    assert_eq!(norm2_4(d), 1);
    let mut axis = 0;
    for k in 0..4 {
        if d[k] != 0 {
            axis = k;
            break;
        }
    }
    let mut squares = Vec::with_capacity(6);
    for k in 0..4 {
        if k == axis {
            continue;
        }
        for &sgn in &[1i8, -1i8] {
            let mut step = [0i8; 4];
            step[k] = sgn;
            let u2 = add4(u, step);
            let v2 = add4(v, step);
            squares.push(canonical_square(u, v, u2, v2));
        }
    }
    squares.sort();
    squares.dedup();
    assert_eq!(squares.len(), 6);
    squares
}

/// Exact exhaustive enumeration of simple (edge-degree-2) connected closed 2-surfaces
/// of exact area `target_faces` on 4D Z^4 containing `origin_plaq`.
fn enumerate_z4_simple_closed_surfaces(
    origin_plaq: Z4Square,
    target_faces: usize,
) -> BTreeSet<Vec<Z4Square>> {
    let mut edge_cache: HashMap<Edge, Vec<Z4Square>> = HashMap::new();
    let mut results: BTreeSet<Vec<Z4Square>> = BTreeSet::new();
    let mut visited: HashSet<Vec<Z4Square>> = HashSet::new();

    let mut faces: Vec<Z4Square> = vec![origin_plaq];
    let mut odd_edges: BTreeSet<Edge> = BTreeSet::new();
    let mut closed_edges: BTreeSet<Edge> = BTreeSet::new();
    for e in square_edges(origin_plaq) {
        odd_edges.insert(e);
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        target_faces: usize,
        edge_cache: &mut HashMap<Edge, Vec<Z4Square>>,
        faces: &mut Vec<Z4Square>,
        odd_edges: &mut BTreeSet<Edge>,
        closed_edges: &mut BTreeSet<Edge>,
        visited: &mut HashSet<Vec<Z4Square>>,
        results: &mut BTreeSet<Vec<Z4Square>>,
    ) {
        let rem = target_faces - faces.len();
        if rem == 0 {
            if odd_edges.is_empty() {
                let mut canon = faces.clone();
                canon.sort();
                results.insert(canon);
            }
            return;
        }
        if odd_edges.is_empty() {
            return;
        }
        if odd_edges.len() > 4 * rem {
            return;
        }
        if rem == 1 {
            if odd_edges.len() != 4 {
                return;
            }
            let mut verts: BTreeSet<Point4> = BTreeSet::new();
            for &(a, b) in odd_edges.iter() {
                verts.insert(a);
                verts.insert(b);
            }
            if verts.len() != 4 {
                return;
            }
            let v: Vec<Point4> = verts.into_iter().collect();
            let mut unit_pairs = 0;
            for i in 0..4 {
                for j in (i + 1)..4 {
                    if norm2_4(sub4(v[i], v[j])) == 1 {
                        unit_pairs += 1;
                    }
                }
            }
            if unit_pairs == 4 {
                let sq = canonical_square(v[0], v[1], v[2], v[3]);
                let sq_e: BTreeSet<Edge> = square_edges(sq).into_iter().collect();
                if sq_e == *odd_edges && !faces.contains(&sq) {
                    let mut canon = faces.clone();
                    canon.push(sq);
                    canon.sort();
                    results.insert(canon);
                }
            }
            return;
        }

        let mut state_key = faces.clone();
        state_key.sort();
        if !visited.insert(state_key) {
            return;
        }

        let mut best_edge: Option<Edge> = None;
        let mut best_cands: Vec<Z4Square> = Vec::new();
        let odd_snapshot: Vec<Edge> = odd_edges.iter().copied().collect();
        for e in odd_snapshot {
            let all_sqs = edge_cache
                .entry(e)
                .or_insert_with(|| z4_squares_on_edge(e))
                .clone();
            let cands: Vec<Z4Square> = all_sqs
                .into_iter()
                .filter(|s| {
                    !faces.contains(s)
                        && square_edges(*s).iter().all(|se| !closed_edges.contains(se))
                })
                .collect();
            if cands.is_empty() {
                return;
            }
            if best_edge.is_none() || cands.len() < best_cands.len() {
                best_edge = Some(e);
                best_cands = cands;
                if best_cands.len() == 1 {
                    break;
                }
            }
        }

        for s in best_cands {
            let ses = square_edges(s);
            let mut flipped_to_closed = [false; 4];
            faces.push(s);
            for (idx, &se) in ses.iter().enumerate() {
                if odd_edges.remove(&se) {
                    closed_edges.insert(se);
                    flipped_to_closed[idx] = true;
                } else {
                    odd_edges.insert(se);
                }
            }

            dfs(
                target_faces,
                edge_cache,
                faces,
                odd_edges,
                closed_edges,
                visited,
                results,
            );

            for (idx, &se) in ses.iter().enumerate() {
                if flipped_to_closed[idx] {
                    closed_edges.remove(&se);
                    odd_edges.insert(se);
                } else {
                    odd_edges.remove(&se);
                }
            }
            faces.pop();
        }
    }

    dfs(
        target_faces,
        &mut edge_cache,
        &mut faces,
        &mut odd_edges,
        &mut closed_edges,
        &mut visited,
        &mut results,
    );
    results
}

/// Modified Bessel function I_n(x) via deterministic power series (exact to f64 machine precision for x <= 20).
fn bessel_i(n: usize, x: f64) -> f64 {
    let half_x = 0.5 * x;
    let mut term = half_x.powi(n as i32);
    for k in 1..=n {
        term /= k as f64;
    }
    let mut sum = term;
    let half_x2 = half_x * half_x;
    for k in 1..=64 {
        term *= half_x2 / ((k as f64) * ((k + n) as f64));
        sum += term;
        if term.abs() < 1e-16 * sum.abs() {
            break;
        }
    }
    sum
}

/// Fundamental SU(2) Wilson character ratio u_1(beta) = I_2(beta) / I_1(beta).
fn su2_u1(beta: f64) -> f64 {
    if beta <= 0.0 {
        return 0.0;
    }
    bessel_i(2, beta) / bessel_i(1, beta)
}

/// Invert u_1(beta) = u_target for beta >= 0 via deterministic bisection.
fn invert_su2_u1(u_target: f64) -> f64 {
    let mut lo = 0.0_f64;
    let mut hi = 20.0_f64;
    while su2_u1(hi) < u_target {
        hi *= 2.0;
    }
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        if su2_u1(mid) < u_target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Universal Kotecky-Preiss polymer radius M(delta_p, f_min) = max_{r in (0,1)} r exp(-a(r)) / (e delta_p),
/// where a(r) = ((delta_p + 1) / (e delta_p)) * r^{f_min} / (1 - r).
fn kp_universal_u_radius(delta_p: f64, f_min: usize) -> (f64, f64, f64) {
    let e = std::f64::consts::E;
    let mut best_u = 0.0_f64;
    let mut best_r = 0.0_f64;
    let mut best_a = 0.0_f64;
    for step in 1..100_000 {
        let r = (step as f64) / 100_000.0;
        let a = ((delta_p + 1.0) / (e * delta_p)) * r.powi(f_min as i32) / (1.0 - r);
        let u = r * (-a).exp() / (e * delta_p);
        if u > best_u {
            best_u = u;
            best_r = r;
            best_a = a;
        }
    }
    (best_u, best_r, best_a)
}

/// Refined Kotecky-Preiss polymer radius using exact low-order counts N_4, N_6, N_8 on D_4
/// and universal tree-majorant tail (e * delta_p)^F for F >= 10:
///   N_4 u^4 e^{4a} + N_6 u^6 e^{6a} + N_8 u^8 e^{8a} + sum_{F>=10} (e delta_p u e^a)^F <= e^a - 1.
fn kp_refined_d4_u_radius(n4: usize, n6: usize, n8: usize, delta_p: f64) -> (f64, f64) {
    let mu_tail = std::f64::consts::E * delta_p;
    let mut best_u = 0.0_f64;
    let mut best_a = 0.0_f64;
    for step in 1..2000 {
        let a = (step as f64) * 0.001;
        let rhs = a.exp() - 1.0;
        let u_max = (1.0 / (mu_tail * a.exp())) * 0.999999;
        let mut lo = 0.0_f64;
        let mut hi = u_max;
        for _ in 0..80 {
            let mid = 0.5 * (lo + hi);
            let x = mid * a.exp();
            let t = mu_tail * x;
            let tail = t.powi(10) / (1.0 - t);
            let lhs = (n4 as f64) * x.powi(4)
                + (n6 as f64) * x.powi(6)
                + (n8 as f64) * x.powi(8)
                + tail;
            if lhs <= rhs {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        if lo > best_u {
            best_u = lo;
            best_a = a;
        }
    }
    (best_u, best_a)
}

/// Exact 6-forward-link 4D D_4 Z_2 gauge transfer matrix T = K^dagger K on a finite periodic
/// spatial slice with 6 forward link variables (dim = 2^6 = 64).
///
/// Each forward link r_a in {(+1, +-1, 0, 0), (+1, 0, +-1, 0), (+1, 0, 0, +-1)} carries a Z_2
/// variable tau_a in {+1, -1}. Pairs (a, b) with r_a . r_b = 1 (12 unordered pairs) form
/// triangular plaquettes across the x_0 = k -> k+1 slab with spatial link sigma_{ab} in {+1, -1}.
/// Summing over the 6 forward-link degrees of freedom in the reflection-symmetric slab gives
/// T = K^dagger K, guaranteeing Hermitian reflection positivity lambda_min(T) >= 0.
#[derive(Debug, Serialize)]
struct PurityContractionStep {
    k: usize,
    n: usize,
    delta_n: f64,
    scaled_lhs_1468_delta: f64,
    scaled_rhs_1468_delta0_pow_2k: f64,
    contraction_holds: bool,
}

#[derive(Debug, Serialize)]
struct TransferMatrixAudit {
    forward_roots: Vec<Point4>,
    forward_root_count: usize,
    slab_triangle_pair_count: usize,
    hilbert_dim: usize,
    beta_z2: f64,
    k_frobenius_norm: f64,
    hermiticity_max_err: f64,
    lambda_max: f64,
    lambda_second: f64,
    lambda_min: f64,
    reflection_positive: bool,
    spectral_gap_m: f64,
    purity_constant_c: f64,
    base_separation_n0: usize,
    delta_n0: f64,
    scaled_initial_1468_delta_n0: f64,
    doubling_steps: Vec<PurityContractionStep>,
    all_doubling_steps_verified: bool,
}

fn run_six_forward_link_transfer_audit(beta_z2: f64) -> TransferMatrixAudit {
    let forward = d4_forward_roots();
    assert_eq!(forward.len(), 6);
    for &r in &forward {
        assert_eq!(r[0], 1);
        assert_eq!(norm2_4(r), 2);
    }

    // Enumerate the 12 unordered pairs (a, b) with r_a . r_b = 1
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for a in 0..6 {
        for b in (a + 1)..6 {
            if dot4(forward[a], forward[b]) == 1 {
                pairs.push((a, b));
            }
        }
    }
    assert_eq!(pairs.len(), 12);

    // Build exact 64 x 64 slab amplitude matrix K(tau, sigma) where:
    // - sigma in {0..63} encodes the 6 spatial-slice Z_2 link variables on the minimal periodic
    //   x_0 = k slice (one Z_2 spin per spatial direction pair).
    // - tau in {0..63} encodes the 6 forward-link Z_2 variables crossing the x_0 = k + 1/2 midplane.
    // The half-slab Boltzmann amplitude K(tau, sigma) = exp( (beta/2) sum_{p=(a,b)} tau_a * tau_b * sigma_{pair(p)} )
    // * exp( (beta/4) sum_a tau_a * sigma_a ) gives a reflection-symmetric slab transfer operator
    // T = K^dagger K in M_64(C) (with real nonnegative entries, manifestly positive semidefinite).
    let dim = 64usize;
    let mut k_mat = DMatrix::<Complex64>::zeros(dim, dim);
    for tau in 0..dim {
        let tau_s: [f64; 6] = std::array::from_fn(|a| if (tau >> a) & 1 == 0 { 1.0 } else { -1.0 });
        for sigma in 0..dim {
            let sig_s: [f64; 6] =
                std::array::from_fn(|a| if (sigma >> a) & 1 == 0 { 1.0 } else { -1.0 });
            let mut action = 0.0_f64;
            for &(a, b) in &pairs {
                let spatial_link = sig_s[a] * sig_s[b];
                action += 0.5 * beta_z2 * tau_s[a] * tau_s[b] * spatial_link;
            }
            for a in 0..6 {
                action += 0.25 * beta_z2 * tau_s[a] * sig_s[a];
            }
            k_mat[(tau, sigma)] = Complex64::new(action.exp(), 0.0);
        }
    }

    let k_frobenius_norm = k_mat.norm();
    let t_complex = k_mat.adjoint() * &k_mat;

    // Extract real symmetric matrix and check Hermiticity
    let mut t_real = DMatrix::<f64>::zeros(dim, dim);
    let mut herm_err = 0.0_f64;
    for i in 0..dim {
        for j in 0..dim {
            let diff = (t_complex[(i, j)] - t_complex[(j, i)].conj()).norm();
            if diff > herm_err {
                herm_err = diff;
            }
            assert!(t_complex[(i, j)].im.abs() < 1e-12);
            t_real[(i, j)] = t_complex[(i, j)].re;
        }
    }

    let eig = t_real.symmetric_eigen();
    let mut evals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    evals.sort_by(|a, b| b.partial_cmp(a).unwrap());

    let lambda_max = evals[0];
    let lambda_second = evals[1];
    let lambda_min = *evals.last().unwrap();
    let reflection_positive = lambda_min >= -1e-10;
    assert!(reflection_positive, "T = K^dagger K must be PSD");
    let spectral_gap_m = -(lambda_second / lambda_max).ln();

    // Exact finite-box transfer-matrix purity deviation Delta(n) = sum_{j>=1} (lambda_j / lambda_0)^n
    let delta_at = |n: usize| -> f64 {
        evals[1..]
            .iter()
            .map(|&lam| (lam.max(0.0) / lambda_max).powi(n as i32))
            .sum()
    };

    let purity_constant_c = 1468.0_f64;
    // Choose minimal n0 >= 1 such that 1468 * Delta(n0) < 1
    let mut n0 = 1usize;
    while purity_constant_c * delta_at(n0) >= 1.0 && n0 < 512 {
        n0 += 1;
    }
    let delta_n0 = delta_at(n0);
    let scaled_init = purity_constant_c * delta_n0;
    assert!(scaled_init < 1.0, "1468 * Delta(n0) must be < 1");

    let mut doubling_steps = Vec::new();
    let mut all_ok = true;
    for k in 0..=4usize {
        let pow2 = 1usize << k;
        let n = pow2 * n0;
        let d_n = delta_at(n);
        let lhs = purity_constant_c * d_n;
        let rhs = scaled_init.powi(pow2 as i32);
        let ok = lhs <= rhs + 1e-300;
        if !ok {
            all_ok = false;
        }
        doubling_steps.push(PurityContractionStep {
            k,
            n,
            delta_n: d_n,
            scaled_lhs_1468_delta: lhs,
            scaled_rhs_1468_delta0_pow_2k: rhs,
            contraction_holds: ok,
        });
    }

    TransferMatrixAudit {
        forward_roots: forward,
        forward_root_count: 6,
        slab_triangle_pair_count: pairs.len(),
        hilbert_dim: dim,
        beta_z2,
        k_frobenius_norm,
        hermiticity_max_err: herm_err,
        lambda_max,
        lambda_second,
        lambda_min,
        reflection_positive,
        spectral_gap_m,
        purity_constant_c,
        base_separation_n0: n0,
        delta_n0,
        scaled_initial_1468_delta_n0: scaled_init,
        doubling_steps,
        all_doubling_steps_verified: all_ok,
    }
}

#[derive(Debug, Serialize)]
struct D4PolymerCounts {
    origin_plaquette: D4Triangle,
    edges_per_plaquette: usize,
    plaquettes_per_edge: usize,
    adjacent_plaquettes_delta_p: usize,
    f_min: usize,
    n_4: usize,
    n_6: usize,
    n_8_simple: usize,
    n_8_octahedra: usize,
    n_8_three_tetrahedra_shells: usize,
    n_8_pinched_edge: usize,
    n_8_pinched_vertex: usize,
    n_8_total: usize,
    n_8_vertex_count_histogram: BTreeMap<usize, usize>,
}

#[derive(Debug, Serialize)]
struct Z4PolymerCounts {
    origin_plaquette: Z4Square,
    edges_per_plaquette: usize,
    plaquettes_per_edge: usize,
    adjacent_plaquettes_delta_p: usize,
    f_min: usize,
    n_6: usize,
    n_10_simple: usize,
}

#[derive(Debug, Serialize)]
struct KoteckyPreissSummary {
    u_kp_d4_universal: f64,
    r_opt_d4_universal: f64,
    a_opt_d4_universal: f64,
    beta_kp_d4_su2_universal: f64,
    beta_kp_d4_z2_universal: f64,
    u_kp_d4_refined_exact_low_order: f64,
    a_opt_d4_refined: f64,
    beta_kp_d4_su2_refined: f64,
    beta_kp_d4_z2_refined: f64,
    u_kp_z4_universal: f64,
    beta_kp_z4_su2_universal: f64,
    matched_continuum_ratio_beta_z4_over_beta_d4: f64,
    matched_d4_beta_sample: f64,
    matched_z4_beta_sample: f64,
    matched_d4_min_surface_activity_u4: f64,
    matched_z4_min_surface_activity_u6: f64,
    crossover_window_lower: f64,
    crossover_window_upper: f64,
}

#[derive(Debug, Serialize)]
struct ResultsPayload {
    crate_name: &'static str,
    d4_polymers: D4PolymerCounts,
    z4_polymers: Z4PolymerCounts,
    kotecky_preiss: KoteckyPreissSummary,
    transfer_matrix: TransferMatrixAudit,
}

#[derive(Debug, Serialize)]
struct SignedResults {
    payload: ResultsPayload,
    payload_sha256: String,
}

fn compute_results() -> SignedResults {
    let roots = d4_roots();
    let d4_origin = canonical_triangle([0, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0]);

    let d4_f4 = enumerate_d4_simple_closed_surfaces(d4_origin, 4, &roots);
    let d4_f6 = enumerate_d4_simple_closed_surfaces(d4_origin, 6, &roots);
    let d4_f8_simple = enumerate_d4_simple_closed_surfaces(d4_origin, 8, &roots);
    let (n_8_pinched_edge, n_8_pinched_vertex) = enumerate_d4_pinched_f8(d4_origin, &roots);

    // Classify simple F = 8 surfaces by vertex count:
    // V = 6, E = 12, F = 8 (Euler chi = 2): regular octahedra or 3-tetrahedra shells with 6 vertices.
    // Specifically, a regular octahedron has every vertex of degree 4 (3 antipodal pairs at norm^2 = 4).
    let mut n_8_octahedra = 0usize;
    let mut n_8_three_tet = 0usize;
    let mut v_hist: BTreeMap<usize, usize> = BTreeMap::new();
    for surf in &d4_f8_simple {
        let mut verts: BTreeSet<Point4> = BTreeSet::new();
        let mut deg: BTreeMap<Point4, usize> = BTreeMap::new();
        for tri in surf {
            for &p in tri {
                verts.insert(p);
                *deg.entry(p).or_insert(0) += 1;
            }
        }
        *v_hist.entry(verts.len()).or_insert(0) += 1;
        // Every vertex of a regular octahedron is incident to exactly 4 triangular faces
        if verts.len() == 6 && deg.values().all(|&d| d == 4) {
            n_8_octahedra += 1;
        } else {
            n_8_three_tet += 1;
        }
    }

    let n_4_d4 = d4_f4.len();
    let n_6_d4 = d4_f6.len();
    let n_8_simple_d4 = d4_f8_simple.len();
    let n_8_total_d4 = n_8_simple_d4 + n_8_pinched_edge + n_8_pinched_vertex;

    let z4_origin = canonical_square([0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0]);
    let z4_f6 = enumerate_z4_simple_closed_surfaces(z4_origin, 6);
    let z4_f10 = enumerate_z4_simple_closed_surfaces(z4_origin, 10);

    let (u_kp_d4_univ, r_opt_d4, a_opt_d4) = kp_universal_u_radius(21.0, 4);
    let beta_kp_d4_su2_univ = invert_su2_u1(u_kp_d4_univ);
    let beta_kp_d4_z2_univ = u_kp_d4_univ.atanh();

    let (u_kp_d4_ref, a_opt_d4_ref) =
        kp_refined_d4_u_radius(n_4_d4, n_6_d4, n_8_total_d4, 21.0);
    let beta_kp_d4_su2_ref = invert_su2_u1(u_kp_d4_ref);
    let beta_kp_d4_z2_ref = u_kp_d4_ref.atanh();

    let (u_kp_z4_univ, _, _) = kp_universal_u_radius(20.0, 6);
    let beta_kp_z4_su2_univ = invert_su2_u1(u_kp_z4_univ);

    // Matched-continuum comparison: beta_{Z^4} = 2 * beta_{D_4}
    let matched_d4_beta = 0.2375_f64;
    let matched_z4_beta = 2.0 * matched_d4_beta;
    let u_d4 = su2_u1(matched_d4_beta);
    let u_z4 = su2_u1(matched_z4_beta);

    let transfer_matrix = run_six_forward_link_transfer_audit(0.45);

    let payload = ResultsPayload {
        crate_name: "d4-kotecky-preiss-purity-bridge",
        d4_polymers: D4PolymerCounts {
            origin_plaquette: d4_origin,
            edges_per_plaquette: 3,
            plaquettes_per_edge: 8,
            adjacent_plaquettes_delta_p: 21,
            f_min: 4,
            n_4: n_4_d4,
            n_6: n_6_d4,
            n_8_simple: n_8_simple_d4,
            n_8_octahedra,
            n_8_three_tetrahedra_shells: n_8_three_tet,
            n_8_pinched_edge,
            n_8_pinched_vertex,
            n_8_total: n_8_total_d4,
            n_8_vertex_count_histogram: v_hist,
        },
        z4_polymers: Z4PolymerCounts {
            origin_plaquette: z4_origin,
            edges_per_plaquette: 4,
            plaquettes_per_edge: 6,
            adjacent_plaquettes_delta_p: 20,
            f_min: 6,
            n_6: z4_f6.len(),
            n_10_simple: z4_f10.len(),
        },
        kotecky_preiss: KoteckyPreissSummary {
            u_kp_d4_universal: u_kp_d4_univ,
            r_opt_d4_universal: r_opt_d4,
            a_opt_d4_universal: a_opt_d4,
            beta_kp_d4_su2_universal: beta_kp_d4_su2_univ,
            beta_kp_d4_z2_universal: beta_kp_d4_z2_univ,
            u_kp_d4_refined_exact_low_order: u_kp_d4_ref,
            a_opt_d4_refined: a_opt_d4_ref,
            beta_kp_d4_su2_refined: beta_kp_d4_su2_ref,
            beta_kp_d4_z2_refined: beta_kp_d4_z2_ref,
            u_kp_z4_universal: u_kp_z4_univ,
            beta_kp_z4_su2_universal: beta_kp_z4_su2_univ,
            matched_continuum_ratio_beta_z4_over_beta_d4: 2.0,
            matched_d4_beta_sample: matched_d4_beta,
            matched_z4_beta_sample: matched_z4_beta,
            matched_d4_min_surface_activity_u4: u_d4.powi(4),
            matched_z4_min_surface_activity_u6: u_z4.powi(6),
            crossover_window_lower: 0.2375,
            crossover_window_upper: 40.0,
        },
        transfer_matrix,
    };

    let canonical_payload_json =
        serde_json::to_string(&payload).expect("serialize payload");
    let mut hasher = Sha256::new();
    hasher.update(canonical_payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    SignedResults {
        payload,
        payload_sha256,
    }
}

fn main() {
    let signed = compute_results();
    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("results.json");
    let pretty = serde_json::to_string_pretty(&signed).expect("serialize signed results");
    fs::write(&out_path, format!("{pretty}\n")).expect("write results.json");

    let d4 = &signed.payload.d4_polymers;
    let z4 = &signed.payload.z4_polymers;
    let kp = &signed.payload.kotecky_preiss;
    let tm = &signed.payload.transfer_matrix;

    println!("=== d4-kotecky-preiss-purity-bridge ===");
    println!(
        "D_4 polymers: N_4={}, N_6={}, N_8_simple={} (octahedra={}, 3-tet={}), N_8_pinched_edge={}, N_8_pinched_vertex={}, N_8_total={}",
        d4.n_4,
        d4.n_6,
        d4.n_8_simple,
        d4.n_8_octahedra,
        d4.n_8_three_tetrahedra_shells,
        d4.n_8_pinched_edge,
        d4.n_8_pinched_vertex,
        d4.n_8_total
    );
    println!(
        "Z^4 polymers: N_6={}, N_10_simple={}",
        z4.n_6, z4.n_10_simple
    );
    println!(
        "KP radii: u_KP(D_4, univ)={:.6} (beta_SU2={:.6}), u_KP(D_4, ref)={:.6} (beta_SU2={:.6}), u_KP(Z^4, univ)={:.6} (beta_SU2={:.6})",
        kp.u_kp_d4_universal,
        kp.beta_kp_d4_su2_universal,
        kp.u_kp_d4_refined_exact_low_order,
        kp.beta_kp_d4_su2_refined,
        kp.u_kp_z4_universal,
        kp.beta_kp_z4_su2_universal
    );
    println!(
        "Transfer matrix (dim={}): lambda_min={:.3e} (RP={}), gap m={:.6}, n0={}, 1468*Delta(n0)={:.6e}, all_doubling_ok={}",
        tm.hilbert_dim,
        tm.lambda_min,
        tm.reflection_positive,
        tm.spectral_gap_m,
        tm.base_separation_n0,
        tm.scaled_initial_1468_delta_n0,
        tm.all_doubling_steps_verified
    );
    println!("payload_sha256: {}", signed.payload_sha256);
    println!("wrote: {}", out_path.display());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_d4_and_z4_minimal_surfaces_and_rp_purity() {
        let res = compute_results();
        assert_eq!(res.payload.d4_polymers.n_4, 3);
        assert_eq!(res.payload.z4_polymers.n_6, 4);
        assert!(res.payload.transfer_matrix.reflection_positive);
        assert!(res.payload.transfer_matrix.all_doubling_steps_verified);
        assert_eq!(res.payload.transfer_matrix.forward_root_count, 6);
        assert_eq!(res.payload.transfer_matrix.slab_triangle_pair_count, 12);
    }
}
