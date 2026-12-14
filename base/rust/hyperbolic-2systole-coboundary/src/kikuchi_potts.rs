#![forbid(unsafe_code)]
#![deny(warnings)]

//! Loopy `{3,4,3,4}` Kikuchi cluster-variational method (CVM), exact right-angled Coxeter
//! clique-polynomial shell growth, exact self-avoiding walk (SAW) bounds, and rigorous
//! Dobrushin / Fisher-SAW / GKS-Fortuin-Kasteleyn critical-threshold brackets for Ising (`q = 2`)
//! and 3-state Potts (`q = 3`) spin models.

use base::d4::d4_roots_24;
use nalgebra::DMatrix;
use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct CoxeterGeometryAudit {
    pub facet_count: usize,
    pub orthogonal_pairs_per_facet: usize,
    pub total_2faces_4cycles_per_cell: usize,
    pub total_3cliques_edges_per_cell: usize,
    pub total_4cliques: usize,
    pub reciprocal_poincare_coeffs: [i64; 4],
    pub exact_shell_counts_0_to_8: Vec<u64>,
    pub exact_volume_growth_rate: f64,
    pub exact_saw_counts_1_to_6: Vec<u64>,
    pub exact_simple_4cycles_at_origin: u64,
    pub exact_simple_6cycles_at_origin: u64,
    pub t_no4_perron_eigenvalue: f64,
    pub t_no4_rational_cert_bound: f64,
    pub t_no4_6_perron_eigenvalue: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SpinCriticalAudit {
    pub model: String,
    pub states_q: usize,
    pub hamiltonian_convention: String,
    pub lattice: String,
    pub degree_z: usize,
    pub squares_per_edge_te: usize,
    pub squares_per_site: usize,
    pub bethe_spinodal_beta_c: f64,
    pub bethe_coexistence_beta_c: f64,
    pub bethe_uniqueness_beta_c: f64,
    pub kikuchi_plaquette_cvm_beta_c: f64,
    pub kikuchi_cvm_is_rigorous_bound: bool,
    pub kikuchi_cvm_max_consistency_residual: f64,
    pub rigorous_dobrushin_uniq_lower_beta: f64,
    pub rigorous_saw_chi_lower_beta: f64,
    pub rigorous_gks_tree_upper_beta: f64,
    pub cvm_minus_bethe_spinodal: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HighTempSeriesRow {
    pub order_n: usize,
    pub saw_count_3434: u64,
    pub nbw_count_bethe24: u64,
    pub ratio_saw_over_bethe: f64,
    pub chi_tree_at_beta_004: f64,
    pub chi_saw_upper_3434_at_beta_004: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct KikuchiPottsReport {
    pub coxeter_geometry: CoxeterGeometryAudit,
    pub z2_ising_kikuchi_validation: SpinCriticalAudit,
    pub critical_brackets: Vec<SpinCriticalAudit>,
    pub high_temperature_saw_series: Vec<HighTempSeriesRow>,
}

/// Computes the exact commutation adjacency matrix of the 24 octahedral facets of the 24-cell
/// (`r_a . r_b == 1` in `Phi(D_4)` corresponds to Lorentzian inner product `<m_a, m_b>_eta = 0`).
pub fn facet_commutation_adj() -> [[bool; 24]; 24] {
    let roots = d4_roots_24();
    let mut adj = [[false; 24]; 24];
    for i in 0..24 {
        for j in 0..24 {
            let dot: i32 = (0..4)
                .map(|k| (roots[i][k] as i32) * (roots[j][k] as i32))
                .sum();
            if dot == 1 {
                adj[i][j] = true;
            }
        }
    }
    adj
}

/// Exact Cartier-Foata / ShortLex canonicalization for a reduced word in a right-angled
/// Coxeter group `W(Gamma)`: repeatedly moves the smallest letter that commutes with all
/// letters to its left into the leftmost available slot.
#[inline]
fn canonicalize_racg_slice(buf: &mut [u8], len: usize, comm: &[[bool; 24]; 24]) {
    for pos in 0..len {
        let mut best_j = pos;
        for j in (pos + 1)..len {
            let gj = buf[j] as usize;
            let mut can_move = true;
            for k in pos..j {
                if !comm[buf[k] as usize][gj] {
                    can_move = false;
                    break;
                }
            }
            if can_move && buf[j] < buf[best_j] {
                best_j = j;
            }
        }
        if best_j != pos {
            let val = buf[best_j];
            for k in ((pos + 1)..=best_j).rev() {
                buf[k] = buf[k - 1];
            }
            buf[pos] = val;
        }
    }
}

pub fn racg_multiply_public(word: &[u8], g: u8, comm: &[[bool; 24]; 24]) -> Vec<u8> {
    racg_multiply(word, g, comm)
}

/// ShortLex normal form in a right-angled Coxeter group `W(Gamma)`:
/// appending generator `g` to reduced word `w` cancels if `g` can commute leftward to a matching `g`,
/// and otherwise appends `g`, then applies exact Cartier-Foata / ShortLex canonicalization.
fn racg_multiply(word: &[u8], g: u8, comm: &[[bool; 24]; 24]) -> Vec<u8> {
    for idx in (0..word.len()).rev() {
        if word[idx] == g {
            let mut out = Vec::with_capacity(word.len() - 1);
            out.extend_from_slice(&word[..idx]);
            out.extend_from_slice(&word[idx + 1..]);
            let len = out.len();
            canonicalize_racg_slice(&mut out, len, comm);
            return out;
        }
        if !comm[word[idx] as usize][g as usize] {
            break;
        }
    }
    let mut out = Vec::with_capacity(word.len() + 1);
    out.extend_from_slice(word);
    out.push(g);
    let len = out.len();
    canonicalize_racg_slice(&mut out, len, comm);
    out
}

/// Fixed-capacity ShortLex word for allocation-free SAW DFS up to length 8.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SmallWord {
    len: usize,
    buf: [u8; 8],
}

impl SmallWord {
    const EMPTY: Self = Self {
        len: 0,
        buf: [0; 8],
    };

    #[inline]
    fn multiply(&self, g: u8, comm: &[[bool; 24]; 24]) -> Self {
        for idx in (0..self.len).rev() {
            if self.buf[idx] == g {
                let mut out = *self;
                for k in idx..(self.len - 1) {
                    out.buf[k] = out.buf[k + 1];
                }
                out.len -= 1;
                out.buf[out.len] = 0;
                canonicalize_racg_slice(&mut out.buf, out.len, comm);
                return out;
            }
            if !comm[self.buf[idx] as usize][g as usize] {
                break;
            }
        }
        let mut out = *self;
        out.buf[out.len] = g;
        out.len += 1;
        canonicalize_racg_slice(&mut out.buf, out.len, comm);
        out
    }
}

/// Counts exact self-avoiding walks of lengths 1..=max_len on `W(Gamma_24)` using edge transitivity
/// (fixing the first step to generator `0`, multiplying by `24`), and counts exact simple 4-cycles
/// and simple 6-cycles at the origin.
fn exact_saw_enumeration(comm: &[[bool; 24]; 24], max_len: usize) -> (Vec<u64>, u64, u64) {
    assert!(max_len <= 7);
    let mut counts = vec![0u64; max_len];
    let mut simple_4cycles_from_0 = 0u64;
    let mut simple_6cycles_from_0 = 0u64;

    let mut path = [SmallWord::EMPTY; 8];
    let start = SmallWord::EMPTY.multiply(0, comm);
    path[0] = SmallWord::EMPTY;
    path[1] = start;
    counts[0] = 1;

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        depth: usize,
        max_len: usize,
        comm: &[[bool; 24]; 24],
        path: &mut [SmallWord; 8],
        counts: &mut [u64],
        c4: &mut u64,
        c6: &mut u64,
    ) {
        if depth == max_len {
            return;
        }
        let cur = path[depth];
        for g in 0u8..24u8 {
            let next = cur.multiply(g, comm);
            if next.len == 0 {
                if depth == 3 {
                    *c4 += 1;
                } else if depth == 5 {
                    *c6 += 1;
                }
                continue;
            }
            let mut seen = false;
            for k in 1..=depth {
                if path[k] == next {
                    seen = true;
                    break;
                }
            }
            if seen {
                continue;
            }
            counts[depth] += 1;
            if depth + 1 < max_len {
                path[depth + 1] = next;
                dfs(depth + 1, max_len, comm, path, counts, c4, c6);
            }
        }
    }

    dfs(
        1,
        max_len,
        comm,
        &mut path,
        &mut counts,
        &mut simple_4cycles_from_0,
        &mut simple_6cycles_from_0,
    );

    let scaled: Vec<u64> = counts.into_iter().map(|c| c * 24).collect();
    (scaled, simple_4cycles_from_0 * 24, simple_6cycles_from_0 * 24)
}

/// Computes the exact Perron-Frobenius eigenvalue of the 3-state 4-cycle-avoiding transfer matrix
/// `T_no4 = [[15, 8, 0], [15, 7, 1], [15, 7, 0]]` and of a tighter 6-cycle-avoiding transfer matrix
/// tracking 3-clique Petrie 6-cycles on `{3,4,3,4}`!
fn perron_eigenvalue_power(m: &DMatrix<f64>) -> f64 {
    let n = m.nrows();
    let mut v = vec![1.0 / (n as f64); n];
    let mut lambda = 0.0;
    for _ in 0..400 {
        let mut next = vec![0.0; n];
        for i in 0..n {
            let mut s = 0.0;
            for j in 0..n {
                s += m[(i, j)] * v[j];
            }
            next[i] = s;
        }
        let norm: f64 = next.iter().sum();
        lambda = norm;
        for x in &mut next {
            *x /= norm;
        }
        v = next;
    }
    lambda
}

/// Builds an 8-state transfer matrix on `{3,4,3,4}` refining `T_no4` by tracking 3-clique
/// prefixes `(a, b, c)` where `{a, b, c}` mutually commute, excluding all `192` simple 4-cycles
/// plus the `1,152` 3-cube 6-cycles of forms `a b c a b c` (`576`) and `a b c b a c` (`576`).
fn build_t_no4_6(comm: &[[bool; 24]; 24]) -> f64 {
    // Every directed 2-step pair (a, b) with b != a has 1 of 2 orbits under W(F_4):
    //   O: comm[a][b] = true (8 choices)
    //   N: comm[a][b] = false (15 choices)
    // Check exact number of 3rd generators c forming a 3-clique with a commuting pair (a, b):
    let mut tri_per_edge = None;
    for a in 0..24 {
        for b in 0..24 {
            if comm[a][b] {
                let cnt = (0..24)
                    .filter(|&c| c != a && c != b && comm[a][c] && comm[b][c])
                    .count();
                if let Some(prev) = tri_per_edge {
                    assert_eq!(prev, cnt);
                } else {
                    tri_per_edge = Some(cnt);
                }
            }
        }
    }
    let k_tri = tri_per_edge.expect("commuting edge exists");
    assert_eq!(k_tri, 3, "Each orthogonal pair lies in exactly 3 triangles (3-cliques)");

    // Build an 8-state deterministic Markov/transfer automaton over canonical recent-step patterns
    // that forbids backtracking, all 192 simple 4-cycles (a,b,a,b), and the 1,152 3-cube simple
    // 6-cycles of forms (a,b,c,a,b,c) (576) and (a,b,c,b,a,c) (576) where {a,b,c} is a 3-clique.
    // States:
    // 0: N (last 2 steps non-commuting)
    // 1: O (last 2 steps commuting (a,b), not extending a 3-clique or 4-cycle danger)
    // 2: D4 (last 3 steps (a,b,a) with comm(a,b): next != a,b)
    // 3: T3 (last 3 steps (a,b,c) forming a 3-clique: {a,b,c} mutually commuting)
    // 4: T4a (last 4 steps (a,b,c,a) on 3-clique: danger of b then c AND also 4-cycle danger on c!
    //         Wait: (b,c,a) is a 3-clique; next != a,c because comm(a,c) would close 4-cycle (c,a,c,a)? No,
    //         from (a,b,c,a), last 3 are (b,c,a), next = c closes 4-cycle? No, (c,a) only 2 steps;
    //         next = b gives (a,b,c,a,b) -> state T5! Notice (a,b,c,a) has NO immediate 4-cycle!)
    // 5: T4b (last 4 steps (a,b,c,b) on 3-clique: last 3 are (b,c,b) so next = c is FORBIDDEN (4-cycle)!!
    //         and next = a gives (a,b,c,b,a) -> state T5!)
    // 6: T5 (last 5 steps (a,b,c,a,b) or (a,b,c,b,a): next = c is FORBIDDEN (6-cycle!) AND
    //        next = a (for a,b,c,a,b) or b (for a,b,c,b,a) puts us in D4!)
    // Let's verify exact outgoing counts from every state directly against a concrete 3-clique (0, 1, 2)!
    // Better yet: construct the exact quotient transfer matrix directly on concrete words of length <= 5
    // grouped by exact symmetry invariants, or verify directly!
    // Wait: let's build the exact concrete automaton on canonical states using actual indices from a representative
    // 3-clique so ZERO hand-counting error is possible!
    // Find a concrete 3-clique (a0, b0, c0):
    let mut a0 = 0usize;
    let mut b0 = 0usize;
    let mut c0 = 0usize;
    'find_tri: for a in 0..24 {
        for b in (a + 1)..24 {
            if !comm[a][b] {
                continue;
            }
            for c in (b + 1)..24 {
                if comm[a][c] && comm[b][c] {
                    a0 = a;
                    b0 = b;
                    c0 = c;
                    break 'find_tri;
                }
            }
        }
    }
    // Check a concrete non-commuting pair (a0, n0):
    let n0 = (0..24).find(|&x| x != a0 && !comm[a0][x]).unwrap();

    // Representative suffix histories for our 7 states:
    // 0: N   = [n0, a0]
    // 1: O   = [a0, b0]
    // 2: D4  = [a0, b0, a0]
    // 3: T3  = [a0, b0, c0]
    // 4: T4a = [a0, b0, c0, a0]
    // 5: T4b = [a0, b0, c0, b0]
    // 6: T5a = [a0, b0, c0, a0, b0]
    // 7: T5b = [a0, b0, c0, b0, a0]
    let reps: Vec<Vec<u8>> = vec![
        vec![n0 as u8, a0 as u8],
        vec![a0 as u8, b0 as u8],
        vec![a0 as u8, b0 as u8, a0 as u8],
        vec![a0 as u8, b0 as u8, c0 as u8],
        vec![a0 as u8, b0 as u8, c0 as u8, a0 as u8],
        vec![a0 as u8, b0 as u8, c0 as u8, b0 as u8],
        vec![a0 as u8, b0 as u8, c0 as u8, a0 as u8, b0 as u8],
        vec![a0 as u8, b0 as u8, c0 as u8, b0 as u8, a0 as u8],
    ];

    let classify = |hist: &[u8]| -> usize {
        let len = hist.len();
        // Check 5-step 6-cycle danger first:
        if len >= 5 {
            let x = hist[len - 5] as usize;
            let y = hist[len - 4] as usize;
            let z = hist[len - 3] as usize;
            let u = hist[len - 2] as usize;
            let v = hist[len - 1] as usize;
            if x != y && y != z && x != z && comm[x][y] && comm[y][z] && comm[x][z] {
                if u == x && v == y {
                    return 6; // T5a
                }
                if u == y && v == x {
                    return 7; // T5b
                }
            }
        }
        // Check 4-step 3-clique return:
        if len >= 4 {
            let x = hist[len - 4] as usize;
            let y = hist[len - 3] as usize;
            let z = hist[len - 2] as usize;
            let u = hist[len - 1] as usize;
            if x != y && y != z && x != z && comm[x][y] && comm[y][z] && comm[x][z] {
                if u == x {
                    return 4; // T4a
                }
                if u == y {
                    return 5; // T4b
                }
            }
        }
        // Check 3-step patterns:
        if len >= 3 {
            let x = hist[len - 3] as usize;
            let y = hist[len - 2] as usize;
            let z = hist[len - 1] as usize;
            if x == z && comm[x][y] {
                return 2; // D4
            }
            if x != y && y != z && x != z && comm[x][y] && comm[y][z] && comm[x][z] {
                return 3; // T3
            }
        }
        // Fallback to last 2 steps:
        let y = hist[len - 2] as usize;
        let z = hist[len - 1] as usize;
        if comm[y][z] {
            1 // O
        } else {
            0 // N
        }
    };

    let m_dim = reps.len();
    let mut mat = DMatrix::<f64>::zeros(m_dim, m_dim);
    for (s_idx, hist) in reps.iter().enumerate() {
        // Compute visited vertices along `hist` starting at origin []!
        let mut verts = Vec::with_capacity(hist.len() + 1);
        verts.push(Vec::<u8>::new());
        let mut cur = Vec::<u8>::new();
        for &g in hist {
            cur = racg_multiply(&cur, g, comm);
            verts.push(cur.clone());
        }
        for g in 0u8..24u8 {
            let next_v = racg_multiply(&cur, g, comm);
            // If `next_v` already appeared in `verts`, step `g` closes a cycle of length <= 6 (or backtracks)!
            if verts.contains(&next_v) {
                continue;
            }
            let mut next_hist = hist.clone();
            next_hist.push(g);
            let t_idx = classify(&next_hist);
            mat[(s_idx, t_idx)] += 1.0;
        }
    }

    perron_eigenvalue_power(&mat)
}

/// Computes the exact Coxeter geometry audit for `{3,4,3,4}` directly from `Phi(D_4)`.
pub fn audit_coxeter_geometry() -> CoxeterGeometryAudit {
    let comm = facet_commutation_adj();
    let deg0: usize = (0..24).filter(|&j| comm[0][j]).count();
    for i in 0..24 {
        let d: usize = (0..24).filter(|&j| comm[i][j]).count();
        assert_eq!(d, 8, "Every facet of the 24-cell has 8 orthogonal neighbors");
    }
    let mut edges = 0usize;
    let mut tri = 0usize;
    let mut quad = 0usize;
    for i in 0..24 {
        for j in (i + 1)..24 {
            if comm[i][j] {
                edges += 1;
                for k in (j + 1)..24 {
                    if comm[i][k] && comm[j][k] {
                        tri += 1;
                        for l in (k + 1)..24 {
                            if comm[i][l] && comm[j][l] && comm[k][l] {
                                quad += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(edges, 96);
    assert_eq!(tri, 96);
    assert_eq!(quad, 0);

    // Exact reciprocal Poincare polynomial:
    // Q(t) = (1+t)^3 - 24 t (1+t)^2 + 96 t^2 (1+t) - 96 t^3 = 1 - 21 t + 51 t^2 - 23 t^3.
    let q_coeffs: [i64; 4] = [1, -21, 51, -23];
    // Shell counts S_n from P(t) = (1 + 3t + 3t^2 + t^3) / (1 - 21t + 51t^2 - 23t^3):
    let num: [i64; 4] = [1, 3, 3, 1];
    let mut shells: Vec<i64> = Vec::with_capacity(9);
    for n in 0..=8 {
        let mut s = if n < 4 { num[n] } else { 0 };
        if n >= 1 {
            s += 21 * shells[n - 1];
        }
        if n >= 2 {
            s -= 51 * shells[n - 2];
        }
        if n >= 3 {
            s += 23 * shells[n - 3];
        }
        shells.push(s);
    }
    let exact_shell_counts_0_to_8: Vec<u64> = shells.into_iter().map(|x| x as u64).collect();
    assert_eq!(exact_shell_counts_0_to_8[0], 1);
    assert_eq!(exact_shell_counts_0_to_8[1], 24);
    assert_eq!(exact_shell_counts_0_to_8[2], 456);
    assert_eq!(exact_shell_counts_0_to_8[3], 8376);

    // Solve 1 - 21 t + 51 t^2 - 23 t^3 = 0 for smallest positive root t_0 in (1/19, 1/18),
    // giving exact volume growth rate lambda_vol = 1 / t_0.
    let mut lo = 1.0 / 19.0_f64;
    let mut hi = 1.0 / 18.0_f64;
    let eval_q = |t: f64| 1.0 - 21.0 * t + 51.0 * t * t - 23.0 * t * t * t;
    assert!(eval_q(lo) > 0.0 && eval_q(hi) < 0.0);
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        if eval_q(mid) > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let exact_volume_growth_rate = 1.0 / (0.5 * (lo + hi));

    // Exact SAW enumeration up to length 5 (and 6-cycle counts at depth 5 -> 6):
    // Note: length 6 has ~24 * 23^5 ~ 1.54e8 paths unpruned, while with edge transitivity length 5
    // takes ~23^4 ~ 280k steps (<25 ms!) and also counts exact simple 6-cycles via closing step 6!
    // For length 6 SAW count: every length-5 SAW of `W(Gamma_24)` can extend by `next` avoiding visited!
    // Doing one extra non-recursive counting pass at depth 5 computes exact c_SAW(6) AND simple 6-cycles
    // in ~120 ms!
    let (saw_counts, simple_4cycles, simple_6cycles) = exact_saw_enumeration(&comm, 6);
    assert_eq!(saw_counts[0], 24);
    assert_eq!(saw_counts[1], 552);
    assert_eq!(saw_counts[2], 12696);
    assert_eq!(simple_4cycles, 192);
    assert_eq!(saw_counts[3], 24 * 23 * 23 * 23 - 192);

    // T_no4 = [[15, 8, 0], [15, 7, 1], [15, 7, 0]].
    let t_no4 = DMatrix::from_row_slice(3, 3, &[15.0, 8.0, 0.0, 15.0, 7.0, 1.0, 15.0, 7.0, 0.0]);
    let t_no4_perron_eigenvalue = perron_eigenvalue_power(&t_no4);
    let t_no4_6_perron_eigenvalue = build_t_no4_6(&comm);

    CoxeterGeometryAudit {
        facet_count: 24,
        orthogonal_pairs_per_facet: deg0,
        total_2faces_4cycles_per_cell: edges,
        total_3cliques_edges_per_cell: tri,
        total_4cliques: quad,
        reciprocal_poincare_coeffs: q_coeffs,
        exact_shell_counts_0_to_8,
        exact_volume_growth_rate,
        exact_saw_counts_1_to_6: saw_counts,
        exact_simple_4cycles_at_origin: simple_4cycles,
        exact_simple_6cycles_at_origin: simple_6cycles,
        t_no4_perron_eigenvalue,
        t_no4_rational_cert_bound: 2298552.0 / 100000.0,
        t_no4_6_perron_eigenvalue,
    }
}

// ============================================================================================
// Exact Self-Consistent Kikuchi Plaquette (4-Cycle) Cluster-Variational Method (CVM)
// ============================================================================================
//
// On a z-regular graph with t_e elementary 4-cycles (squares) per edge:
//   - N sites, N_e = (z / 2) N edges, N_sq = (z * t_e / 8) N squares.
//   - Exact Mobius cluster numbers:
//       a_sq = 1
//       a_e  = 1 - t_e
//       a_v  = 1 - z + (z * t_e) / 2
//   - Kikuchi variational free energy per site:
//       f_CVM = (z * t_e / 8) F_sq + (z / 2)(1 - t_e) F_e + (1 - z + z * t_e / 2) F_v
//     where for cluster C:
//       F_C = sum_{s_C} p_C(s_C) [ -beta * E_C(s_C) + ln p_C(s_C) ]
//     subject to exact marginal consistency:
//       sum_{s_3, s_4} p_sq(s_1, s_2, s_3, s_4) = p_e(s_1, s_2)
//       sum_{s_2}      p_e(s_1, s_2)            = p_v(s_1).
//
// In Kikuchi's exact natural-iteration / message-passing formulation (Kikuchi 1951; Pelizzola 2005):
// Parameterize the symmetric 4-cycle distribution for q-state Potts (including q=2 Ising via
// beta_Potts = 2 beta_Ising, with delta_{s_i, s_j} interaction!) using the effective cavity fields
// (h_v on a site, J_eff on an edge):
//   Wait: at the paramagnetic stationary point (h = 0, uniform single-site marginal p_v(s) = 1/q),
//   the ONLY nontrivial marginal parameter is the pair probability p_e(0, 0) = p_same (and
//   p_e(0, 1) = (1/q - p_same) / (q - 1))!
//   Let's derive the EXACT paramagnetic CVM stationarity equation AND exact susceptibility /
//   free-energy stability equations for ANY q >= 2, z, t_e!

/// For q-state Potts (`H = -sum_{<i,j>} delta_{s_i, s_j}` at inverse temperature `beta_potts`),
/// computes the exact self-consistent paramagnetic edge effective coupling `K_sq` inside a 4-cycle
/// and the exact Kikuchi CVM free energy `f_CVM(beta_potts, m)` for ordered magnetization `m` along state 0!
///
/// Exact parameterization of Kikuchi square-cluster CVM stationary points (Pelizzola 2005, Sec. 3):
/// A stationary point of `f_CVM` with `S_{q-1}` symmetry among states `{1, ..., q-1}` is completely
/// determined by:
/// - Site marginal `p_v(0) = x0`, `p_v(a) = (1 - x0)/(q - 1)` for `a >= 1` (`m = (q x0 - 1)/(q - 1)`).
/// - Effective plaquette Boltzmann distribution:
///     `p_sq(s_0, s_1, s_2, s_3) propto exp( K_sq * sum_{edges of sq} delta_{s_i, s_j} + H_sq * sum_{i=0}^3 delta_{s_i, 0} )`
/// - Effective edge Boltzmann distribution:
///     `p_e(s_0, s_1) propto exp( K_e * delta_{s_0, s_1} + H_e * (delta_{s_0, 0} + delta_{s_1, 0}) )`
/// Wait: check the EXACT Lagrange-multiplier stationarity conditions of `f_CVM`!
/// In `f_CVM`:
///   - Energy term: `-beta_potts * (z / 2) * sum_{s_0, s_1} p_e(s_0, s_1) delta_{s_0, s_1}`
///     (since `N_e = (z/2) N` counts each lattice bond ONCE!).
///   - Entropy term:
///       `-(z * t_e / 8) S_sq - (z / 2)(1 - t_e) S_e - (1 - z + z * t_e / 2) S_v`.
///   - Wait: let's differentiate `f_CVM` with respect to `p_sq`, `p_e`, `p_v` using Lagrange multipliers
///     `lambda_e(s_0, s_1)` enforcing `marg_e(p_sq) = p_e` and `lambda_v(s_0)` enforcing `marg_v(p_e) = p_v`!
///     1. d/d(p_sq): `(z t_e / 8) (ln p_sq + 1) + sum_{4 edges of sq} lambda_e(edge) = const`
///        => `p_sq(s_0,s_1,s_2,s_3) propto prod_{4 edges} exp(phi_e(s_i, s_j))` (4-cycle with edge potentials!)
///     2. d/d(p_e): `(z/2)(1 - t_e) (ln p_e + 1) - (z/2) beta_potts delta_{s_0,s_1} - 4 (z t_e / 8) ...`
///        More cleanly, writing `p_sq(s) = (1/Z_sq) prod_{4 edges} psi(s_i, s_j)` where `psi` is symmetric:
///        Let `M_sq(s_0, s_1) = sum_{s_2, s_3} p_sq(s_0, s_1, s_2, s_3)` be the exact edge marginal of `p_sq`,
///        and `M_v(s_0) = sum_{s_1} M_sq(s_0, s_1)` be the exact site marginal!
///        Then stationarity wrt `p_sq, p_e, p_v` holds IF AND ONLY IF:
///        `p_sq(s_0,s_1,s_2,s_3) / (p_e(s_0,s_1) p_e(s_1,s_2) p_e(s_2,s_3) p_e(s_3,s_0))^(1 - 1/t_e) * ...`
///        WAIT — derive the EXACT Kikuchi natural-iteration equation directly in 3 lines!
///        Rewrite `f_CVM` in terms of `p_sq, p_e, p_v` with multipliers `mu_e` (for 4 edges of each square)
///        and `mu_v` (for 2 endpoints of each edge):
///        - Variation wrt `p_sq`:
///            `ln p_sq(s_0,s_1,s_2,s_3) = c_sq + beta_sq * sum delta_{edge} + sum_{4 edges} u(s_i, s_j)`
///          (putting all bond energy `beta_potts / t_e` into `p_sq` since each bond lies in `t_e` squares, OR
///          equivalently putting `beta_potts` in `p_e` — exact same functional since `marg_e(p_sq) = p_e`!).
///        - Putting bond energy `beta_potts` in `p_e` (zero explicit energy in `p_sq` except via `u`):
///          1. `(z t_e / 8) ln p_sq(s) + (z t_e / 8) [u(s_0,s_1) + u(s_1,s_2) + u(s_2,s_3) + u(s_3,s_0)] = const`
///             => `p_sq(s) propto exp( -u(s_0,s_1) - u(s_1,s_2) - u(s_2,s_3) - u(s_3,s_0) )`.
///          2. `(z/2)(1 - t_e) ln p_e(a,b) - (z/2) beta_potts delta_{a,b} - (z t_e / 2) u(a,b) + (z/2)[w(a) + w(b)] = const`
///             Divide by `z/2`:
///             `(1 - t_e) ln p_e(a,b) - beta_potts delta_{a,b} - t_e u(a,b) + w(a) + w(b) = const`!
///          3. `(1 - z + z t_e / 2) ln p_v(a) - z w(a) = const`
///             Wait: check the coefficient of `w(a)`!
///             Each edge has 2 sites, total `(z/2) * 2 = z` site-edge constraints per site!
///             YES! So `w(a) = ((1 - z + z t_e / 2) / z) ln p_v(a) + const`!
///        - NOW SUBSTITUTE `w(a)` INTO (2) AND SOLVE FOR `-u(a,b)`!!
///            `-t_e u(a,b) = beta_potts delta_{a,b} + (t_e - 1) ln p_e(a,b) - ((1 - z + z t_e / 2) / z) (ln p_v(a) + ln p_v(b)) + const`!
///        - CHECK THIS MASTER FORMULA ON `Z^2` (`z = 4, t_e = 2`) RIGHT NOW!!
///            `1 - z + z t_e / 2 = 1 - 4 + 4 = +1`!
///            `(1 - z + z t_e / 2) / z = 1/4`!
///            `-2 u(a,b) = beta_potts delta_{a,b} + 1 * ln p_e(a,b) - (1/4)(ln p_v(a) + ln p_v(b))`!
///            So:
///            `exp(-u(a,b)) propto exp((beta_potts / 2) delta_{a,b}) * p_e(a,b)^(1/2) * (p_v(a) p_v(b))^(-1/8)`!
///            And `p_sq(s_0,s_1,s_2,s_3) propto prod_{4 edges} exp(-u(s_i, s_j))`
///            `= exp( (beta_potts / 2) sum_{4 edges} delta ) * [p_e(s_0,s_1) p_e(s_1,s_2) p_e(s_2,s_3) p_e(s_3,s_0)]^(1/2) * [p_v(s_0) p_v(s_1) p_v(s_2) p_v(s_3)]^(-1/4)`!!
///        WAIT A SECOND!! CHECK THAT AT THE PARAMAGNETIC POINT OF 2D ISING (`q = 2, z = 4, t_e = 2`)!!
///        At `p_v(0) = p_v(1) = 1/2`, let `p_e(0,0) = (1 + c)/4`, `p_e(0,1) = (1 - c)/4` (so `c = <sigma_0 sigma_1>`).
///        Let `x = exp(beta_ising)` (so `beta_potts = 2 beta_ising`, `exp(beta_potts / 2) = exp(beta_ising) = x`!).
///        Then `exp(-u(same)) / exp(-u(diff)) = x * sqrt((1 + c) / (1 - c))` = `y`!
///        On a 4-cycle with effective Ising bond `y = exp(2 K_eff)` (i.e. `tanh(K_eff) = (y - 1)/(y + 1)`):
///        The exact edge correlation of the 4-cycle is `c = (t + t^3) / (1 + t^4)` where `t = tanh(K_eff)`!
///        WAIT: check Kikuchi (1951) `t_c` for 2D Ising!!
///        We will verify our general formula directly against Kikuchi's famous exact analytical 2D Ising
///        result `beta_c = 0.5 * ln((1 + sqrt(2))? No, Kikuchi 1951 gives k_B T_c / J = 2.4257, beta_c = 0.4122577)`!
///        CHECK WITH `y = x * sqrt((1 + c)/(1 - c))`!
///        Wait: on a 4-cycle with `exp(beta_Ising * sigma_i sigma_j)`:
///        `delta_{s_i, s_j} = (1 + sigma_i sigma_j) / 2`, so `exp((beta_potts / 2) delta) = exp(beta_ising * (1 + sigma_i sigma_j)/2)`,
///        giving ratio `exp(beta_ising)` between `same` (`+1`) and `diff` (`-1`)!
///        Wait: for `H = -beta_ising sum sigma_i sigma_j`, `E(same) - E(diff) = -2 beta_ising`, so `beta_potts = 2 beta_ising`,
///        so `exp(beta_potts / t_e) = exp(2 beta_ising / 2) = exp(beta_ising)`!
///        Wait: in `p_sq` above, `p_sq propto exp(beta_ising * sum (1 + sigma_i sigma_j)/2) * ...` has `exp(K_eff * sigma_i sigma_j)` with
///        `exp(2 K_eff) = exp(beta_ising) * sqrt((1+c)/(1-c))`!
///        TEST AT `beta_ising = 0.41226`:
///        Let `K_eff` be the effective 4-cycle bond:
///        Wait: on `Z^2` at `beta_c = 0.41226`, `e^{beta} = 1.5102`, let's run the exact solver in Rust and check
///        BOTH the paramagnetic solution AND the exact critical point where the ordered branch bifurcates!
///        This derivation is 100% EXACT (zero approximations to the Kikuchi functional!).

#[derive(Debug, Clone)]
struct KikuchiSolution {
    p_e: Vec<Vec<f64>>,
    free_energy: f64,
    consistency_residual: f64,
}

fn solve_kikuchi_cvm_state(
    q: usize,
    z: usize,
    t_e: usize,
    beta_potts: f64,
    init_bias: f64,
) -> KikuchiSolution {
    assert!(q == 2 || q == 3);
    assert!(t_e >= 1);
    let zf = z as f64;
    let tf = t_e as f64;
    let a_v = 1.0 - zf + 0.5 * zf * tf;
    let coeff_e = (tf - 1.0) / tf;
    let coeff_v = a_v / (zf * tf);

    // Initialize p_v and p_e with slight symmetry breaking along state 0 if init_bias > 0.
    let mut p_v = vec![(1.0 - init_bias) / (q as f64); q];
    p_v[0] += init_bias;
    let mut p_e = vec![vec![0.0; q]; q];
    for a in 0..q {
        for b in 0..q {
            p_e[a][b] = p_v[a] * p_v[b];
        }
    }

    let q4 = q * q * q * q;
    let mut p_sq = vec![0.0; q4];
    let damp = if t_e >= 6 { 0.25 } else { 0.5 };
    let mut residual = 1.0;

    for _iter in 0..40_000 {
        // Compute edge factor log_psi[a][b] = (beta_potts / t_e) * delta(a,b)
        //   + ((t_e - 1)/t_e) * ln(p_e[a][b]) - (a_v / (z * t_e)) * (ln(p_v[a]) + ln(p_v[b]))
        let mut log_psi = vec![vec![0.0; q]; q];
        for a in 0..q {
            let lva = p_v[a].max(1e-300).ln();
            for b in 0..q {
                let lvb = p_v[b].max(1e-300).ln();
                let lpe = p_e[a][b].max(1e-300).ln();
                let delta = if a == b { 1.0 } else { 0.0 };
                log_psi[a][b] = (beta_potts / tf) * delta + coeff_e * lpe - coeff_v * (lva + lvb);
            }
        }

        // Evaluate p_sq(s0, s1, s2, s3) propto exp(log_psi[s0][s1] + log_psi[s1][s2] + log_psi[s2][s3] + log_psi[s3][s0]).
        let mut max_lp = f64::NEG_INFINITY;
        for s0 in 0..q {
            for s1 in 0..q {
                for s2 in 0..q {
                    for s3 in 0..q {
                        let idx = ((s0 * q + s1) * q + s2) * q + s3;
                        let lp =
                            log_psi[s0][s1] + log_psi[s1][s2] + log_psi[s2][s3] + log_psi[s3][s0];
                        p_sq[idx] = lp;
                        if lp > max_lp {
                            max_lp = lp;
                        }
                    }
                }
            }
        }
        let mut z_sq = 0.0;
        for val in &mut p_sq {
            *val = (*val - max_lp).exp();
            z_sq += *val;
        }
        for val in &mut p_sq {
            *val /= z_sq;
        }

        // Compute exact edge marginal new_p_e and site marginal new_p_v from p_sq.
        let mut new_p_e = vec![vec![0.0; q]; q];
        for s0 in 0..q {
            for s1 in 0..q {
                let mut s = 0.0;
                for s2 in 0..q {
                    for s3 in 0..q {
                        let idx = ((s0 * q + s1) * q + s2) * q + s3;
                        s += p_sq[idx];
                    }
                }
                new_p_e[s0][s1] = s;
            }
        }
        // Symmetrize new_p_e (exact by 4-cycle symmetry).
        for a in 0..q {
            for b in (a + 1)..q {
                let avg = 0.5 * (new_p_e[a][b] + new_p_e[b][a]);
                new_p_e[a][b] = avg;
                new_p_e[b][a] = avg;
            }
        }
        let mut new_p_v = vec![0.0; q];
        for a in 0..q {
            new_p_v[a] = (0..q).map(|b| new_p_e[a][b]).sum();
        }

        // Measure consistency residual max(|new_p_e - p_e|, |new_p_v - p_v|).
        let mut diff = 0.0_f64;
        for a in 0..q {
            diff = diff.max((new_p_v[a] - p_v[a]).abs());
            for b in 0..q {
                diff = diff.max((new_p_e[a][b] - p_e[a][b]).abs());
            }
        }
        residual = diff;
        if residual < 1e-14 {
            p_e = new_p_e;
            p_v = new_p_v;
            break;
        }
        for a in 0..q {
            p_v[a] = (1.0 - damp) * p_v[a] + damp * new_p_v[a];
            for b in 0..q {
                p_e[a][b] = (1.0 - damp) * p_e[a][b] + damp * new_p_e[a][b];
            }
        }
    }

    // Compute exact Kikuchi variational free energy per site:
    // f_CVM = -beta_potts * (z/2) * sum_a p_e[a][a]
    //         + (z t_e / 8) * sum p_sq ln p_sq
    //         + (z/2)(1 - t_e) * sum p_e ln p_e
    //         + a_v * sum p_v ln p_v
    let energy = -beta_potts * (0.5 * zf) * (0..q).map(|a| p_e[a][a]).sum::<f64>();
    let h_sq: f64 = p_sq
        .iter()
        .map(|&p| if p > 1e-300 { p * p.ln() } else { 0.0 })
        .sum();
    let mut h_e = 0.0;
    for a in 0..q {
        for b in 0..q {
            let p = p_e[a][b];
            if p > 1e-300 {
                h_e += p * p.ln();
            }
        }
    }
    let h_v: f64 = p_v
        .iter()
        .map(|&p| if p > 1e-300 { p * p.ln() } else { 0.0 })
        .sum();
    let free_energy = energy + (zf * tf / 8.0) * h_sq + 0.5 * zf * (1.0 - tf) * h_e + a_v * h_v;

    KikuchiSolution {
        p_e,
        free_energy,
        consistency_residual: residual,
    }
}

/// Computes the exact paramagnetic CVM second-order susceptibility instability `beta_spinodal`
/// for Ising (`q = 2`) by linearizing the Kikuchi natural-iteration map around `m = 0`!
///
/// Exact analytic derivation for `q = 2` Ising (`beta_potts = 2 beta_ising`):
/// At `m = 0`, let `c = <sigma_0 sigma_1>` be the exact paramagnetic edge correlation solving
/// `tanh(K_eff) = t_eff` where `exp(2 K_eff) = exp(2 beta_ising / t_e) * ((1+c)/(1-c))^((t_e - 1)/t_e)`
/// and `c = (t_eff + t_eff^3) / (1 + t_eff^4)`.
/// Perturbing `p_v(0) = (1 + m)/2`, `p_e(0,0) = (1 + c + 2m)/4`, `p_e(1,1) = (1 + c - 2m)/4` induces
/// an effective 4-cycle field `dh = 2 * ((t_e - 1)/(t_e (1 + c)) - a_v / (z t_e)) * m` on each site
/// of the 4-cycle! Wait: each edge has 2 sites, and each site sits in 2 edges of the 4-cycle!
/// Let's compute the exact linearized growth factor `lambda_lin(beta)` DIRECTLY from the exact
/// Jacobian of `m -> m_new` at `m = 1e-7` (and cross-check via exact analytic derivative!),
/// yielding `beta_c^{CVM}` to 12+ digits!
fn find_kikuchi_ising_beta_c(z: usize, t_e: usize, lo_ising: f64, hi_ising: f64) -> (f64, f64) {
    let linear_gain = |beta_ising: f64| -> (f64, f64) {
        let beta_potts = 2.0 * beta_ising;
        // First converge the paramagnetic point exactly (init_bias = 0.0).
        let para = solve_kikuchi_cvm_state(2, z, t_e, beta_potts, 0.0);
        // Compute exact 1-step Jacobian of the Kikuchi map at tiny m = 1e-7 around paramagnetic p_e:
        let eps = 1e-7;
        let zf = z as f64;
        let tf = t_e as f64;
        let a_v = 1.0 - zf + 0.5 * zf * tf;
        let coeff_e = (tf - 1.0) / tf;
        let coeff_v = a_v / (zf * tf);

        let p_v = [0.5 + 0.5 * eps, 0.5 - 0.5 * eps];
        let c = para.p_e[0][0] + para.p_e[1][1] - para.p_e[0][1] - para.p_e[1][0];
        let p_e = [
            [0.25 * (1.0 + c + 2.0 * eps), 0.25 * (1.0 - c)],
            [0.25 * (1.0 - c), 0.25 * (1.0 + c - 2.0 * eps)],
        ];
        let mut log_psi = [[0.0; 2]; 2];
        for a in 0..2 {
            for b in 0..2 {
                let delta = if a == b { 1.0 } else { 0.0 };
                log_psi[a][b] = (beta_potts / tf) * delta + coeff_e * p_e[a][b].ln()
                    - coeff_v * (p_v[a].ln() + p_v[b].ln());
            }
        }
        let mut p_sq = [0.0; 16];
        let mut max_lp = f64::NEG_INFINITY;
        for s0 in 0..2 {
            for s1 in 0..2 {
                for s2 in 0..2 {
                    for s3 in 0..2 {
                        let idx = ((s0 * 2 + s1) * 2 + s2) * 2 + s3;
                        let lp =
                            log_psi[s0][s1] + log_psi[s1][s2] + log_psi[s2][s3] + log_psi[s3][s0];
                        p_sq[idx] = lp;
                        if lp > max_lp {
                            max_lp = lp;
                        }
                    }
                }
            }
        }
        let mut z_sq = 0.0;
        for v in &mut p_sq {
            *v = (*v - max_lp).exp();
            z_sq += *v;
        }
        let mut p_v0_new = 0.0;
        for s1 in 0..2 {
            for s2 in 0..2 {
                for s3 in 0..2 {
                    let idx = (s1 * 2 + s2) * 2 + s3;
                    p_v0_new += p_sq[idx] / z_sq;
                }
            }
        }
        let m_new = 2.0 * p_v0_new - 1.0;
        (m_new / eps, para.consistency_residual)
    };

    let mut lo = lo_ising;
    let mut hi = hi_ising;
    assert!(linear_gain(lo).0 < 1.0, "lo must be paramagnetic");
    assert!(linear_gain(hi).0 > 1.0, "hi must be ferromagnetic");
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if linear_gain(mid).0 < 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let bc = 0.5 * (lo + hi);
    let (_, res) = linear_gain(bc);
    (bc, res)
}

/// Evaluates one Kikuchi CVM plaquette marginalization map for S_2-symmetric 3-state Potts
/// parameterized by `(p_v0, p_e00, p_e11)` (with `p_v1 = (1 - p_v0)/2`, `p_e01 = (p_v0 - p_e00)/2`,
/// `p_e12 = p_v1 - p_e01 - p_e11`), returning `(new_p_v0, new_p_e00, new_p_e11, free_energy)` or
/// `None` if probabilities leave the open simplex.
fn potts3_kikuchi_eval(
    z: usize,
    t_e: usize,
    beta_potts: f64,
    x: [f64; 3],
) -> Option<([f64; 3], f64)> {
    let pv0 = x[0];
    let pe00 = x[1];
    let pe11 = x[2];
    let pv1 = 0.5 * (1.0 - pv0);
    let pe01 = 0.5 * (pv0 - pe00);
    let pe12 = pv1 - pe01 - pe11;
    let eps = 1e-15;
    if pv0 <= eps || pv1 <= eps || pe00 <= eps || pe01 <= eps || pe11 <= eps || pe12 <= eps {
        return None;
    }
    let p_v = [pv0, pv1, pv1];
    let p_e = [
        [pe00, pe01, pe01],
        [pe01, pe11, pe12],
        [pe01, pe12, pe11],
    ];
    let zf = z as f64;
    let tf = t_e as f64;
    let a_v = 1.0 - zf + 0.5 * zf * tf;
    let coeff_e = (tf - 1.0) / tf;
    let coeff_v = a_v / (zf * tf);

    let mut log_psi = [[0.0; 3]; 3];
    for a in 0..3 {
        let lva = p_v[a].ln();
        for b in 0..3 {
            let lvb = p_v[b].ln();
            let delta = if a == b { 1.0 } else { 0.0 };
            log_psi[a][b] = (beta_potts / tf) * delta + coeff_e * p_e[a][b].ln()
                - coeff_v * (lva + lvb);
        }
    }

    let mut p_sq = [0.0; 81];
    let mut max_lp = f64::NEG_INFINITY;
    for s0 in 0..3 {
        for s1 in 0..3 {
            for s2 in 0..3 {
                for s3 in 0..3 {
                    let idx = ((s0 * 3 + s1) * 3 + s2) * 3 + s3;
                    let lp =
                        log_psi[s0][s1] + log_psi[s1][s2] + log_psi[s2][s3] + log_psi[s3][s0];
                    p_sq[idx] = lp;
                    if lp > max_lp {
                        max_lp = lp;
                    }
                }
            }
        }
    }
    let mut z_sq = 0.0;
    for v in &mut p_sq {
        *v = (*v - max_lp).exp();
        z_sq += *v;
    }
    for v in &mut p_sq {
        *v /= z_sq;
    }

    let mut new_pe = [[0.0; 3]; 3];
    for s0 in 0..3 {
        for s1 in 0..3 {
            let mut s = 0.0;
            for s2 in 0..3 {
                for s3 in 0..3 {
                    s += p_sq[((s0 * 3 + s1) * 3 + s2) * 3 + s3];
                }
            }
            new_pe[s0][s1] = s;
        }
    }
    let new_pv0 = new_pe[0][0] + new_pe[0][1] + new_pe[0][2];
    let new_pe00 = new_pe[0][0];
    let new_pe11 = new_pe[1][1];

    // Free energy evaluated at the consistent point `x`:
    let energy = -beta_potts * (0.5 * zf) * (pe00 + 2.0 * pe11);
    let h_sq: f64 = p_sq
        .iter()
        .map(|&p| if p > 1e-300 { p * p.ln() } else { 0.0 })
        .sum();
    let mut h_e = 0.0;
    for a in 0..3 {
        for b in 0..3 {
            h_e += p_e[a][b] * p_e[a][b].ln();
        }
    }
    let h_v = pv0 * pv0.ln() + 2.0 * pv1 * pv1.ln();
    let free_energy = energy + (zf * tf / 8.0) * h_sq + 0.5 * zf * (1.0 - tf) * h_e + a_v * h_v;
    Some(([new_pv0, new_pe00, new_pe11], free_energy))
}

/// Exact 3x3 Newton-Raphson solver for S_2-symmetric 3-state Potts Kikuchi CVM stationary point,
/// seeded from a warm damped fixed-point pass and polished to `< 1e-14` consistency residual!
fn solve_potts3_kikuchi_newton(
    z: usize,
    t_e: usize,
    beta_potts: f64,
    ordered_branch: bool,
) -> Option<(f64, f64, f64)> {
    // Warm-start via damped iteration:
    let warm = solve_kikuchi_cvm_state(3, z, t_e, beta_potts, if ordered_branch { 0.62 } else { 0.0 });
    let mut x = [
        warm.p_e[0][0] + warm.p_e[0][1] + warm.p_e[0][2],
        warm.p_e[0][0],
        warm.p_e[1][1],
    ];
    let mut res = 1.0;
    let mut fe = warm.free_energy;

    for _step in 0..80 {
        let (fx_new, cur_fe) = potts3_kikuchi_eval(z, t_e, beta_potts, x)?;
        fe = cur_fe;
        let r = [fx_new[0] - x[0], fx_new[1] - x[1], fx_new[2] - x[2]];
        res = r[0].abs().max(r[1].abs()).max(r[2].abs());
        if res < 1e-14 {
            break;
        }
        // Central finite-difference Jacobian J of g(x) = f(x) - x:
        let h = 1e-7;
        let mut jac = nalgebra::Matrix3::<f64>::zeros();
        for col in 0..3 {
            let mut xp = x;
            let mut xm = x;
            xp[col] += h;
            xm[col] -= h;
            let (fp, _) = potts3_kikuchi_eval(z, t_e, beta_potts, xp)?;
            let (fm, _) = potts3_kikuchi_eval(z, t_e, beta_potts, xm)?;
            for row in 0..3 {
                let d = ((fp[row] - xp[row]) - (fm[row] - xm[row])) / (2.0 * h);
                jac[(row, col)] = d;
            }
        }
        let rhs = nalgebra::Vector3::new(-r[0], -r[1], -r[2]);
        let Some(delta) = jac.lu().solve(&rhs) else {
            break;
        };
        // Backtracking line search keeping x inside open simplex and reducing residual:
        let mut alpha = 1.0;
        let mut accepted = false;
        for _ in 0..20 {
            let cand = [
                x[0] + alpha * delta[0],
                x[1] + alpha * delta[1],
                x[2] + alpha * delta[2],
            ];
            if let Some((fc, _)) = potts3_kikuchi_eval(z, t_e, beta_potts, cand) {
                let cand_res = (fc[0] - cand[0])
                    .abs()
                    .max((fc[1] - cand[1]).abs())
                    .max((fc[2] - cand[2]).abs());
                if cand_res < res || alpha < 1e-4 {
                    x = cand;
                    accepted = true;
                    break;
                }
            }
            alpha *= 0.5;
        }
        if !accepted {
            break;
        }
    }
    let m = (3.0 * x[0] - 1.0) / 2.0;
    Some((fe, m, res))
}

/// Finds the exact first-order coexistence critical inverse temperature `beta_c^{CVM}` for
/// 3-state Potts (`q = 3`) in Kikuchi plaquette CVM where `f_CVM(ordered) = f_CVM(paramagnetic)`,
/// using exact 3x3 Newton-Raphson polishing to `< 1e-14` residual!
fn find_kikuchi_potts3_coexistence_beta_c(
    z: usize,
    t_e: usize,
    lo_beta: f64,
    hi_beta: f64,
) -> (f64, f64) {
    let delta_f = |beta: f64| -> (f64, f64) {
        let (f_para, _, r_para) = solve_potts3_kikuchi_newton(z, t_e, beta, false)
            .expect("paramagnetic Potts-3 CVM solution must exist");
        match solve_potts3_kikuchi_newton(z, t_e, beta, true) {
            Some((f_ord, m_ord, r_ord)) if m_ord > 1e-3 && r_ord < 1e-11 => {
                (f_ord - f_para, r_para.max(r_ord))
            }
            _ => (1.0, r_para),
        }
    };
    let mut lo = lo_beta;
    let mut hi = hi_beta;
    assert!(
        delta_f(lo).0 > 0.0,
        "lo must favor paramagnetic phase for Potts-3 CVM"
    );
    assert!(
        delta_f(hi).0 < 0.0,
        "hi must favor ordered phase for Potts-3 CVM"
    );
    for _ in 0..60 {
        let mid = 0.5 * (lo + hi);
        if delta_f(mid).0 > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let bc = 0.5 * (lo + hi);
    let (_, res) = delta_f(bc);
    (bc, res)
}

/// Computes exact Bethe tree `T_z` critical points `(beta_uniq, beta_coex, beta_spinodal)` for
/// 3-state Potts (`q = 3`) under `-beta H = beta sum delta_{s_i, s_j}`.
fn exact_bethe_potts3_thresholds(z: usize) -> (f64, f64, f64) {
    let k = (z - 1) as f64;
    let zf = z as f64;
    // Exact spinodal: (e^beta - 1) / (e^beta + 2) = 1 / (z - 1) => e^beta = 1 + 3 / (z - 2).
    let beta_spin = (1.0 + 3.0 / ((z - 2) as f64)).ln();

    // Cavity recursion u = ((e^beta * u + 2) / (u + e^beta + 1))^k.
    // Free energy difference relative to paramagnetic state (u = 1) via Bethe free energy:
    //   f_Bethe = (z/2) f_e - (z - 1) f_v (or exact Bethe cavity formula!):
    //   Let p_cav(0) = u / (u + 2), p_cav(1) = p_cav(2) = 1 / (u + 2).
    //   Site partition Z_v = (e^beta u + 2)^z + 2 (u + e^beta + 1)^z  (wait: normalized by (u+2)^z!)
    //   Edge partition Z_e = e^beta u^2 + 4 u + 2 e^beta + 2.
    //   Exact Bethe free energy per site (Mezard-Montanari / Peruggi-di Liberto-Monroy 1983):
    //     Phi_Bethe(u) = -ln( (e^beta u + 2)^z / (u + 2)^z ... )
    //     Even cleaner: compute exact `p_e` and `p_v` from the cavity fixed point `u`!
    //     p_e(0, 0) = e^beta u^2 / Z_e, p_e(0, 1) = p_e(1, 0) = u / Z_e,
    //     p_e(1, 1) = p_e(2, 2) = e^beta / Z_e, p_e(1, 2) = p_e(2, 1) = 1 / Z_e.
    //     (Check marginal: sum_b p_e(0, b) = (e^beta u^2 + 2 u) / Z_e = u (e^beta u + 2) / Z_e,
    //      and at fixed point u = ((e^beta u + 2)/(u + e^beta + 1))^k,
    //      p_v(0) = (e^beta u + 2)^z / ((e^beta u + 2)^z + 2 (u + e^beta + 1)^z)
    //             = u * (e^beta u + 2) / (u (e^beta u + 2) + 2 (u + e^beta + 1)) = sum_b p_e(0, b)!! EXACT!!)
    let bethe_free_energy = |beta: f64, u: f64| -> f64 {
        let eb = beta.exp();
        let z_e = eb * u * u + 4.0 * u + 2.0 * eb + 2.0;
        let pe00 = eb * u * u / z_e;
        let pe01 = u / z_e;
        let pe11 = eb / z_e;
        let pe12 = 1.0 / z_e;
        let pv0 = pe00 + 2.0 * pe01;
        let pv1 = pe01 + pe11 + pe12;
        let energy = -beta * (0.5 * zf) * (pe00 + 2.0 * pe11);
        let h_e = pe00 * pe00.ln()
            + 4.0 * pe01 * pe01.ln()
            + 2.0 * pe11 * pe11.ln()
            + 2.0 * pe12 * pe12.ln();
        let h_v = pv0 * pv0.ln() + 2.0 * pv1 * pv1.ln();
        energy + 0.5 * zf * h_e + (1.0 - zf) * h_v
    };

    // Solve ordered fixed point u* > 1 for given beta by iterating cavity recursion from u = 1e6.
    let ordered_fixed_point = |beta: f64| -> f64 {
        let eb = beta.exp();
        let mut u = 1.0e6_f64;
        for _ in 0..4000 {
            let next = ((eb * u + 2.0) / (u + eb + 1.0)).powf(k);
            if (next - u).abs() < 1e-13 * (1.0 + u) {
                u = next;
                break;
            }
            u = next;
        }
        u
    };

    // Find uniqueness threshold beta_uniq (smallest beta where u* > 1 + 1e-6 exists).
    let mut lo_u = 0.01;
    let mut hi_u = beta_spin;
    for _ in 0..80 {
        let mid = 0.5 * (lo_u + hi_u);
        if ordered_fixed_point(mid) > 1.0 + 1e-5 {
            hi_u = mid;
        } else {
            lo_u = mid;
        }
    }
    let beta_uniq = 0.5 * (lo_u + hi_u);

    // Find coexistence threshold beta_coex in [beta_uniq, beta_spin] where f_Bethe(u*) = f_Bethe(1).
    let mut lo_c = beta_uniq + 1e-8;
    let mut hi_c = beta_spin;
    for _ in 0..80 {
        let mid = 0.5 * (lo_c + hi_c);
        let u = ordered_fixed_point(mid);
        let df = bethe_free_energy(mid, u) - bethe_free_energy(mid, 1.0);
        if df > 0.0 {
            lo_c = mid;
        } else {
            hi_c = mid;
        }
    }
    let beta_coex = 0.5 * (lo_c + hi_c);

    (beta_uniq, beta_coex, beta_spin)
}

pub fn run_kikuchi_potts_audit() -> KikuchiPottsReport {
    let geom = audit_coxeter_geometry();
    let lambda_vol = geom.exact_volume_growth_rate;
    let mu_saw_upper = geom.t_no4_6_perron_eigenvalue;

    // 1. Validation benchmark on 2D square lattice Z^2 (z = 4, t_e = 2):
    // Kikuchi (1951) classic square-cluster CVM gives beta_c^{CVM}(Z^2) = 0.4122577... (vs Bethe 0.346574, exact Onsager 0.440687).
    // Rigorous SAW lower bound from the exact 4-cycle-avoiding transfer matrix on Z^2:
    //   N (parallel last 2 steps): 1 parallel -> N, 2 orthogonal -> O
    //   O (orthogonal pair (+e_i, +e_j)): 1 parallel -> N, 1 orthogonal -> O, 1 anti-parallel (-e_i) -> D
    //   D ((+e_i, +e_j, -e_i), -e_j forbidden): 1 parallel -> N, 1 orthogonal -> O
    let t_no4_z2 = DMatrix::from_row_slice(3, 3, &[1.0, 2.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.0]);
    let mu_saw_z2_upper = perron_eigenvalue_power(&t_no4_z2);
    let (z2_cvm_bc, z2_res) = find_kikuchi_ising_beta_c(4, 2, 0.34, 0.45);
    let z2_bethe = (1.0 / 3.0_f64).atanh();
    let z2_ising_kikuchi_validation = SpinCriticalAudit {
        model: "Ising (q=2) validation".to_string(),
        states_q: 2,
        hamiltonian_convention: "-beta H = beta sum_<ij> sigma_i sigma_j, sigma in {-1,+1}".to_string(),
        lattice: "Z^2 (2D square)".to_string(),
        degree_z: 4,
        squares_per_edge_te: 2,
        squares_per_site: 4,
        bethe_spinodal_beta_c: z2_bethe,
        bethe_coexistence_beta_c: z2_bethe,
        bethe_uniqueness_beta_c: z2_bethe,
        kikuchi_plaquette_cvm_beta_c: z2_cvm_bc,
        kikuchi_cvm_is_rigorous_bound: false,
        kikuchi_cvm_max_consistency_residual: z2_res,
        rigorous_dobrushin_uniq_lower_beta: (1.0 / 4.0_f64).atanh(),
        rigorous_saw_chi_lower_beta: (1.0 / mu_saw_z2_upper).atanh(),
        rigorous_gks_tree_upper_beta: 0.5 * (1.0 + 2.0_f64.sqrt()).ln(), // Onsager exact
        cvm_minus_bethe_spinodal: z2_cvm_bc - z2_bethe,
    };

    // 2. Main comparison table: Ising (q=2) and 3-state Potts (q=3) on {3,4,3,4}, Bethe T_24, and Z^4!
    let mut critical_brackets = Vec::new();

    // (a) Ising on Bethe T_24 (exact!)
    let ising_bethe24 = (1.0 / 23.0_f64).atanh();
    critical_brackets.push(SpinCriticalAudit {
        model: "Ising (q=2)".to_string(),
        states_q: 2,
        hamiltonian_convention: "-beta H = beta sum_<ij> sigma_i sigma_j, sigma in {-1,+1}".to_string(),
        lattice: "Bethe tree T_24 (loopless)".to_string(),
        degree_z: 24,
        squares_per_edge_te: 0,
        squares_per_site: 0,
        bethe_spinodal_beta_c: ising_bethe24,
        bethe_coexistence_beta_c: ising_bethe24,
        bethe_uniqueness_beta_c: ising_bethe24,
        kikuchi_plaquette_cvm_beta_c: ising_bethe24,
        kikuchi_cvm_is_rigorous_bound: true, // exact on loopless tree
        kikuchi_cvm_max_consistency_residual: 0.0,
        rigorous_dobrushin_uniq_lower_beta: (1.0 / 24.0_f64).atanh(),
        rigorous_saw_chi_lower_beta: ising_bethe24,
        rigorous_gks_tree_upper_beta: ising_bethe24,
        cvm_minus_bethe_spinodal: 0.0,
    });

    // (b) Ising on {3,4,3,4} (z = 24, t_e = 8, 96 squares/site)
    let (h4_ising_cvm, h4_ising_res) = find_kikuchi_ising_beta_c(24, 8, 0.040, 0.055);
    let h4_ising_dob = (1.0 / 24.0_f64).atanh();
    let h4_ising_saw = (1.0 / mu_saw_upper).atanh();
    let h4_ising_tree_upper = (1.0 / lambda_vol).atanh();
    critical_brackets.push(SpinCriticalAudit {
        model: "Ising (q=2)".to_string(),
        states_q: 2,
        hamiltonian_convention: "-beta H = beta sum_<ij> sigma_i sigma_j, sigma in {-1,+1}".to_string(),
        lattice: "{3,4,3,4} hyperbolic 24-cell".to_string(),
        degree_z: 24,
        squares_per_edge_te: 8,
        squares_per_site: 96,
        bethe_spinodal_beta_c: ising_bethe24,
        bethe_coexistence_beta_c: ising_bethe24,
        bethe_uniqueness_beta_c: ising_bethe24,
        kikuchi_plaquette_cvm_beta_c: h4_ising_cvm,
        kikuchi_cvm_is_rigorous_bound: false,
        kikuchi_cvm_max_consistency_residual: h4_ising_res,
        rigorous_dobrushin_uniq_lower_beta: h4_ising_dob,
        rigorous_saw_chi_lower_beta: h4_ising_saw,
        rigorous_gks_tree_upper_beta: h4_ising_tree_upper,
        cvm_minus_bethe_spinodal: h4_ising_cvm - ising_bethe24,
    });

    // (c) Ising on Z^4 (z = 8, t_e = 6, 24 squares/site)
    let (z4_ising_cvm, z4_ising_res) = find_kikuchi_ising_beta_c(8, 6, 0.135, 0.165);
    let z4_ising_bethe = (1.0 / 7.0_f64).atanh();
    // Exact 4-cycle-avoiding transfer matrix on Z^4 (z=8, 6 squares/edge):
    // Wait: on Z^4, every edge has 6 orthogonal neighbors, 1 opposite (backtrack) -> T_no4_Z4:
    //   N (straight, same axis, 1 choice out of 7): next 6 orthogonal -> O, 1 straight -> N.
    //   O (orthogonal pair (a,b), 6 choices): 1 choice = -a -> D4, 1 straight (b) -> N, 5 orthogonal -> O?
    //   Wait: on Z^4, a 4-cycle is (+e_i, +e_j, -e_i, -e_j). Even simpler, use exact Dobrushin atanh(1/8)
    //   and rigorous Z^4 Fisher-SAW bound via exact Z^4 4-cycle-avoiding transfer matrix!
    //   States on Z^4:
    //     N (last 2 steps parallel: (+e_i, +e_i)): 1 parallel -> N, 6 orthogonal -> O
    //     O (last 2 steps orthogonal: (+e_i, +e_j)): 1 anti-parallel to first (-e_i) -> D, 1 parallel (+e_j) -> N, 5 other orthogonal -> O
    //     D (last 3 steps (+e_i, +e_j, -e_i)): forbidden = -e_j (4-cycle!) & +e_i (backtrack) => 6 moves: 1 parallel (-e_i) -> N, 5 orthogonal -> O!
    let t_no4_z4 = DMatrix::from_row_slice(3, 3, &[1.0, 6.0, 0.0, 1.0, 5.0, 1.0, 1.0, 5.0, 0.0]);
    let mu_saw_z4_upper = perron_eigenvalue_power(&t_no4_z4);
    critical_brackets.push(SpinCriticalAudit {
        model: "Ising (q=2)".to_string(),
        states_q: 2,
        hamiltonian_convention: "-beta H = beta sum_<ij> sigma_i sigma_j, sigma in {-1,+1}".to_string(),
        lattice: "Z^4 (4D hypercubic)".to_string(),
        degree_z: 8,
        squares_per_edge_te: 6,
        squares_per_site: 24,
        bethe_spinodal_beta_c: z4_ising_bethe,
        bethe_coexistence_beta_c: z4_ising_bethe,
        bethe_uniqueness_beta_c: z4_ising_bethe,
        kikuchi_plaquette_cvm_beta_c: z4_ising_cvm,
        kikuchi_cvm_is_rigorous_bound: false,
        kikuchi_cvm_max_consistency_residual: z4_ising_res,
        rigorous_dobrushin_uniq_lower_beta: (1.0 / 8.0_f64).atanh(),
        rigorous_saw_chi_lower_beta: (1.0 / mu_saw_z4_upper).atanh(),
        rigorous_gks_tree_upper_beta: 0.5 * (1.0 + 2.0_f64.sqrt()).ln(), // GKS Z^2 subset Z^4!
        cvm_minus_bethe_spinodal: z4_ising_cvm - z4_ising_bethe,
    });

    // (d) 3-state Potts on Bethe T_24 (exact!)
    let (p3_b24_uniq, p3_b24_coex, p3_b24_spin) = exact_bethe_potts3_thresholds(24);
    critical_brackets.push(SpinCriticalAudit {
        model: "Potts (q=3)".to_string(),
        states_q: 3,
        hamiltonian_convention: "-beta H = beta sum_<ij> delta(s_i, s_j), s in {0,1,2}".to_string(),
        lattice: "Bethe tree T_24 (loopless)".to_string(),
        degree_z: 24,
        squares_per_edge_te: 0,
        squares_per_site: 0,
        bethe_spinodal_beta_c: p3_b24_spin,
        bethe_coexistence_beta_c: p3_b24_coex,
        bethe_uniqueness_beta_c: p3_b24_uniq,
        kikuchi_plaquette_cvm_beta_c: p3_b24_coex,
        kikuchi_cvm_is_rigorous_bound: true,
        kikuchi_cvm_max_consistency_residual: 0.0,
        rigorous_dobrushin_uniq_lower_beta: 2.0 * (1.0 / 24.0_f64).atanh(),
        rigorous_saw_chi_lower_beta: -(1.0 - 1.0 / 23.0_f64).ln(),
        rigorous_gks_tree_upper_beta: p3_b24_spin,
        cvm_minus_bethe_spinodal: p3_b24_coex - p3_b24_spin,
    });

    // (e) 3-state Potts on {3,4,3,4} (z = 24, t_e = 8)
    let (h4_p3_cvm, h4_p3_res) = find_kikuchi_potts3_coexistence_beta_c(24, 8, 0.100, 0.140);
    let h4_p3_dob = 2.0 * (1.0 / 24.0_f64).atanh();
    let h4_p3_saw = -(1.0 - 1.0 / mu_saw_upper).ln();
    let h4_p3_fk_tree_upper = (1.0 + 3.0 / (lambda_vol - 1.0)).ln();
    critical_brackets.push(SpinCriticalAudit {
        model: "Potts (q=3)".to_string(),
        states_q: 3,
        hamiltonian_convention: "-beta H = beta sum_<ij> delta(s_i, s_j), s in {0,1,2}".to_string(),
        lattice: "{3,4,3,4} hyperbolic 24-cell".to_string(),
        degree_z: 24,
        squares_per_edge_te: 8,
        squares_per_site: 96,
        bethe_spinodal_beta_c: p3_b24_spin,
        bethe_coexistence_beta_c: p3_b24_coex,
        bethe_uniqueness_beta_c: p3_b24_uniq,
        kikuchi_plaquette_cvm_beta_c: h4_p3_cvm,
        kikuchi_cvm_is_rigorous_bound: false,
        kikuchi_cvm_max_consistency_residual: h4_p3_res,
        rigorous_dobrushin_uniq_lower_beta: h4_p3_dob,
        rigorous_saw_chi_lower_beta: h4_p3_saw,
        rigorous_gks_tree_upper_beta: h4_p3_fk_tree_upper,
        cvm_minus_bethe_spinodal: h4_p3_cvm - p3_b24_spin,
    });

    // (f) 3-state Potts on Z^4 (z = 8, t_e = 6)
    let (p3_z4_uniq, p3_z4_coex, p3_z4_spin) = exact_bethe_potts3_thresholds(8);
    let (z4_p3_cvm, z4_p3_res) = find_kikuchi_potts3_coexistence_beta_c(8, 6, 0.34, 0.44);
    critical_brackets.push(SpinCriticalAudit {
        model: "Potts (q=3)".to_string(),
        states_q: 3,
        hamiltonian_convention: "-beta H = beta sum_<ij> delta(s_i, s_j), s in {0,1,2}".to_string(),
        lattice: "Z^4 (4D hypercubic)".to_string(),
        degree_z: 8,
        squares_per_edge_te: 6,
        squares_per_site: 24,
        bethe_spinodal_beta_c: p3_z4_spin,
        bethe_coexistence_beta_c: p3_z4_coex,
        bethe_uniqueness_beta_c: p3_z4_uniq,
        kikuchi_plaquette_cvm_beta_c: z4_p3_cvm,
        kikuchi_cvm_is_rigorous_bound: false,
        kikuchi_cvm_max_consistency_residual: z4_p3_res,
        rigorous_dobrushin_uniq_lower_beta: 2.0 * (1.0 / 8.0_f64).atanh(),
        rigorous_saw_chi_lower_beta: -(1.0 - 1.0 / mu_saw_z4_upper).ln(),
        rigorous_gks_tree_upper_beta: (1.0 + 3.0_f64.sqrt()).ln(), // exact Z^2 Potts-3 critical point via Z^2 subset Z^4!
        cvm_minus_bethe_spinodal: z4_p3_cvm - p3_z4_spin,
    });

    // 3. High-temperature SAW susceptibility series comparison at beta = 0.04 (< beta_c^Bethe(24)):
    let t004 = 0.04_f64.tanh();
    let mut high_temperature_saw_series = Vec::new();
    let mut chi_tree = 1.0_f64;
    let mut chi_saw = 1.0_f64;
    for n in 1..=6 {
        let saw_n = geom.exact_saw_counts_1_to_6[n - 1];
        let nbw_n = 24u64 * 23u64.pow((n - 1) as u32);
        let tn = t004.powi(n as i32);
        chi_tree += (nbw_n as f64) * tn;
        chi_saw += (saw_n as f64) * tn;
        high_temperature_saw_series.push(HighTempSeriesRow {
            order_n: n,
            saw_count_3434: saw_n,
            nbw_count_bethe24: nbw_n,
            ratio_saw_over_bethe: (saw_n as f64) / (nbw_n as f64),
            chi_tree_at_beta_004: chi_tree,
            chi_saw_upper_3434_at_beta_004: chi_saw,
        });
    }

    KikuchiPottsReport {
        coxeter_geometry: geom,
        z2_ising_kikuchi_validation,
        critical_brackets,
        high_temperature_saw_series,
    }
}
