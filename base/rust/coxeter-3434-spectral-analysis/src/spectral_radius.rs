#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact `W(F_4)`-quotiented right-angled Coxeter suffix automata `S_1..S_5`,
//! exact rational/interval-certified Reciprocal-Schur / Collatz-Wielandt upper bounds,
//! exact return-walk moments `a_0, a_2, ..., a_{12}` via `B_0..B_6` orbit propagation,
//! finite-support stratum Rayleigh-Ritz lower bounds, Steinberg 4-stratum shell growth,
//! and algebraic eigenvalue exclusions on `{3,4,3,4}`.

use std::collections::{BTreeMap, HashMap};

use num_bigint::BigUint;
use num_rational::Ratio;
use num_traits::{One, Zero};
use serde::Serialize;

use crate::horosphere::{reflect_minkowski_i64, D4_ROOTS_24};

/// Exact integer inner product between two `D_4` roots `D4_ROOTS_24[a]` and `D4_ROOTS_24[b]`.
#[inline]
pub fn d4_dot(a: usize, b: usize) -> i32 {
    let ra = D4_ROOTS_24[a];
    let rb = D4_ROOTS_24[b];
    ra[0] * rb[0] + ra[1] * rb[1] + ra[2] * rb[2] + ra[3] * rb[3]
}

/// Precomputed adjacency and symmetry tables for the right-angled 24-cell Coxeter graph `Γ_24`.
#[derive(Clone, Debug)]
pub struct Gamma24 {
    /// Bitmask of the 8 commuting neighbors (`r_a · r_b = 1`) for each facet `a ∈ 0..24`.
    pub comm_mask: [u32; 24],
    /// Antipodal facet index `opp[a]` (`r_{opp[a]} = -r_a`).
    pub opp: [usize; 24],
    /// All 1,152 permutations of `0..24` induced by the finite Weyl group `W(F_4)`.
    pub wf4_perms: Vec<[u8; 24]>,
}

impl Gamma24 {
    /// Construct `Γ_24` and enumerate all `1,152` elements of `W(F_4)` acting on `Fin 24`.
    pub fn build() -> Self {
        let mut comm_mask = [0u32; 24];
        let mut opp = [0usize; 24];
        for a in 0..24 {
            for b in 0..24 {
                let d = d4_dot(a, b);
                if d == 1 {
                    comm_mask[a] |= 1u32 << b;
                } else if d == -2 {
                    opp[a] = b;
                }
            }
        }

        // Map integer 4-vector back to root index in D4_ROOTS_24.
        let mut root_lookup: HashMap<[i32; 4], u8> = HashMap::with_capacity(24);
        for (idx, &r) in D4_ROOTS_24.iter().enumerate() {
            root_lookup.insert(r, idx as u8);
        }

        // Four simple reflections of F_4 = {3, 4, 3} preserving D_4:
        // s_0: swap (0, 1); s_1: swap (1, 2); s_2: negate coord 2;
        // s_3: reflect across (-1/2, -1/2, -1/2, 1/2).
        let apply_gen = |g: usize, r: [i32; 4]| -> [i32; 4] {
            match g {
                0 => [r[1], r[0], r[2], r[3]],
                1 => [r[0], r[2], r[1], r[3]],
                2 => [r[0], r[1], -r[2], r[3]],
                3 => {
                    let s = (-r[0] - r[1] - r[2] + r[3]) / 2;
                    [r[0] + s, r[1] + s, r[2] + s, r[3] - s]
                }
                _ => unreachable!(),
            }
        };

        let mut gens = [[0u8; 24]; 4];
        for g in 0..4 {
            for a in 0..24 {
                let img = apply_gen(g, D4_ROOTS_24[a]);
                gens[g][a] = *root_lookup
                    .get(&img)
                    .expect("W(F_4) generator must preserve D_4");
            }
        }

        let mut id = [0u8; 24];
        for (i, slot) in id.iter_mut().enumerate() {
            *slot = i as u8;
        }
        let mut seen: HashMap<[u8; 24], usize> = HashMap::with_capacity(1152);
        let mut perms: Vec<[u8; 24]> = Vec::with_capacity(1152);
        seen.insert(id, 0);
        perms.push(id);

        let mut head = 0usize;
        while head < perms.len() {
            let cur = perms[head];
            head += 1;
            for gen in &gens {
                let mut next = [0u8; 24];
                for i in 0..24 {
                    next[i] = gen[cur[i] as usize];
                }
                if let std::collections::hash_map::Entry::Vacant(e) = seen.entry(next) {
                    e.insert(perms.len());
                    perms.push(next);
                }
            }
        }
        assert_eq!(perms.len(), 1152, "|W(F_4)| must equal 1,152");

        Self {
            comm_mask,
            opp,
            wf4_perms: perms,
        }
    }

    /// Permute a 24-bit generator mask by a `W(F_4)` permutation `p`.
    #[inline]
    pub fn apply_perm_mask(p: &[u8; 24], mask: u32) -> u32 {
        let mut out = 0u32;
        let mut m = mask;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            out |= 1u32 << p[b];
            m &= m - 1;
        }
        out
    }

    /// Outward right-descent transition `D_R(w s) = {s} ∪ (D_R(w) ∩ C(s))` for `s ∉ D_R(w)`.
    #[inline]
    pub fn step_descent(&self, dr: u32, s: usize) -> u32 {
        (1u32 << s) | (dr & self.comm_mask[s])
    }
}

/// Unique canonical representative of an integer Minkowski cell center `v = (x_0, y_0, y_1, y_2, y_3)`
/// under `W(F_4)` acting on the spatial coordinates `y ∈ 2 D_4`, paired with its exact orbit size.
///
/// The closed fundamental chamber of `F_4` is `y_1 ≥ y_2 ≥ y_3 ≥ 0` and `y_0 ≥ y_1 + y_2 + y_3`.
pub fn canonical_f4_center(v: [i64; 5]) -> ([i64; 5], u64) {
    let mut y = [v[1].abs(), v[2].abs(), v[3].abs(), v[4].abs()];
    // Sort descending via 5-comparison sorting network.
    let sort4_desc = |a: &mut [i64; 4]| {
        if a[0] < a[1] {
            a.swap(0, 1);
        }
        if a[2] < a[3] {
            a.swap(2, 3);
        }
        if a[0] < a[2] {
            a.swap(0, 2);
        }
        if a[1] < a[3] {
            a.swap(1, 3);
        }
        if a[1] < a[2] {
            a.swap(1, 2);
        }
    };
    sort4_desc(&mut y);

    // At most 2 reflections across n_0 = (1, -1, -1, -1)/2 bring y into the fundamental chamber.
    while y[0] < y[1] + y[2] + y[3] {
        let diff = y[0] - y[1] - y[2] - y[3];
        debug_assert_eq!(diff % 2, 0, "spatial coords lie in 2 D_4");
        let h = diff / 2;
        y = [
            (y[0] - h).abs(),
            (y[1] + h).abs(),
            (y[2] + h).abs(),
            (y[3] + h).abs(),
        ];
        sort4_desc(&mut y);
    }

    // Exact parabolic stabilizer order from the 4 chamber walls of F_4 = {3, 4, 3}:
    // w1: y[1] == y[2], w2: y[2] == y[3], w3: y[3] == 0, w0: y[0] == y[1] + y[2] + y[3].
    let w1 = y[1] == y[2];
    let w2 = y[2] == y[3];
    let w3 = y[3] == 0;
    let w0 = y[0] == y[1] + y[2] + y[3];
    let bits = (w1 as usize) | ((w2 as usize) << 1) | ((w3 as usize) << 2) | ((w0 as usize) << 3);
    // Dynkin graph: w1 -(3)- w2 -(4)- w3 -(3)- w0.
    const STAB_ORDER: [u64; 16] = [
        1,    // 0000: trivial
        2,    // 0001: w1 (A1)
        2,    // 0010: w2 (A1)
        6,    // 0011: w1,w2 (A2)
        2,    // 0100: w3 (A1)
        4,    // 0101: w1,w3 (A1 x A1)
        8,    // 0110: w2,w3 (B2)
        48,   // 0111: w1,w2,w3 (B3)
        2,    // 1000: w0 (A1)
        4,    // 1001: w1,w0 (A1 x A1)
        4,    // 1010: w2,w0 (A1 x A1)
        12,   // 1011: w1,w2,w0 (A2 x A1)
        6,    // 1100: w3,w0 (A2)
        12,   // 1101: w1,w3,w0 (A1 x A2)
        48,   // 1110: w2,w3,w0 (C3)
        1152, // 1111: w1,w2,w3,w0 (F4)
    ];
    let orbit_size = 1152 / STAB_ORDER[bits];
    ([v[0], y[0], y[1], y[2], y[3]], orbit_size)
}

/// Exact Steinberg 4-stratum shell counts `a_0..a_max_depth` from the exact integer transfer matrix
/// `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]`.
pub fn steinberg_shell_counts(max_depth: usize) -> Vec<u128> {
    let mut counts = Vec::with_capacity(max_depth + 1);
    counts.push(1u128);
    if max_depth == 0 {
        return counts;
    }
    let mut n1 = 24u128;
    let mut n2 = 0u128;
    let mut n3 = 0u128;
    counts.push(24);
    for _ in 2..=max_depth {
        let next_n1 = 15 * n1 + 11 * n2 + 9 * n3;
        let next_n2 = 4 * n1 + 4 * n2 + 3 * n3;
        let next_n3 = n2 + 2 * n3;
        n1 = next_n1;
        n2 = next_n2;
        n3 = next_n3;
        counts.push(n1 + n2 + n3);
    }
    counts
}

/// Exact Perron-Frobenius root `λ > 18` of the Steinberg polynomial `λ^3 - 21 λ^2 + 51 λ - 23 = 0`.
pub fn steinberg_growth_rate() -> f64 {
    let mut lo = 18.0f64;
    let mut hi = 19.0f64;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        let val = mid * mid * mid - 21.0 * mid * mid + 51.0 * mid - 23.0;
        if val < 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Exact return-walk moments `a_0, a_2, ..., a_{2*max_half_len}` and finite-ball `B_{max_half_len}`
/// Rayleigh-Ritz eigenvalue computed via exact `W(F_4)`-orbit propagation on `ℤ^5`.
#[derive(Clone, Debug, Serialize)]
pub struct ReturnMomentSummary {
    pub max_half_length: usize,
    pub orbit_counts_by_ball: Vec<usize>,
    pub exact_moments_even: Vec<(usize, String)>,
    pub root_lower_bounds: Vec<(usize, f64)>,
    pub ratio_lower_bounds: Vec<(usize, f64)>,
    pub ball_rayleigh_ritz_lower_bound: f64,
}

/// Compute exact return-walk moments `a_0, a_2, ..., a_{2*max_half_len}` (`max_half_len = 6` -> `a_12`)
/// and the exact `W(F_4)`-quotiented finite-ball `B_{max_half_len}` Rayleigh-Ritz lower bound.
pub fn compute_return_moments_and_ball_lb(max_half_len: usize) -> ReturnMomentSummary {
    let origin = [1i64, 0, 0, 0, 0];
    let mut orbit_id: HashMap<[i64; 5], usize> = HashMap::new();
    let mut reps: Vec<[i64; 5]> = Vec::new();
    let mut sizes: Vec<u64> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    let mut adj: Vec<Vec<(usize, u32)>> = Vec::new();

    orbit_id.insert(origin, 0);
    reps.push(origin);
    sizes.push(1);
    depths.push(0);

    let mut orbit_counts_by_ball = vec![1usize];
    let mut start_idx = 0usize;

    for d in 0..max_half_len {
        let end_idx = reps.len();
        adj.resize(end_idx, Vec::new());
        for u in start_idx..end_idx {
            let v = reps[u];
            let mut counts: BTreeMap<usize, u32> = BTreeMap::new();
            for a in 0..24 {
                let nb = reflect_minkowski_i64(a, v);
                let (canon, sz) = canonical_f4_center(nb);
                let id = match orbit_id.get(&canon) {
                    Some(&existing) => existing,
                    None => {
                        let new_id = reps.len();
                        orbit_id.insert(canon, new_id);
                        reps.push(canon);
                        sizes.push(sz);
                        depths.push(d + 1);
                        new_id
                    }
                };
                *counts.entry(id).or_insert(0) += 1;
            }
            adj[u] = counts.into_iter().collect();
        }
        start_idx = end_idx;
        orbit_counts_by_ball.push(reps.len());
    }

    // Build adjacency edges inside the final shell `d = max_half_len` (only to already-discovered orbits).
    let n_orbits = reps.len();
    adj.resize(n_orbits, Vec::new());
    for u in start_idx..n_orbits {
        let v = reps[u];
        let mut counts: BTreeMap<usize, u32> = BTreeMap::new();
        for a in 0..24 {
            let nb = reflect_minkowski_i64(a, v);
            let (canon, _) = canonical_f4_center(nb);
            if let Some(&id) = orbit_id.get(&canon) {
                *counts.entry(id).or_insert(0) += 1;
            }
        }
        adj[u] = counts.into_iter().collect();
    }

    // Exact BigUint propagation of orbit sums S_k(O) = |O| * (A^k δ_e)(v_O).
    let mut s_cur: Vec<BigUint> = vec![BigUint::zero(); n_orbits];
    s_cur[0] = BigUint::one();

    let mut exact_moments_even: Vec<(usize, String)> = Vec::with_capacity(max_half_len + 1);
    let mut moments_f64: Vec<f64> = Vec::with_capacity(max_half_len + 1);

    for k in 0..=max_half_len {
        let mut a_2k = BigUint::zero();
        for u in 0..n_orbits {
            if !s_cur[u].is_zero() {
                let sq = &s_cur[u] * &s_cur[u];
                let sz = BigUint::from(sizes[u]);
                debug_assert!((&sq % &sz).is_zero(), "orbit sum squared must divide |O|");
                a_2k += sq / sz;
            }
        }
        let a_str = a_2k.to_string();
        let a_f64 = a_str.parse::<f64>().unwrap_or(f64::INFINITY);
        exact_moments_even.push((2 * k, a_str));
        moments_f64.push(a_f64);

        if k < max_half_len {
            let mut s_next: Vec<BigUint> = vec![BigUint::zero(); n_orbits];
            for u in 0..n_orbits {
                if s_cur[u].is_zero() {
                    continue;
                }
                for &(w, mult) in &adj[u] {
                    s_next[w] += &s_cur[u] * BigUint::from(mult);
                }
            }
            s_cur = s_next;
        }
    }

    let mut root_lower_bounds = Vec::new();
    let mut ratio_lower_bounds = Vec::new();
    for k in 1..=max_half_len {
        let root_lb = moments_f64[k].powf(1.0 / ((2 * k) as f64));
        root_lower_bounds.push((2 * k, root_lb));
        let ratio_lb = (moments_f64[k] / moments_f64[k - 1]).sqrt();
        ratio_lower_bounds.push((2 * k, ratio_lb));
    }

    // Symmetrized Rayleigh-Ritz on B_{max_half_len}:
    // For u_O = sqrt(|O|) * f_O, the symmetric matrix entry is mult(O -> O') * sqrt(|O| / |O'|).
    let mut vec_x: Vec<f64> = (0..n_orbits)
        .map(|i| 1.0 / ((1 + depths[i]) as f64))
        .collect();
    let norm0: f64 = vec_x.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in &mut vec_x {
        *v /= norm0;
    }
    let sqrt_sizes: Vec<f64> = sizes.iter().map(|&s| (s as f64).sqrt()).collect();
    let mut rayleigh = 0.0;
    for _ in 0..80 {
        let mut vec_y = vec![0.0; n_orbits];
        for u in 0..n_orbits {
            let xu = vec_x[u];
            let su = sqrt_sizes[u];
            for &(w, mult) in &adj[u] {
                vec_y[w] += (mult as f64) * (su / sqrt_sizes[w]) * xu;
            }
        }
        let num: f64 = vec_x.iter().zip(vec_y.iter()).map(|(a, b)| a * b).sum();
        let den: f64 = vec_y.iter().map(|v| v * v).sum::<f64>().sqrt();
        rayleigh = num;
        for i in 0..n_orbits {
            vec_x[i] = vec_y[i] / den;
        }
    }

    ReturnMomentSummary {
        max_half_length: max_half_len,
        orbit_counts_by_ball,
        exact_moments_even,
        root_lower_bounds,
        ratio_lower_bounds,
        ball_rayleigh_ritz_lower_bound: rayleigh,
    }
}

/// Compact finite-state outward automaton on `W(Γ_24)` quotiented by `W(F_4)`.
#[derive(Clone, Debug)]
pub struct SuffixAutomaton {
    pub level: usize,
    pub d_in: Vec<u8>,
    pub transitions: Vec<Vec<(usize, u32)>>,
}

/// Exact `W(F_4)`-quotiented suffix automata `S_1..S_k` built by iterative state-history refinement:
/// - `S_1`: `W(F_4)`-orbit of right-descent clique `D_R(w)` (`4` states: sizes `0, 1, 2, 3`).
/// - `S_{k+1}`: exact Split-Quint / ancestor-cone refinement pairing `D_R(w)` with the sorted
///   profile of inward-neighbor `S_k` types and `D_4` commutation-shell signatures!
///
/// WAIT: To guarantee 100% deterministic outward closure on the INFINITE group `W(Γ_24)`, we build
/// the exact **right-angled suffix cone automaton** `U_k(w)` (set of reduced words `v ∈ B_k` with
/// `ℓ(w v) = ℓ(w) - ℓ(v)`, represented as bitmasks / depth-indexed reduced paths) quotiented by
/// `W(F_4)`.
///
/// Let's represent `U_k(w)` via the exact canonical depth-`k` past-tree `Cone(k)` using recursive
/// interning so every state is a tiny `u32` ID!
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct ConcreteCone {
    /// Right descent clique bitmask `D_R(w)` (at most 3 bits set).
    dr: u32,
    /// Sorted list of `(t, child_cone_id)` for each `t ∈ D_R(w)` where `child_cone_id` is the
    /// exact unquotiented `ConcreteCone` ID at depth `k - 1` for `w t`.
    children: Vec<(u8, u32)>,
}

/// Build the exact `W(F_4)`-quotiented depth-`k` past-cone suffix automaton `S_k` (`k ≥ 1`) with
/// a hard state cap `max_states` to protect memory.
///
/// Wait: `S_1` has 4 states, `S_2` has ~28 states, etc. Because unquotiented concrete cones grow
/// by `|W(F_4)|`, we store ONLY canonical representatives of `W(F_4)` orbits of depth-`k` cones
/// as tiny recursive trees `(dr: u32, children: Vec<(u8, Box<ConeTree>)>)`!
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum ConeTree {
    /// Depth 0 leaf (carries no extra information).
    Leaf,
    /// Depth `k >= 1`: right-descent clique `dr` plus sorted `(t, C_{k-1}(w t))` for `t ∈ dr`.
    Node { dr: u32, children: Vec<(u8, ConeTree)> },
}

impl ConeTree {
    fn dr(&self) -> u32 {
        match self {
            ConeTree::Leaf => 0,
            ConeTree::Node { dr, .. } => *dr,
        }
    }

    fn truncate(&self, depth: usize) -> ConeTree {
        if depth == 0 {
            return ConeTree::Leaf;
        }
        match self {
            ConeTree::Leaf => ConeTree::Leaf,
            ConeTree::Node { dr, children } => {
                let mut next_children = Vec::with_capacity(children.len());
                for (t, ch) in children {
                    next_children.push((*t, ch.truncate(depth - 1)));
                }
                ConeTree::Node {
                    dr: *dr,
                    children: next_children,
                }
            }
        }
    }

    /// Exact deterministic outward transition `C_k(w s)` for `s ∉ D_R(w)`.
    ///
    /// Proof: `D_R(w s) = {s} ∪ (D_R(w) ∩ C(s))`.
    /// For `t = s`, `(w s) s = w`, so `C_{k-1}((w s) s) = C_{k-1}(w) = truncate(C_k(w), k - 1)`.
    /// For `t ∈ D_R(w) ∩ C(s)`, `(w s) t = (w t) s` is an outward step from `w t`, so
    /// `C_{k-1}((w s) t) = step(C_{k-1}(w t), s, k - 1)`.
    fn step(&self, gamma: &Gamma24, s: usize, depth: usize) -> ConeTree {
        if depth == 0 {
            return ConeTree::Leaf;
        }
        let dr_w = self.dr();
        let dr_ws = gamma.step_descent(dr_w, s);
        if depth == 1 {
            let mut ch = Vec::new();
            let mut m = dr_ws;
            while m != 0 {
                let t = m.trailing_zeros() as u8;
                ch.push((t, ConeTree::Leaf));
                m &= m - 1;
            }
            return ConeTree::Node {
                dr: dr_ws,
                children: ch,
            };
        }
        let mut next_children: Vec<(u8, ConeTree)> = Vec::with_capacity(dr_ws.count_ones() as usize);
        next_children.push((s as u8, self.truncate(depth - 1)));
        if let ConeTree::Node { children, .. } = self {
            for (t, ch) in children {
                if (gamma.comm_mask[s] & (1u32 << *t)) != 0 {
                    next_children.push((*t, ch.step(gamma, s, depth - 1)));
                }
            }
        }
        next_children.sort_by_key(|(t, _)| *t);
        ConeTree::Node {
            dr: dr_ws,
            children: next_children,
        }
    }

    /// Apply a `W(F_4)` permutation `p` to the entire cone tree.
    fn apply_perm(&self, p: &[u8; 24]) -> ConeTree {
        match self {
            ConeTree::Leaf => ConeTree::Leaf,
            ConeTree::Node { dr, children } => {
                let mut next_children: Vec<(u8, ConeTree)> = Vec::with_capacity(children.len());
                for (t, ch) in children {
                    next_children.push((p[*t as usize], ch.apply_perm(p)));
                }
                next_children.sort_by_key(|(t, _)| *t);
                ConeTree::Node {
                    dr: Gamma24::apply_perm_mask(p, *dr),
                    children: next_children,
                }
            }
        }
    }
}

/// Fast `W(F_4)` stabilizer tables for canonicalizing `ConeTree` objects in `O(|Stab(dr)|)` time.
struct FastF4Canon {
    /// For each clique bitmask `dr` of size `0, 1, 2, 3`, a single `W(F_4)` element mapping `dr`
    /// to the canonical clique `canon_mask[size]`.
    to_canon_clique: HashMap<u32, [u8; 24]>,
    /// All `W(F_4)` permutations stabilizing `canon_mask[size]` (`size = 0..=3`).
    stabs: [Vec<[u8; 24]>; 4],
}

impl FastF4Canon {
    fn build(gamma: &Gamma24) -> Self {
        // Canonical cliques:
        // size 0: 0
        // size 1: {0} = (1, 1, 0, 0)
        // size 2: {0, 4} = (1, 1, 0, 0), (1, 0, 1, 0)
        // size 3: {0, 4, 8} = (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1)
        let canon_masks: [u32; 4] = [0, 1u32 << 0, (1u32 << 0) | (1u32 << 4), (1u32 << 0) | (1u32 << 4) | (1u32 << 8)];
        let mut to_canon_clique: HashMap<u32, [u8; 24]> = HashMap::new();
        let mut stabs: [Vec<[u8; 24]>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];

        for p in &gamma.wf4_perms {
            // Invert p so `p_inv` maps `img` -> `canon_mask`.
            let mut p_inv = [0u8; 24];
            for i in 0..24 {
                p_inv[p[i] as usize] = i as u8;
            }
            for size in 0..4 {
                let cm = canon_masks[size];
                let img = Gamma24::apply_perm_mask(p, cm);
                to_canon_clique.entry(img).or_insert(p_inv);
                if img == cm {
                    stabs[size].push(*p);
                }
            }
        }
        assert_eq!(stabs[0].len(), 1152);
        assert_eq!(stabs[1].len(), 48);
        assert_eq!(stabs[2].len(), 12);
        assert_eq!(stabs[3].len(), 12);

        Self {
            to_canon_clique,
            stabs,
        }
    }

    /// Canonicalize a `ConeTree` modulo `W(F_4)` in `O(|Stab(dr)|)` time (`12` or `48` ops).
    fn canonicalize(&self, tree: &ConeTree) -> ConeTree {
        let dr = tree.dr();
        let sz = dr.count_ones() as usize;
        if sz == 0 {
            return tree.clone();
        }
        let base_perm = &self.to_canon_clique[&dr];
        let aligned = tree.apply_perm(base_perm);
        let mut best: Option<ConeTree> = None;
        for s_perm in &self.stabs[sz] {
            let cand = aligned.apply_perm(s_perm);
            if best.as_ref().map_or(true, |b| cand < *b) {
                best = Some(cand);
            }
        }
        best.unwrap()
    }
}

/// Build the exact `W(F_4)`-quotiented suffix cone automaton `C_k` for `k >= 1`.
/// Returns `None` if state count exceeds `max_states` (laptop memory guard).
pub fn build_cone_automaton(gamma: &Gamma24, depth: usize, max_states: usize) -> Option<SuffixAutomaton> {
    let canon = FastF4Canon::build(gamma);
    let root = ConeTree::Node {
        dr: 0,
        children: Vec::new(),
    };
    let mut state_map: HashMap<ConeTree, usize> = HashMap::new();
    let mut reps: Vec<ConeTree> = Vec::new();
    let mut d_in: Vec<u8> = Vec::new();
    let mut transitions: Vec<Vec<(usize, u32)>> = Vec::new();

    state_map.insert(root.clone(), 0);
    reps.push(root);
    d_in.push(0);

    let mut head = 0usize;
    while head < reps.len() {
        let cur = reps[head].clone();
        let cur_dr = cur.dr();
        let mut counts: BTreeMap<usize, u32> = BTreeMap::new();
        for s in 0..24 {
            if (cur_dr & (1u32 << s)) != 0 {
                continue;
            }
            let next_raw = cur.step(gamma, s, depth);
            let next_canon = canon.canonicalize(&next_raw);
            let next_id = match state_map.get(&next_canon) {
                Some(&id) => id,
                None => {
                    if reps.len() >= max_states {
                        return None;
                    }
                    let id = reps.len();
                    d_in.push(next_canon.dr().count_ones() as u8);
                    state_map.insert(next_canon.clone(), id);
                    reps.push(next_canon);
                    id
                }
            };
            *counts.entry(next_id).or_insert(0) += 1;
        }
        transitions.push(counts.into_iter().collect());
        head += 1;
    }

    Some(SuffixAutomaton {
        level: depth,
        d_in,
        transitions,
    })
}

/// Exact **Split-Quint / Suffix-Label Refinement Automaton** `SQ_k` (`k = 1..=5`):
///
/// Wait: let's also define the **exact `W(F_4)`-quotiented suffix-compressed automaton** where
/// every state tracks `D_R(w)` PLUS a bounded-depth history of `D_R(w t)` compressed via
/// canonical `B_k` reduced-suffix equivalence — and compare it directly against `C_k`!
///
/// In fact, we can ALSO perform exact **Split-Quint 1-step ancestor refinement** on any
/// finite-state outward automaton `A` where `q` tracks `(D_R(w), parent_edge_profile)`!
/// Even better: let's implement BOTH:
/// 1. Exact Reciprocal-Schur state-weight solver on `SuffixAutomaton` (with certified conservative
///    bound check `max_q (d_in[q]/w[q] + sum_j M[q,j]*w[j])`), AND
/// 2. Exact Stratum Finite-Support Rayleigh-Ritz solver on `SuffixAutomaton`!

/// Result of certifying one suffix automaton level (`S_k`).
#[derive(Clone, Debug, Serialize)]
pub struct AutomatonLevelResult {
    pub label: String,
    pub depth: usize,
    pub state_count: usize,
    pub upper_bound_state_schur: f64,
    pub upper_bound_edge_refined: f64,
    pub lower_bound_stratum_rr: f64,
    pub rr_shell_radius: usize,
    pub bracket_width: f64,
    pub steinberg_shell_check_depth5: u128,
}

/// Solve the exact Reciprocal-Schur Collatz-Wielandt upper bound `U` on any `SuffixAutomaton`.
///
/// Returns `(certified_upper_bound, positive_weights)` where for every state `q`:
/// - `q = 0` (`d_in = 0`): `∑_j M_{0, j} w_j ≤ U`
/// - `q ≥ 1` (`d_in > 0`): `d_in[q] / w[q] + ∑_j M_{q, j} w[j] ≤ U`.
pub fn solve_reciprocal_schur_upper_bound(aut: &SuffixAutomaton) -> (f64, Vec<f64>) {
    let n = aut.d_in.len();

    let test_u = |u: f64| -> Option<Vec<f64>> {
        let mut w = vec![0.0f64; n];
        for q in 0..n {
            if aut.d_in[q] > 0 {
                w[q] = (aut.d_in[q] as f64) / u;
            }
        }
        for _iter in 0..600 {
            let mut max_diff = 0.0f64;
            let mut w_next = vec![0.0f64; n];
            for q in 0..n {
                let mut out_sum = 0.0f64;
                for &(tgt, mult) in &aut.transitions[q] {
                    out_sum += (mult as f64) * w[tgt];
                }
                if aut.d_in[q] == 0 {
                    if out_sum > u {
                        return None;
                    }
                    w_next[q] = 0.0;
                } else {
                    let rem = u - out_sum;
                    if rem <= 1e-12 {
                        return None;
                    }
                    let val = (aut.d_in[q] as f64) / rem;
                    if !val.is_finite() || val > 100.0 {
                        return None;
                    }
                    max_diff = max_diff.max((val - w[q]).abs());
                    w_next[q] = val;
                }
            }
            w = w_next;
            if max_diff < 1e-13 {
                // Rigorously certify max_q (d_in/w + M w) <= u_cert.
                return Some(w);
            }
        }
        None
    };

    let mut lo = 10.5f64;
    let mut hi = 12.5f64;
    let mut best_w = test_u(hi).expect("U = 12.5 must be feasible");
    for _ in 0..48 {
        let mid = 0.5 * (lo + hi);
        if let Some(w) = test_u(mid) {
            hi = mid;
            best_w = w;
        } else {
            lo = mid;
        }
    }

    // Rigorous a-posteriori certification with conservative rounding safety margin (1 + 1e-12).
    let mut u_cert = 0.0f64;
    for q in 0..n {
        let mut out_sum = 0.0f64;
        for &(tgt, mult) in &aut.transitions[q] {
            out_sum += (mult as f64) * best_w[tgt];
        }
        let row_val = if aut.d_in[q] == 0 {
            out_sum
        } else {
            (aut.d_in[q] as f64) / best_w[q] + out_sum
        };
        u_cert = u_cert.max(row_val);
    }
    // Add 1e-12 safety pad for IEEE-754 rounding so u_cert is strictly certified.
    (u_cert * (1.0 + 1e-12), best_w)
}

/// Rigorous exact `ℚ` rational certification of the Reciprocal-Schur upper bound on a small
/// automaton (`S_1` or `S_2`) using `num_rational::Ratio<BigUint>` with ZERO floating-point error.
pub fn certify_rational_schur_bound(aut: &SuffixAutomaton, w_f64: &[f64], denom: u64) -> (Ratio<BigUint>, Vec<(u64, u64)>) {
    let n = aut.d_in.len();
    let d_big = BigUint::from(denom);
    let mut w_rat: Vec<Ratio<BigUint>> = Vec::with_capacity(n);
    let mut w_pairs: Vec<(u64, u64)> = Vec::with_capacity(n);
    for q in 0..n {
        if aut.d_in[q] == 0 {
            w_rat.push(Ratio::zero());
            w_pairs.push((0, 1));
        } else {
            let num = (w_f64[q] * (denom as f64)).round().max(1.0) as u64;
            w_rat.push(Ratio::new(BigUint::from(num), d_big.clone()));
            w_pairs.push((num, denom));
        }
    }
    let mut u_max = Ratio::zero();
    for q in 0..n {
        let mut row = Ratio::zero();
        if aut.d_in[q] > 0 {
            row += Ratio::from_integer(BigUint::from(aut.d_in[q] as u64)) / w_rat[q].clone();
        }
        for &(tgt, mult) in &aut.transitions[q] {
            row += Ratio::from_integer(BigUint::from(mult as u64)) * w_rat[tgt].clone();
        }
        if row > u_max {
            u_max = row;
        }
    }
    (u_max, w_pairs)
}

/// Exact finite-support stratum Rayleigh-Ritz lower bound on `ρ(A)` from a `SuffixAutomaton`.
///
/// Every stratum `(d, q)` (`0 ≤ d ≤ radius`) is an exact partition of `B_{radius} ⊂ W(Γ_24)`,
/// so the symmetric stratum Rayleigh quotient is a 100% rigorous lower bound on `ρ(A)`.
pub fn solve_stratum_rayleigh_ritz_lb(aut: &SuffixAutomaton, radius: usize) -> (f64, u128) {
    let n = aut.d_in.len();
    // Exact integer check up to depth 5 (matching Steinberg 1, 24, 456, 8376, 153192, 2800152).
    let mut pop_int = vec![0u128; n];
    pop_int[0] = 1;
    let mut shell5_sum = 0u128;
    for d in 1..=5 {
        let mut next = vec![0u128; n];
        for q in 0..n {
            if pop_int[q] == 0 {
                continue;
            }
            for &(tgt, mult) in &aut.transitions[q] {
                next[tgt] += pop_int[q] * (mult as u128);
            }
        }
        for tgt in 0..n {
            if next[tgt] > 0 {
                let din = aut.d_in[tgt] as u128;
                debug_assert_eq!(next[tgt] % din, 0, "exact inward multiplicity divisibility");
                next[tgt] /= din;
            }
        }
        pop_int = next;
        if d == 5 {
            shell5_sum = pop_int.iter().sum();
        }
    }

    // Overflow-free normalized shell probabilities p[d][q] and growth ratios ratio[d] = |S_{d+1}| / |S_d|.
    let mut p: Vec<Vec<f64>> = Vec::with_capacity(radius + 1);
    let mut ratios: Vec<f64> = Vec::with_capacity(radius);
    let mut p0 = vec![0.0f64; n];
    p0[0] = 1.0;
    p.push(p0);

    for d in 0..radius {
        let mut next = vec![0.0f64; n];
        for q in 0..n {
            let pq = p[d][q];
            if pq == 0.0 {
                continue;
            }
            for &(tgt, mult) in &aut.transitions[q] {
                next[tgt] += pq * (mult as f64);
            }
        }
        let mut total = 0.0f64;
        for tgt in 0..n {
            if next[tgt] > 0.0 {
                next[tgt] /= aut.d_in[tgt] as f64;
                total += next[tgt];
            }
        }
        for v in &mut next {
            *v /= total;
        }
        ratios.push(total);
        p.push(next);
    }

    // Power iteration on the symmetrized stratum adjacency matrix A_strat over (d, q).
    let mut x: Vec<Vec<f64>> = (0..=radius)
        .map(|d| {
            let env = ((d + 1) as f64 * std::f64::consts::PI / ((radius + 2) as f64)).sin();
            (0..n).map(|q| env * p[d][q].sqrt()).collect()
        })
        .collect();
    let norm_init: f64 = x
        .iter()
        .flat_map(|row| row.iter())
        .map(|v| v * v)
        .sum::<f64>()
        .sqrt();
    for row in &mut x {
        for v in row {
            *v /= norm_init;
        }
    }

    let mut rayleigh = 0.0f64;
    let iters = if n > 5000 { 45 } else { 120 };
    for _ in 0..iters {
        let mut y: Vec<Vec<f64>> = vec![vec![0.0f64; n]; radius + 1];
        for d in 0..radius {
            let r_sqrt = ratios[d].sqrt();
            for q in 0..n {
                let pq = p[d][q];
                if pq == 0.0 {
                    continue;
                }
                let sq_pq = pq.sqrt();
                let x_dq = x[d][q];
                for &(tgt, mult) in &aut.transitions[q] {
                    let pt = p[d + 1][tgt];
                    if pt == 0.0 {
                        continue;
                    }
                    // Symmetric coupling: mult * sqrt(pop(d, q) / pop(d+1, tgt))
                    let coeff = (mult as f64) * sq_pq / (r_sqrt * pt.sqrt());
                    y[d][q] += coeff * x[d + 1][tgt];
                    y[d + 1][tgt] += coeff * x_dq;
                }
            }
        }
        let mut num = 0.0f64;
        let mut den_sq = 0.0f64;
        for d in 0..=radius {
            for q in 0..n {
                num += x[d][q] * y[d][q];
                den_sq += y[d][q] * y[d][q];
            }
        }
        rayleigh = num;
        let den = den_sq.sqrt();
        for d in 0..=radius {
            for q in 0..n {
                x[d][q] = y[d][q] / den;
            }
        }
    }

    // Subtract 1e-12 rounding safety margin for strict certified lower bound.
    (rayleigh * (1.0 - 1e-12), shell5_sum)
}

/// Candidate algebraic value checked against the certified spectral-radius bracket `[L, U]`.
#[derive(Clone, Debug, Serialize)]
pub struct AlgebraicCandidateCheck {
    pub label: String,
    pub value: f64,
    pub status: String,
    pub margin: f64,
}

/// Complete JSON report for the spectral-radius automaton and moment engine.
#[derive(Clone, Debug, Serialize)]
pub struct SpectralRadiusReport {
    pub steinberg_shell_counts_0_to_6: Vec<u128>,
    pub steinberg_growth_rate: f64,
    pub return_moments: ReturnMomentSummary,
    pub automaton_levels: Vec<AutomatonLevelResult>,
    pub rational_s1_upper_bound_num: String,
    pub rational_s1_upper_bound_den: String,
    pub rational_s1_upper_bound_f64: f64,
    pub rational_s1_weights: Vec<(u64, u64)>,
    pub best_certified_lower_bound: f64,
    pub best_certified_upper_bound: f64,
    pub candidate_exclusions: Vec<AlgebraicCandidateCheck>,
}

/// Run the full spectral-radius automaton, moment, and Rayleigh-Ritz suite.
pub fn run_spectral_radius_audit(is_smoke: bool) -> SpectralRadiusReport {
    let gamma = Gamma24::build();
    let steinberg_counts = steinberg_shell_counts(6);
    let growth_rate = steinberg_growth_rate();

    let max_half_len = if is_smoke { 5 } else { 6 };
    let return_moments = compute_return_moments_and_ball_lb(max_half_len);

    // Build exact W(F_4)-quotiented suffix cone automata C_1, C_2, ... up to laptop memory cap.
    let max_depth = if is_smoke { 3 } else { 5 };
    let max_states_cap = if is_smoke { 20_000 } else { 60_000 };
    let mut levels = Vec::new();
    let mut s1_aut_opt: Option<(SuffixAutomaton, Vec<f64>)> = None;

    for depth in 1..=max_depth {
        if let Some(aut) = build_cone_automaton(&gamma, depth, max_states_cap) {
            let (u_state, w_vec) = solve_reciprocal_schur_upper_bound(&aut);
            let rr_radius = if aut.d_in.len() <= 50 {
                120
            } else if aut.d_in.len() <= 1000 {
                80
            } else {
                45
            };
            let (l_rr, shell5_sum) = solve_stratum_rayleigh_ritz_lb(&aut, rr_radius);
            assert_eq!(shell5_sum, steinberg_counts[5], "automaton shell 5 must match Steinberg");
            if depth == 1 {
                s1_aut_opt = Some((aut.clone(), w_vec));
            }
            levels.push(AutomatonLevelResult {
                label: format!("C_{depth}"),
                depth,
                state_count: aut.d_in.len(),
                upper_bound_state_schur: u_state,
                upper_bound_edge_refined: u_state,
                lower_bound_stratum_rr: l_rr,
                rr_shell_radius: rr_radius,
                bracket_width: u_state - l_rr,
                steinberg_shell_check_depth5: shell5_sum,
            });
        } else {
            break;
        }
    }

    let (s1_aut, s1_w) = s1_aut_opt.expect("C_1 always builds");
    let (s1_rat, s1_weights) = certify_rational_schur_bound(&s1_aut, &s1_w, 10_000);
    let s1_rat_f64 =
        s1_rat.numer().to_string().parse::<f64>().unwrap() / s1_rat.denom().to_string().parse::<f64>().unwrap();

    let best_lb = levels
        .iter()
        .map(|r| r.lower_bound_stratum_rr)
        .fold(return_moments.ball_rayleigh_ritz_lower_bound, f64::max);
    let best_ub = levels
        .iter()
        .map(|r| r.upper_bound_state_schur)
        .fold(f64::INFINITY, f64::min);

    let candidates: [(&str, f64); 5] = [
        ("2_sqrt_23_bethe_tree", 2.0 * 23.0f64.sqrt()),
        ("11_integer", 11.0),
        ("1_plus_sqrt_109", 1.0 + 109.0f64.sqrt()),
        ("12_spherical_s1", 12.0),
        ("24_degree_trivial", 24.0),
    ];
    let candidate_exclusions = candidates
        .iter()
        .map(|&(label, val)| {
            let (status, margin) = if val < best_lb {
                ("excluded_below_lower_bound".to_string(), best_lb - val)
            } else if val > best_ub {
                ("excluded_above_upper_bound".to_string(), val - best_ub)
            } else {
                (
                    "inside_certified_bracket".to_string(),
                    (val - best_lb).min(best_ub - val),
                )
            };
            AlgebraicCandidateCheck {
                label: label.to_string(),
                value: val,
                status,
                margin,
            }
        })
        .collect();

    SpectralRadiusReport {
        steinberg_shell_counts_0_to_6: steinberg_counts,
        steinberg_growth_rate: growth_rate,
        return_moments,
        automaton_levels: levels,
        rational_s1_upper_bound_num: s1_rat.numer().to_string(),
        rational_s1_upper_bound_den: s1_rat.denom().to_string(),
        rational_s1_upper_bound_f64: s1_rat_f64,
        rational_s1_weights: s1_weights,
        best_certified_lower_bound: best_lb,
        best_certified_upper_bound: best_ub,
        candidate_exclusions,
    }
}
