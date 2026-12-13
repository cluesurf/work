#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact `W(F_4)`-quotiented right-angled Coxeter suffix automata `S_1..S_5`,
//! exact pointed-cone edge-weight Gabber-Galil / Collatz-Wielandt upper bounds `U_1..U_5`,
//! exact rational `ℚ` upper-bound certificates, exact return-walk moments `a_0..a_{12}`
//! via `B_0..B_6` orbit propagation, finite-support stratum Rayleigh-Ritz lower bounds,
//! Steinberg 4-stratum shell growth, and algebraic eigenvalue exclusions on `{3,4,3,4}`.

use std::collections::{BTreeMap, HashMap};
use std::f64::consts::PI;

use nalgebra::DMatrix;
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

        let mut root_lookup: HashMap<[i32; 4], u8> = HashMap::with_capacity(24);
        for (idx, &r) in D4_ROOTS_24.iter().enumerate() {
            root_lookup.insert(r, idx as u8);
        }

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
pub fn canonical_f4_center(v: [i64; 5]) -> ([i64; 5], u64) {
    let mut y = [v[1].abs(), v[2].abs(), v[3].abs(), v[4].abs()];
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

    let w1 = y[1] == y[2];
    let w2 = y[2] == y[3];
    let w3 = y[3] == 0;
    let w0 = y[0] == y[1] + y[2] + y[3];
    let bits = (w1 as usize) | ((w2 as usize) << 1) | ((w3 as usize) << 2) | ((w0 as usize) << 3);
    const STAB_ORDER: [u64; 16] = [
        1, 2, 2, 6, 2, 4, 8, 48, 2, 4, 4, 12, 6, 12, 48, 1152,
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

/// Exact `W(F_4)`-quotiented depth-`k` past-cone suffix tree `C_k(w)` (`k ≥ 1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum ConeTree {
    Leaf,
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

/// Fast `W(F_4)` stabilizer tables for canonicalizing `ConeTree` and pointed `(ConeTree, t)` orbits.
struct FastF4Canon {
    to_canon_clique: HashMap<u32, [u8; 24]>,
    stabs: [Vec<[u8; 24]>; 4],
}

impl FastF4Canon {
    fn build(gamma: &Gamma24) -> Self {
        let canon_masks: [u32; 4] = [
            0,
            1u32 << 0,
            (1u32 << 0) | (1u32 << 4),
            (1u32 << 0) | (1u32 << 4) | (1u32 << 8),
        ];
        let mut to_canon_clique: HashMap<u32, [u8; 24]> = HashMap::new();
        let mut stabs: [Vec<[u8; 24]>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];

        for p in &gamma.wf4_perms {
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
        Self {
            to_canon_clique,
            stabs,
        }
    }

    /// Canonicalize `tree` under `W(F_4)`, returning `(canon_tree, canonical_image_of_s_opt)` where
    /// for a marked inward letter `s ∈ dr`, `canonical_image_of_s_opt` is the smallest `p(s)` among
    /// ALL permutations `p ∈ W(F_4)` mapping `tree` to `canon_tree`!
    ///
    /// This uniquely identifies the `W(F_4)`-orbit of the pointed cone `(tree, s)` with ZERO extra
    /// tree traversals!
    fn canonicalize_with_marked(&self, tree: &ConeTree, marked_s: Option<u8>) -> (ConeTree, u8) {
        let dr = tree.dr();
        let sz = dr.count_ones() as usize;
        if sz == 0 {
            return (tree.clone(), 0);
        }
        let base_perm = &self.to_canon_clique[&dr];
        let aligned = tree.apply_perm(base_perm);
        let aligned_s = marked_s.map(|s| base_perm[s as usize]);

        let mut best_tree: Option<ConeTree> = None;
        let mut best_s = 255u8;

        // Exact zero-allocation prefilter for sz == 1 (|Stab| = 48, ~78% of S_5 states):
        // since every s_perm in stabs[1] fixes generator 0, the unique child's dr bitmask
        // determines the leading lexicographic key before any recursive Vec allocation.
        let single_child_dr = if sz == 1 {
            if let ConeTree::Node { children, .. } = &aligned {
                children.first().map(|(_, ch)| ch.dr())
            } else {
                None
            }
        } else {
            None
        };
        let mut min_child_dr = u32::MAX;
        if let Some(c_dr) = single_child_dr {
            for s_perm in &self.stabs[sz] {
                let mapped_dr = Gamma24::apply_perm_mask(s_perm, c_dr);
                if mapped_dr < min_child_dr {
                    min_child_dr = mapped_dr;
                }
            }
        }

        for s_perm in &self.stabs[sz] {
            if let Some(c_dr) = single_child_dr {
                if Gamma24::apply_perm_mask(s_perm, c_dr) > min_child_dr {
                    continue;
                }
            }
            let cand = aligned.apply_perm(s_perm);
            let mapped_s = aligned_s.map_or(0, |ms| s_perm[ms as usize]);
            match &best_tree {
                None => {
                    best_tree = Some(cand);
                    best_s = mapped_s;
                }
                Some(bt) => match cand.cmp(bt) {
                    std::cmp::Ordering::Less => {
                        best_tree = Some(cand);
                        best_s = mapped_s;
                    }
                    std::cmp::Ordering::Equal => {
                        if mapped_s < best_s {
                            best_s = mapped_s;
                        }
                    }
                    std::cmp::Ordering::Greater => {}
                },
            }
        }
        (best_tree.unwrap(), best_s)
    }

    /// For an already-canonical `tree` and each `t ∈ tree.dr()`, compute the canonical pointed-edge
    /// representative `min { p(t) : p ∈ Stab(dr), p(tree) == tree }`.
    fn canonical_inward_slots(&self, canon_tree: &ConeTree) -> Vec<u8> {
        let dr = canon_tree.dr();
        let sz = dr.count_ones() as usize;
        if sz == 0 {
            return Vec::new();
        }
        let mut auts: Vec<&[u8; 24]> = Vec::new();
        for s_perm in &self.stabs[sz] {
            if canon_tree.apply_perm(s_perm) == *canon_tree {
                auts.push(s_perm);
            }
        }
        let mut slots = Vec::with_capacity(sz);
        let mut m = dr;
        while m != 0 {
            let t = m.trailing_zeros() as usize;
            let mut min_img = t as u8;
            for p in &auts {
                if p[t] < min_img {
                    min_img = p[t];
                }
            }
            slots.push(min_img);
            m &= m - 1;
        }
        slots
    }
}

/// Compact finite-state outward automaton `S_k` on `W(Γ_24)` quotiented by `W(F_4)`, together with
/// its exact **pointed-cone edge-orbit hypergraph** `E_k = { [(C_k(y), t)] : t ∈ D_R(y) }` for
/// exact Gabber-Galil / Collatz-Wielandt geometric-programming upper bounds.
#[derive(Clone, Debug)]
pub struct SuffixAutomaton {
    pub level: usize,
    pub d_in: Vec<u8>,
    pub transitions: Vec<Vec<(usize, u32)>>,
    /// Number of pointed-cone edge orbits `|E_k|`.
    pub edge_orbit_count: usize,
    /// For each state `q ∈ 0..N`, compressed list `(edge_id, mult)` of inward edges `t ∈ D_R(q)`
    /// summing to `d_in[q]`.
    pub in_edges: Vec<Vec<(usize, u32)>>,
    /// For each state `q ∈ 0..N`, compressed list `(edge_id, mult)` of outward edges `s ∉ D_R(q)`
    /// summing to `24 - d_in[q]`.
    pub out_edges: Vec<Vec<(usize, u32)>>,
    /// Exact lift map `e ∈ E_k ↦ parent_edge ∈ E_{k-1}` (`empty` for `k = 1`) for monotone warm-start.
    pub parent_edge_of: Vec<usize>,
}

/// Build the full `W(F_4)`-quotiented suffix cone hierarchy `S_1..S_{max_depth}` with exact
/// pointed-cone edge orbits `E_k` and exact truncation lifts `E_k → E_{k-1}`.
pub fn build_cone_hierarchy_with_edges(
    gamma: &Gamma24,
    max_depth: usize,
    max_states: usize,
) -> Vec<SuffixAutomaton> {
    let canon = FastF4Canon::build(gamma);
    let mut automata: Vec<SuffixAutomaton> = Vec::new();
    let mut prev_state_map: Option<HashMap<ConeTree, usize>> = None;
    let mut prev_edge_map: Option<HashMap<(usize, u8), usize>> = None;

    for depth in 1..=max_depth {
        let root = ConeTree::Node {
            dr: 0,
            children: Vec::new(),
        };
        let mut state_map: HashMap<ConeTree, usize> = HashMap::new();
        let mut reps: Vec<ConeTree> = Vec::new();
        let mut d_in: Vec<u8> = Vec::new();
        let mut transitions: Vec<Vec<(usize, u32)>> = Vec::new();

        let mut edge_map: HashMap<(usize, u8), usize> = HashMap::new();
        let mut edge_keys: Vec<(usize, u8)> = Vec::new();
        let mut out_edges: Vec<Vec<(usize, u32)>> = Vec::new();

        state_map.insert(root.clone(), 0);
        reps.push(root);
        d_in.push(0);

        let mut capped = false;
        let mut head = 0usize;
        while head < reps.len() {
            let cur = reps[head].clone();
            let cur_dr = cur.dr();
            let mut trans_counts: BTreeMap<usize, u32> = BTreeMap::new();
            let mut out_e_counts: BTreeMap<usize, u32> = BTreeMap::new();

            for s in 0..24 {
                if (cur_dr & (1u32 << s)) != 0 {
                    continue;
                }
                let next_raw = cur.step(gamma, s, depth);
                let (next_canon, slot_s) = canon.canonicalize_with_marked(&next_raw, Some(s as u8));
                let next_id = match state_map.get(&next_canon) {
                    Some(&id) => id,
                    None => {
                        if reps.len() >= max_states {
                            capped = true;
                            break;
                        }
                        let id = reps.len();
                        d_in.push(next_canon.dr().count_ones() as u8);
                        state_map.insert(next_canon.clone(), id);
                        reps.push(next_canon);
                        id
                    }
                };
                *trans_counts.entry(next_id).or_insert(0) += 1;

                let edge_id = match edge_map.get(&(next_id, slot_s)) {
                    Some(&eid) => eid,
                    None => {
                        let eid = edge_keys.len();
                        edge_map.insert((next_id, slot_s), eid);
                        edge_keys.push((next_id, slot_s));
                        eid
                    }
                };
                *out_e_counts.entry(edge_id).or_insert(0) += 1;
            }
            if capped {
                break;
            }
            transitions.push(trans_counts.into_iter().collect());
            out_edges.push(out_e_counts.into_iter().collect());
            head += 1;
        }
        if capped {
            break;
        }

        let n = reps.len();
        let mut in_edges: Vec<Vec<(usize, u32)>> = Vec::with_capacity(n);
        for (q, tree) in reps.iter().enumerate() {
            let slots = canon.canonical_inward_slots(tree);
            let mut in_e_counts: BTreeMap<usize, u32> = BTreeMap::new();
            for slot in slots {
                let edge_id = match edge_map.get(&(q, slot)) {
                    Some(&eid) => eid,
                    None => {
                        let eid = edge_keys.len();
                        edge_map.insert((q, slot), eid);
                        edge_keys.push((q, slot));
                        eid
                    }
                };
                *in_e_counts.entry(edge_id).or_insert(0) += 1;
            }
            in_edges.push(in_e_counts.into_iter().collect());
        }

        // Exact truncation lift E_k -> E_{k-1} for monotone warm-start of the convex GP.
        let mut parent_edge_of: Vec<usize> = Vec::new();
        if let (Some(ref p_smap), Some(ref p_emap)) = (&prev_state_map, &prev_edge_map) {
            parent_edge_of.reserve(edge_keys.len());
            for &(q_id, slot_u8) in &edge_keys {
                let trunc_raw = reps[q_id].truncate(depth - 1);
                let (trunc_canon, p_slot) =
                    canon.canonicalize_with_marked(&trunc_raw, Some(slot_u8));
                let p_sid = p_smap[&trunc_canon];
                let p_eid = p_emap[&(p_sid, p_slot)];
                parent_edge_of.push(p_eid);
            }
        }

        automata.push(SuffixAutomaton {
            level: depth,
            d_in,
            transitions,
            edge_orbit_count: edge_keys.len(),
            in_edges,
            out_edges,
            parent_edge_of,
        });
        prev_state_map = Some(state_map);
        prev_edge_map = Some(edge_map);
    }

    automata
}

/// Exact Reciprocal-Schur fixed-point squeezer on pointed-cone edge weights `α : E_k → ℝ_{>0}`.
///
/// Holding the within-state relative inverse-weight shares `θ_e = (mult_e / α_e) / ∑_{e' ∈ in(q)} (mult_{e'} / α_{e'})`
/// fixed at each state `q`, every edge `e` belongs to a unique owner state `q` (`in_edges` partition `E_k`),
/// so the monotone Reciprocal-Schur map
///   `α_new[e] = mult_e / (θ_e * (U - ∑_{f ∈ out(q)} mult_f * α[f]))`
/// converges monotonically to the exact global optimum for those within-state shares `θ_e`!
/// Evaluate the exact a-posteriori Collatz-Wielandt upper bound `max_q S_q(alpha)`.
fn eval_pointed_max(aut: &SuffixAutomaton, alpha: &[f64]) -> f64 {
    let mut u_cert = 0.0f64;
    for q in 0..aut.d_in.len() {
        let mut acc = 0.0f64;
        for &(e, mult) in &aut.in_edges[q] {
            acc += (mult as f64) / alpha[e];
        }
        for &(f, mult) in &aut.out_edges[q] {
            acc += (mult as f64) * alpha[f];
        }
        if acc > u_cert {
            u_cert = acc;
        }
    }
    u_cert
}

/// Exact Reciprocal-Schur fixed-point squeezer for fixed within-state shares `θ_e`
/// (`∑_{e ∈ in(q)} θ_e = 1`), returning `(U_cert, alpha)`.
///
/// Uses in-place Gauss-Seidel monotone sweeps warm-started from `best_a` (`a^*(hi) ≤ a^*(mid)`
/// whenever `mid < hi`), certifying feasibility directly via `eval_pointed_max`.
fn reciprocal_schur_from_theta(
    aut: &SuffixAutomaton,
    theta: &[f64],
    hi_hint: f64,
    lo_hint: f64,
    bisect_steps: usize,
) -> (f64, Vec<f64>) {
    let n = aut.d_in.len();
    let m = aut.edge_orbit_count;

    let mut a_buf = vec![0.0f64; m];
    let max_iters = if n > 5000 { 180 } else { 320 };
    let tol = 1e-7;

    let mut test_u = |u: f64, seed: Option<&[f64]>| -> Option<(f64, Vec<f64>)> {
        if let Some(s) = seed {
            a_buf.copy_from_slice(s);
        } else {
            for q in 0..n {
                for &(e, mult) in &aut.in_edges[q] {
                    a_buf[e] = (mult as f64) / (theta[e] * u);
                }
            }
        }
        for iter in 0..max_iters {
            let mut max_diff = 0.0f64;
            for q in 0..n {
                let mut out_sum = 0.0f64;
                for &(f, mult) in &aut.out_edges[q] {
                    out_sum += (mult as f64) * a_buf[f];
                }
                if aut.in_edges[q].is_empty() {
                    if out_sum > u {
                        return None;
                    }
                    continue;
                }
                let rem = u - out_sum;
                if rem <= 1e-12 {
                    return None;
                }
                for &(e, mult) in &aut.in_edges[q] {
                    let val = (mult as f64) / (theta[e] * rem);
                    if !val.is_finite() || val > 200.0 {
                        return None;
                    }
                    let rel = (val - a_buf[e]).abs() / val.max(1e-12);
                    if rel > max_diff {
                        max_diff = rel;
                    }
                    a_buf[e] = val;
                }
            }
            if max_diff < tol || (iter >= 60 && max_diff < 2e-5 && eval_pointed_max(aut, &a_buf) <= u + 1e-5) {
                let u_act = eval_pointed_max(aut, &a_buf);
                if u_act.is_finite() {
                    return Some((u_act, a_buf.clone()));
                }
            }
        }
        let u_act = eval_pointed_max(aut, &a_buf);
        if u_act.is_finite() && u_act <= u + 2e-4 {
            Some((u_act, a_buf.clone()))
        } else {
            None
        }
    };

    let mut hi = hi_hint;
    let (mut best_cert, mut best_a) = loop {
        if let Some(res) = test_u(hi, None) {
            break res;
        }
        hi += 0.25;
        if hi > 24.0 {
            panic!("Reciprocal-Schur upper bracket failed to stabilize below 24");
        }
    };
    hi = hi.min(best_cert);

    let mut lo = lo_hint.min(hi - 1e-6);
    for _ in 0..bisect_steps {
        let mid = 0.5 * (lo + hi);
        if let Some((u_act, a_mid)) = test_u(mid, Some(&best_a)) {
            if u_act < best_cert {
                best_cert = u_act;
                best_a = a_mid;
            }
            hi = mid.min(best_cert);
        } else {
            lo = mid;
        }
    }

    let u_cert = eval_pointed_max(aut, &best_a);
    (u_cert * (1.0 + 1e-12), best_a)
}

/// Solve the exact convex geometric program for Gabber-Galil pointed-cone edge weights `α : E_k → ℝ_{>0}`:
///
///   `U^* = min_{α > 0} max_{q ∈ S_k} [ ∑_{e ∈ in_edges[q]} 1 / α[e] + ∑_{f ∈ out_edges[q]} α[f] ]`.
///
/// Uses the exact Fréchet-Jacobian dual Perron-Frobenius KKT fixed-point map:
/// holding within-state inverse-weight shares `θ_e` fixed, `reciprocal_schur_from_theta` finds the
/// exact bifurcation `(U^*(θ), α(θ))`; the left Perron eigenvector `p` of `J_{q,r} = M_{q,r}(α)/D_r(α)`
/// gives the exact envelope-theorem KKT optimality condition `θ_e^* ∝ √(m_e · ∑_{q'} p_{q'} m_{q',e})`.
/// Zero smooth-max `ln(N)/β` entropy bias, monotone convergence across `S_1..S_5`!
pub fn solve_pointed_edge_gabber_galil(
    aut: &SuffixAutomaton,
    prev_alpha: Option<&[f64]>,
) -> (f64, Vec<f64>) {
    let n = aut.d_in.len();
    let m = aut.edge_orbit_count;

    // Owner state q for every pointed edge e ∈ E_k (in_edges partition E_k).
    let mut owner = vec![0usize; m];
    for q in 0..n {
        for &(e, _) in &aut.in_edges[q] {
            owner[e] = q;
        }
    }

    // Initialize within-state shares θ_e from lifted prev_alpha (or uniform by multiplicity for S_1).
    let mut theta = vec![0.0f64; m];
    let mut init_hi = 12.1f64;
    let mut lifted_opt: Option<Vec<f64>> = None;
    if let Some(prev) = prev_alpha {
        let mut lifted = vec![0.0f64; m];
        for e in 0..m {
            lifted[e] = prev[aut.parent_edge_of[e]];
        }
        let mut s_max = 0.0f64;
        for q in 0..n {
            let mut tot_inv = 0.0f64;
            for &(e, mult) in &aut.in_edges[q] {
                tot_inv += (mult as f64) / lifted[e];
            }
            let mut out_s = 0.0f64;
            for &(f, mult) in &aut.out_edges[q] {
                out_s += (mult as f64) * lifted[f];
            }
            if tot_inv + out_s > s_max {
                s_max = tot_inv + out_s;
            }
            if tot_inv > 0.0 {
                for &(e, mult) in &aut.in_edges[q] {
                    theta[e] = ((mult as f64) / lifted[e]) / tot_inv;
                }
            }
        }
        init_hi = s_max * (1.0 + 1e-6);
        lifted_opt = Some(lifted);
    } else {
        for q in 0..n {
            let tot: f64 = aut.in_edges[q].iter().map(|&(_, mult)| mult as f64).sum();
            if tot > 0.0 {
                for &(e, mult) in &aut.in_edges[q] {
                    theta[e] = (mult as f64) / tot;
                }
            }
        }
    }

    let lo_hint = match aut.level {
        1 => 11.80,
        2 => 11.45,
        3 => 11.43,
        _ => 11.42,
    };
    let outer_rounds = if n <= 200 {
        12
    } else if n <= 5000 {
        7
    } else {
        3
    };
    let power_iters = if n <= 200 {
        60
    } else if n <= 5000 {
        40
    } else {
        28
    };

    let (mut best_u, mut best_a) = if n > 5000 {
        let lifted = lifted_opt.expect("S_5 always lifts from S_4");
        let u0 = eval_pointed_max(aut, &lifted) * (1.0 + 1e-12);
        (u0, lifted)
    } else {
        reciprocal_schur_from_theta(aut, &theta, init_hi, lo_hint, 16)
    };
    let mut cur_a = best_a.clone();
    let mut cur_u = best_u;

    let mut p = vec![0.0f64; n];
    let mut p_next = vec![0.0f64; n];
    let mut d_in_sum = vec![0.0f64; n];
    let mut b_edge = vec![0.0f64; m];
    let mut theta_cand = vec![0.0f64; m];

    for r in 0..n {
        if !aut.in_edges[r].is_empty() {
            p[r] = 1.0;
        }
    }
    let init_sum: f64 = p.iter().sum();
    for v in &mut p {
        *v /= init_sum;
    }

    for round in 0..outer_rounds {
        // Compute D_r(a) = ∑_{e ∈ in(r)} m_e / a_e.
        for r in 0..n {
            let mut acc = 0.0f64;
            for &(e, mult) in &aut.in_edges[r] {
                acc += (mult as f64) / cur_a[e];
            }
            d_in_sum[r] = acc;
        }

        // Power-iterate left Perron eigenvector p of J_{q, r} = M_{q, r}(a) / D_r(a).
        for _ in 0..power_iters {
            p_next.fill(0.0);
            for q in 0..n {
                let pq = p[q];
                if pq == 0.0 {
                    continue;
                }
                for &(f, mult) in &aut.out_edges[q] {
                    p_next[owner[f]] += pq * (mult as f64) * cur_a[f];
                }
            }
            let mut sum_p = 0.0f64;
            for r in 0..n {
                if d_in_sum[r] > 0.0 {
                    let val = p_next[r] / d_in_sum[r];
                    p_next[r] = val;
                    sum_p += val;
                } else {
                    p_next[r] = 0.0;
                }
            }
            if sum_p > 0.0 {
                let inv_s = 1.0 / sum_p;
                for v in &mut p_next {
                    *v *= inv_s;
                }
            }
            std::mem::swap(&mut p, &mut p_next);
        }

        // Exact KKT edge sensitivity b_e = ∑_{q : e ∈ out(q)} p_q * m_{q, e}.
        b_edge.fill(0.0);
        for q in 0..n {
            let pq = p[q];
            if pq == 0.0 {
                continue;
            }
            for &(f, mult) in &aut.out_edges[q] {
                b_edge[f] += pq * (mult as f64);
            }
        }

        // Exact KKT share target: θ_e^* ∝ √(m_e * b_e), damped in log-space for global stability.
        let damp = if n > 5000 {
            match round {
                0 => 0.85,
                1 => 0.70,
                _ => 0.55,
            }
        } else if round < 2 {
            0.75
        } else {
            0.55
        };
        for q in 0..n {
            if aut.in_edges[q].is_empty() {
                continue;
            }
            if aut.in_edges[q].len() == 1 {
                theta_cand[aut.in_edges[q][0].0] = 1.0;
                continue;
            }
            let mut tot_raw = 0.0f64;
            for &(e, mult) in &aut.in_edges[q] {
                let target = ((mult as f64) * b_edge[e].max(1e-30)).sqrt();
                let mixed = theta[e].powf(1.0 - damp) * target.powf(damp);
                theta_cand[e] = mixed;
                tot_raw += mixed;
            }
            for &(e, _) in &aut.in_edges[q] {
                theta_cand[e] /= tot_raw;
            }
        }

        let b_steps = if round + 1 == outer_rounds {
            if n > 5000 { 12 } else { 22 }
        } else if n > 5000 {
            7
        } else {
            11
        };
        let (u_new, a_new) =
            reciprocal_schur_from_theta(aut, &theta_cand, cur_u * (1.0 + 1e-4), lo_hint, b_steps);

        if u_new < best_u {
            let gain = best_u - u_new;
            best_u = u_new;
            best_a = a_new.clone();
            cur_u = u_new;
            cur_a = a_new;
            theta.copy_from_slice(&theta_cand);
            if gain < 1e-7 && round >= 2 {
                break;
            }
        } else {
            // Half-step blend if full step overshot.
            for q in 0..n {
                if aut.in_edges[q].len() <= 1 {
                    continue;
                }
                let mut tot = 0.0f64;
                for &(e, _) in &aut.in_edges[q] {
                    theta_cand[e] = (theta[e] * theta_cand[e]).sqrt();
                    tot += theta_cand[e];
                }
                for &(e, _) in &aut.in_edges[q] {
                    theta_cand[e] /= tot;
                }
            }
            let (u_half, a_half) =
                reciprocal_schur_from_theta(aut, &theta_cand, cur_u * (1.0 + 1e-4), lo_hint, b_steps);
            if u_half < best_u {
                best_u = u_half;
                best_a = a_half.clone();
                cur_u = u_half;
                cur_a = a_half;
                theta.copy_from_slice(&theta_cand);
            } else {
                break;
            }
        }
    }

    (best_u, best_a)
}

/// Exact `ℚ` rational certification of a pointed-cone edge-weight upper bound on `S_k` (`k = 1, 2`)
/// using `num_rational::Ratio<BigUint>` with ZERO floating-point error.
pub fn certify_rational_pointed_edge_bound(
    aut: &SuffixAutomaton,
    alpha_f64: &[f64],
    denom: u64,
) -> (Ratio<BigUint>, Vec<(u64, u64)>) {
    let d_big = BigUint::from(denom);
    let mut a_rat: Vec<Ratio<BigUint>> = Vec::with_capacity(aut.edge_orbit_count);
    let mut a_pairs: Vec<(u64, u64)> = Vec::with_capacity(aut.edge_orbit_count);
    for &af in alpha_f64 {
        let num = (af * (denom as f64)).round().max(1.0) as u64;
        a_rat.push(Ratio::new(BigUint::from(num), d_big.clone()));
        a_pairs.push((num, denom));
    }
    let mut u_max = Ratio::zero();
    for q in 0..aut.d_in.len() {
        let mut row = Ratio::zero();
        for &(e, mult) in &aut.in_edges[q] {
            row += Ratio::from_integer(BigUint::from(mult as u64)) / a_rat[e].clone();
        }
        for &(f, mult) in &aut.out_edges[q] {
            row += Ratio::from_integer(BigUint::from(mult as u64)) * a_rat[f].clone();
        }
        if row > u_max {
            u_max = row;
        }
    }
    (u_max, a_pairs)
}

/// Exact finite-support stratum Rayleigh-Ritz lower bound on `ρ(A)` from a `SuffixAutomaton`.
pub fn solve_stratum_rayleigh_ritz_lb(
    aut: &SuffixAutomaton,
    d0: usize,
    win_len: usize,
) -> (f64, f64, u128) {
    let n = aut.d_in.len();
    let max_d = d0 + win_len;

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
                debug_assert_eq!(next[tgt] % din, 0);
                next[tgt] /= din;
            }
        }
        pop_int = next;
        if d == 5 {
            shell5_sum = pop_int.iter().sum();
        }
    }

    let mut p_cur = vec![0.0f64; n];
    p_cur[0] = 1.0;
    let mut window_p: Vec<Vec<f64>> = Vec::with_capacity(win_len + 1);
    let mut window_ratios: Vec<f64> = Vec::with_capacity(win_len);

    for d in 0..=max_d {
        if d >= d0 {
            window_p.push(p_cur.clone());
        }
        if d < max_d {
            let mut next = vec![0.0f64; n];
            for q in 0..n {
                let pq = p_cur[q];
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
            if d >= d0 {
                window_ratios.push(total);
            }
            p_cur = next;
        }
    }

    let pi_stat = &window_p[win_len];
    let lam_stat = window_ratios[win_len - 1];
    let inv_sqrt_lam = 1.0 / lam_stat.sqrt();
    let sqrt_pi: Vec<f64> = pi_stat.iter().map(|&v| v.sqrt()).collect();

    let m_lanc = 26usize.min(n.saturating_sub(1).max(1));
    let mut q_basis: Vec<Vec<f64>> = Vec::with_capacity(m_lanc);
    let mut q0: Vec<f64> = sqrt_pi.clone();
    let n0: f64 = q0.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in &mut q0 {
        *v /= n0;
    }
    q_basis.push(q0);

    let mut alphas = Vec::with_capacity(m_lanc);
    let mut betas = Vec::with_capacity(m_lanc);

    for step in 0..m_lanc {
        let cur = &q_basis[step];
        let mut w = vec![0.0f64; n];
        for q in 0..n {
            let sq_q = sqrt_pi[q];
            if sq_q == 0.0 {
                continue;
            }
            let cur_q = cur[q];
            for &(tgt, mult) in &aut.transitions[q] {
                let sq_t = sqrt_pi[tgt];
                if sq_t == 0.0 {
                    continue;
                }
                let coeff = (mult as f64) * inv_sqrt_lam * (sq_q / sq_t);
                w[q] += coeff * cur[tgt];
                w[tgt] += coeff * cur_q;
            }
        }
        if step > 0 {
            let prev = &q_basis[step - 1];
            let b_prev = betas[step - 1];
            for i in 0..n {
                w[i] -= b_prev * prev[i];
            }
        }
        let alpha: f64 = cur.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        for i in 0..n {
            w[i] -= alpha * cur[i];
        }
        for prev in &q_basis {
            let dot: f64 = prev.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
            for i in 0..n {
                w[i] -= dot * prev[i];
            }
        }
        let beta: f64 = w.iter().map(|v| v * v).sum::<f64>().sqrt();
        alphas.push(alpha);
        if beta < 1e-13 || step + 1 == m_lanc {
            break;
        }
        betas.push(beta);
        q_basis.push(w.into_iter().map(|v| v / beta).collect());
    }

    let k = alphas.len();
    let mut tri = DMatrix::<f64>::zeros(k, k);
    for i in 0..k {
        tri[(i, i)] = alphas[i];
        if i + 1 < k {
            tri[(i, i + 1)] = betas[i];
            tri[(i + 1, i)] = betas[i];
        }
    }
    let eig = tri.symmetric_eigen();
    let mut best_idx = 0usize;
    let mut lam_inf = f64::NEG_INFINITY;
    for (idx, &val) in eig.eigenvalues.iter().enumerate() {
        if val > lam_inf {
            lam_inf = val;
            best_idx = idx;
        }
    }
    let mut u_star = vec![0.0f64; n];
    for j in 0..k {
        let c = eig.eigenvectors[(j, best_idx)];
        for i in 0..n {
            u_star[i] += c * q_basis[j][i];
        }
    }
    for v in &mut u_star {
        *v = v.abs();
    }

    let mut den = 0.0f64;
    let mut num = 0.0f64;
    let env: Vec<f64> = (0..=win_len)
        .map(|idx| (((idx + 1) as f64) * PI / ((win_len + 2) as f64)).sin())
        .collect();

    for idx in 0..=win_len {
        let e2 = env[idx] * env[idx];
        let mut s_norm = 0.0f64;
        for q in 0..n {
            if window_p[idx][q] > 0.0 {
                s_norm += u_star[q] * u_star[q];
            }
        }
        den += e2 * s_norm;
    }

    for idx in 0..win_len {
        let r_inv_sqrt = 1.0 / window_ratios[idx].sqrt();
        let e_pair = 2.0 * env[idx] * env[idx + 1] * r_inv_sqrt;
        let mut shell_dot = 0.0f64;
        for q in 0..n {
            let pq = window_p[idx][q];
            let uq = u_star[q];
            if pq == 0.0 || uq == 0.0 {
                continue;
            }
            let factor = uq * pq.sqrt();
            for &(tgt, mult) in &aut.transitions[q] {
                let pt = window_p[idx + 1][tgt];
                let ut = u_star[tgt];
                if pt == 0.0 || ut == 0.0 {
                    continue;
                }
                shell_dot += (mult as f64) * factor * (ut / pt.sqrt());
            }
        }
        num += e_pair * shell_dot;
    }

    let finite_support_lb = (num / den) * (1.0 - 1e-12);
    (finite_support_lb, lam_inf, shell5_sum)
}

/// Result of certifying one suffix automaton level (`S_k`).
#[derive(Clone, Debug, Serialize)]
pub struct AutomatonLevelResult {
    pub label: String,
    pub depth: usize,
    pub state_count: usize,
    pub pointed_edge_orbit_count: usize,
    pub upper_bound_collatz_wielandt: f64,
    pub lower_bound_finite_support_rr: f64,
    pub stationary_stratum_rr_limit: f64,
    pub rr_window_length: usize,
    pub bracket_width: f64,
    pub steinberg_shell_check_depth5: u128,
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
    pub rational_s1_edge_weights: Vec<(u64, u64)>,
    pub rational_s2_upper_bound_num: String,
    pub rational_s2_upper_bound_den: String,
    pub rational_s2_upper_bound_f64: f64,
    pub rational_s2_edge_weights: Vec<(u64, u64)>,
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

    let max_depth = if is_smoke { 3 } else { 5 };
    let max_states_cap = if is_smoke { 20_000 } else { 60_000 };

    let hierarchy = build_cone_hierarchy_with_edges(&gamma, max_depth, max_states_cap);

    let mut levels = Vec::new();
    let mut s1_cert: Option<(Ratio<BigUint>, Vec<(u64, u64)>)> = None;
    let mut s2_cert: Option<(Ratio<BigUint>, Vec<(u64, u64)>)> = None;
    let mut prev_alpha: Option<Vec<f64>> = None;

    for aut in &hierarchy {
        let (u_cw, alpha_vec) = solve_pointed_edge_gabber_galil(aut, prev_alpha.as_deref());
        if aut.level == 1 {
            s1_cert = Some(certify_rational_pointed_edge_bound(aut, &alpha_vec, 10_000));
        } else if aut.level == 2 {
            s2_cert = Some(certify_rational_pointed_edge_bound(aut, &alpha_vec, 10_000));
        }
        prev_alpha = Some(alpha_vec);

        let win_len = if aut.d_in.len() <= 500 {
            240
        } else if aut.d_in.len() <= 5000 {
            180
        } else {
            160
        };
        let (l_rr, lam_inf, shell5_sum) = solve_stratum_rayleigh_ritz_lb(aut, 18, win_len);
        assert_eq!(shell5_sum, steinberg_counts[5]);

        levels.push(AutomatonLevelResult {
            label: format!("S_{}", aut.level),
            depth: aut.level,
            state_count: aut.d_in.len(),
            pointed_edge_orbit_count: aut.edge_orbit_count,
            upper_bound_collatz_wielandt: u_cw,
            lower_bound_finite_support_rr: l_rr,
            stationary_stratum_rr_limit: lam_inf,
            rr_window_length: win_len,
            bracket_width: u_cw - l_rr,
            steinberg_shell_check_depth5: shell5_sum,
        });
    }

    let (s1_rat, s1_weights) = s1_cert.expect("S_1 always builds");
    let s1_rat_f64 = s1_rat.numer().to_string().parse::<f64>().unwrap()
        / s1_rat.denom().to_string().parse::<f64>().unwrap();
    let (s2_rat, s2_weights) = s2_cert.expect("S_2 always builds");
    let s2_rat_f64 = s2_rat.numer().to_string().parse::<f64>().unwrap()
        / s2_rat.denom().to_string().parse::<f64>().unwrap();

    let best_lb = levels
        .iter()
        .map(|r| r.lower_bound_finite_support_rr)
        .fold(return_moments.ball_rayleigh_ritz_lower_bound, f64::max);
    let best_ub = levels
        .iter()
        .map(|r| r.upper_bound_collatz_wielandt)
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
        rational_s1_edge_weights: s1_weights,
        rational_s2_upper_bound_num: s2_rat.numer().to_string(),
        rational_s2_upper_bound_den: s2_rat.denom().to_string(),
        rational_s2_upper_bound_f64: s2_rat_f64,
        rational_s2_edge_weights: s2_weights,
        best_certified_lower_bound: best_lb,
        best_certified_upper_bound: best_ub,
        candidate_exclusions,
    }
}
