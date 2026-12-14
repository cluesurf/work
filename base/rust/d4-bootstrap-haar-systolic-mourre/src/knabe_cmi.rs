//! Higher-dimensional (`2D` `A_2`, `3D` `D_3`, `4D` `D_4` vs hypercubic `Z^2, Z^3, Z^4`)
//! overlapping-ball Knabe spectral-gap thresholds (unweighted and radially weighted) and
//! exact 4D `D_4` vs `Z^4` ball surface-to-volume isoperimetry for CMI locality decay.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Pt4 = [i32; 4];

fn add_pt(a: Pt4, b: Pt4) -> Pt4 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn sub_pt(a: Pt4, b: Pt4) -> Pt4 {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3]]
}

fn format_big_rat(r: &BigRational) -> String {
    if r.denom().is_one() {
        format!("{}", r.numer())
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

fn big_rat_to_f64(r: &BigRational) -> f64 {
    r.to_f64().unwrap_or(0.0)
}

/// Returns nearest-neighbor step vectors embedded in `Z^4` for each vertex-transitive lattice.
pub fn lattice_steps(name: &str) -> (usize, Vec<Pt4>) {
    match name {
        "Z2" => (
            2,
            vec![[1, 0, 0, 0], [-1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 0, 0]],
        ),
        "A2" => (
            2,
            vec![
                [1, 0, 0, 0],
                [-1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, -1, 0, 0],
                [1, -1, 0, 0],
                [-1, 1, 0, 0],
            ],
        ),
        "Z3" => (
            3,
            vec![
                [1, 0, 0, 0],
                [-1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, -1, 0, 0],
                [0, 0, 1, 0],
                [0, 0, -1, 0],
            ],
        ),
        "D3" => {
            let mut steps = Vec::with_capacity(12);
            for i in 0..3 {
                for j in (i + 1)..3 {
                    for &si in &[-1, 1] {
                        for &sj in &[-1, 1] {
                            let mut v = [0i32; 4];
                            v[i] = si;
                            v[j] = sj;
                            steps.push(v);
                        }
                    }
                }
            }
            (3, steps)
        }
        "Z4" => (
            4,
            vec![
                [1, 0, 0, 0],
                [-1, 0, 0, 0],
                [0, 1, 0, 0],
                [0, -1, 0, 0],
                [0, 0, 1, 0],
                [0, 0, -1, 0],
                [0, 0, 0, 1],
                [0, 0, 0, -1],
            ],
        ),
        "D4" => {
            let mut steps = Vec::with_capacity(24);
            for i in 0..4 {
                for j in (i + 1)..4 {
                    for &si in &[-1, 1] {
                        for &sj in &[-1, 1] {
                            let mut v = [0i32; 4];
                            v[i] = si;
                            v[j] = sj;
                            steps.push(v);
                        }
                    }
                }
            }
            (4, steps)
        }
        _ => panic!("unknown lattice {name}"),
    }
}

/// Exact BFS distance map from origin `[0, 0, 0, 0]` up to graph radius `max_radius`.
pub fn bfs_distances(steps: &[Pt4], max_radius: usize) -> BTreeMap<Pt4, usize> {
    let origin = [0, 0, 0, 0];
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(origin, 0usize);
    queue.push_back(origin);
    while let Some(u) = queue.pop_front() {
        let du = dist[&u];
        if du == max_radius {
            continue;
        }
        for &s in steps {
            let v = add_pt(u, s);
            if !dist.contains_key(&v) {
                dist.insert(v, du + 1);
                queue.push_back(v);
            }
        }
    }
    dist
}

#[derive(Debug, Clone, Serialize)]
pub struct RadiusThresholdRow {
    pub radius: usize,
    pub ball_volume: usize,
    pub shell_size: usize,
    pub surface_to_volume_ratio: f64,
    pub c_ov: usize,
    pub c_adj: usize,
    pub max_nonadjacent_overlap: usize,
    pub dominance_certified: bool,
    pub gamma_crit_unweighted_rational: String,
    pub gamma_crit_unweighted: f64,
    pub linear_weight_c_ov: u64,
    pub linear_weight_c_adj: u64,
    pub linear_weight_max_nonadj: u64,
    pub linear_weight_dominance_certified: bool,
    pub gamma_crit_linear_rational: String,
    pub gamma_crit_linear: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LatticeKnabeSummary {
    pub lattice: String,
    pub dimension: usize,
    pub coordination_z: usize,
    pub triangles_per_edge_t2: usize,
    pub star_gamma_crit_rational: String,
    pub star_gamma_crit: f64,
    pub radii: Vec<RadiusThresholdRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ShellIsoperimetryRow {
    pub radius: usize,
    pub d4_ball_volume: usize,
    pub d4_shell_size: usize,
    pub d4_ehrhart_formula_matches: bool,
    pub d4_surface_to_volume: f64,
    pub z4_ball_volume: usize,
    pub z4_shell_size: usize,
    pub z4_ehrhart_formula_matches: bool,
    pub z4_surface_to_volume: f64,
    pub cmi_boundary_factor_xi2_d4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct KnabeCmiReport {
    pub lattices: Vec<LatticeKnabeSummary>,
    pub d4_vs_z4_isoperimetry: Vec<ShellIsoperimetryRow>,
}

/// Evaluates exact unweighted and linear-cone weighted radius-`n` ball Knabe thresholds
/// on `G` by computing exact autocorrelation `A(y) = sum_c w(dist(c, 0)) w(dist(c, y))`.
fn audit_lattice(name: &str, max_radius: usize) -> LatticeKnabeSummary {
    let (dim, steps) = lattice_steps(name);
    let step_set: BTreeSet<Pt4> = steps.iter().copied().collect();
    let z = steps.len();

    // Count triangles per edge t_2 = |N(0) intersect N(r_0)| for canonical first step r_0.
    let r0 = steps[0];
    let t2 = steps
        .iter()
        .filter(|&&s| step_set.contains(&sub_pt(s, r0)))
        .count();
    // Verify edge transitivity of t_2 across every step.
    for &r in &steps {
        let t_r = steps
            .iter()
            .filter(|&&s| step_set.contains(&sub_pt(s, r)))
            .count();
        assert_eq!(t_r, t2, "t_2 must be identical on every edge of {name}");
    }

    let dist_map = bfs_distances(&steps, max_radius);
    let mut radii = Vec::with_capacity(max_radius);

    for radius in 1..=max_radius {
        let ball: Vec<(Pt4, usize)> = dist_map
            .iter()
            .filter(|&(_, &d)| d <= radius)
            .map(|(&p, &d)| (p, d))
            .collect();
        let ball_vol = ball.len();
        let shell_sz = ball.iter().filter(|&&(_, d)| d == radius).count();

        // Unweighted autocorrelation: A_unw(y) = |B_0(r) intersect B_y(r)| = #{(u, v) in B^2 : u - v = y}.
        // Linear cone weight: w(d) = (radius + 1 - d) for d <= radius.
        // Normalized diagonal weight sum S_1 = sum_{u in B} w(u), quadratic autocorrelation
        // W(y) = sum_{u, v in B : u - v = y} w(u) w(v), so for H_c^(w) = sum_x w(dist(c, x)) P_x,
        // sum_c (H_c^(w))^2 = W(0) H + sum_{y != 0} W(y) sum_x P_x P_{x + y}.
        // Actually wait: with weighted H_c^(w), sum_c H_c^(w) = S_1 H, where S_1 = sum_u w(u),
        // and sum_c (H_c^(w))^2 = W(0) H + sum_{y != 0} W(y) sum_x P_x P_{x+y} (using P_x^2 = P_x).
        // Under dominance W(y) <= W(r0) for all non-adjacent y != 0 (dist(0, y) >= 2):
        //   W(r0) H^2 - sum_c (H_c^(w))^2
        //     = (W(r0) - W(0)) H + sum_{dist(0,y) >= 2} (W(r0) - W(y)) sum_x P_x P_{x+y}
        //     >= (W(r0) - W(0)) H.
        // Substituting sum_c (H_c^(w))^2 >= gamma_w sum_c H_c^(w) = gamma_w S_1 H:
        //   W(r0) H^2 >= (S_1 gamma_w - (W(0) - W(r0))) H,
        // so gamma_crit^(w) = (W(0) - W(r0)) / S_1!
        // Note: when w === 1, S_1 = W(0) = |B|, W(r0) = c_adj, recovering 1 - c_adj / c_ov!
        let mut unw_auto: BTreeMap<Pt4, usize> = BTreeMap::new();
        let mut lin_auto: BTreeMap<Pt4, u64> = BTreeMap::new();
        let mut s1_lin: u64 = 0;

        for &(u, du) in &ball {
            let wu = (radius + 1 - du) as u64;
            s1_lin += wu;
            for &(v, dv) in &ball {
                let wv = (radius + 1 - dv) as u64;
                let diff = sub_pt(u, v);
                *unw_auto.entry(diff).or_insert(0) += 1;
                *lin_auto.entry(diff).or_insert(0) += wu * wv;
            }
        }

        let origin = [0, 0, 0, 0];
        let c_ov = unw_auto[&origin];
        assert_eq!(c_ov, ball_vol);
        let c_adj = unw_auto[&r0];
        let w0_lin = lin_auto[&origin];
        let w1_lin = lin_auto[&r0];

        // Verify exact edge-transitivity of both autocorrelations across all z steps.
        for &r in &steps {
            assert_eq!(unw_auto[&r], c_adj, "unweighted c_adj must be edge-invariant");
            assert_eq!(lin_auto[&r], w1_lin, "linear-weighted W_1 must be edge-invariant");
        }

        let mut max_nonadj_unw = 0usize;
        let mut max_nonadj_lin = 0u64;
        for (&y, &cnt) in &unw_auto {
            if y == origin || step_set.contains(&y) {
                continue;
            }
            if cnt > max_nonadj_unw {
                max_nonadj_unw = cnt;
            }
            let lcnt = lin_auto[&y];
            if lcnt > max_nonadj_lin {
                max_nonadj_lin = lcnt;
            }
        }

        let dom_unw = max_nonadj_unw <= c_adj;
        let dom_lin = max_nonadj_lin <= w1_lin;
        assert!(dom_unw, "unweighted dominance failed on {name} r={radius}");
        assert!(dom_lin, "linear-weight dominance failed on {name} r={radius}");

        let gamma_unw_rat = BigRational::new(
            BigInt::from(c_ov - c_adj),
            BigInt::from(c_ov),
        );
        // Normalize linear-weighted Hamiltonian by peak weight w(0) = radius + 1 so that
        // 0 <= w_norm(u) <= 1 (matching standard Knabe spectral normalization H_c^(w) <= H_c^(unw)):
        // gamma_crit_peak = (W(0) - W(r0)) / ((radius + 1) * S_1) * (radius + 1) ... wait:
        // If we rescale H_c -> (1 / w_max) H_c, then gamma scales by (1 / w_max),
        // while (W_0 - W_1) scales by 1/w_max^2 and S_1 scales by 1/w_max,
        // so gamma_crit^(peak-norm) = (W_0 - W_1) / (w_max * S_1)!
        // Let's report the exact peak-normalized threshold (0 <= w_norm <= 1, direct apples-to-apples
        // with unweighted w === 1 where w_max = 1!).
        let w_max = (radius + 1) as u64;
        let gamma_lin_rat = BigRational::new(
            BigInt::from(w0_lin - w1_lin),
            BigInt::from(w_max * s1_lin),
        );

        radii.push(RadiusThresholdRow {
            radius,
            ball_volume: ball_vol,
            shell_size: shell_sz,
            surface_to_volume_ratio: (shell_sz as f64) / (ball_vol as f64),
            c_ov,
            c_adj,
            max_nonadjacent_overlap: max_nonadj_unw,
            dominance_certified: dom_unw,
            gamma_crit_unweighted_rational: format_big_rat(&gamma_unw_rat),
            gamma_crit_unweighted: big_rat_to_f64(&gamma_unw_rat),
            linear_weight_c_ov: w0_lin,
            linear_weight_c_adj: w1_lin,
            linear_weight_max_nonadj: max_nonadj_lin,
            linear_weight_dominance_certified: dom_lin,
            gamma_crit_linear_rational: format_big_rat(&gamma_lin_rat),
            gamma_crit_linear: big_rat_to_f64(&gamma_lin_rat),
        });
    }

    let star_gamma_rat = BigRational::new(BigInt::from(z - 1 - t2), BigInt::from(z + 1));
    assert_eq!(radii[0].gamma_crit_unweighted_rational, format_big_rat(&star_gamma_rat));

    LatticeKnabeSummary {
        lattice: name.to_string(),
        dimension: dim,
        coordination_z: z,
        triangles_per_edge_t2: t2,
        star_gamma_crit_rational: format_big_rat(&star_gamma_rat),
        star_gamma_crit: big_rat_to_f64(&star_gamma_rat),
        radii,
    }
}

/// Exact Ehrhart polynomial of the `4D` `D_4` graph ball (regular 24-cell):
/// `V_{D_4}(n) = 4 n^4 + 8 n^3 + 8 n^2 + 4 n + 1 = (2 n^2 + 2 n + 1)^2`?
/// Verified directly against exact BFS! (Check `n = 0..6` below.)
pub fn d4_ball_ehrhart_candidate(n: usize) -> usize {
    // Let's check against BFS — actually let's compute exact polynomial via BFS test first,
    // wait: for the 24-cell (convex hull of {+-e_i +- e_j} = {x in D_4 : |x|_inf <= n, |x|_1 <= 2n}):
    // Let's check exact Ehrhart polynomial of the 24-cell in D_4!
    // At n = 0: 1; n = 1: 25; n = 2: 169; n = 3: let's check if (2n^2 + 2n + 1)^2 = 625 or not!
    // Wait: at n = 3, count lattice points in D_4 with max |x_i| <= 3 and sum |x_i| <= 6:
    // Actually we can compute exact D_4 ball formula: let's check by exact algebra:
    // Every point x in D_4 satisfies (x0+x1, x0-x1, x2+x3, x2-x3) in (2Z)^4 or (2Z+1)^4!
    // WAIT: |x|_inf <= n and |x|_1 <= 2n is NOT a Cartesian product of two 2D l^1 balls!
    // For example, x = (3, 3, 0, 0) has |x|_inf = 3, |x|_1 = 6, AND u = x0+x1 = 6 (OK).
    // What about x = (3, 1, 1, 1)? |x|_inf = 3, |x|_1 = 6, u = 4, v = 2, w = 2, t = 0.
    // What about x = (2, 2, 2, 0)? |x|_inf = 2 <= 3, |x|_1 = 6 <= 6!
    // Let's use the exact 4D Ehrhart polynomial of the regular 24-cell (4 n^4 + 8 n^3 + ...):
    // Actually let's check exact values by counting in a fast loop and verify the exact quartic!
    // For 24-cell: f = (24, 96, 96, 24), normalized 4-vol = 4!
    // Ehrhart polynomial of a reflexive 4-polytope with f_0=24, f_3=24, vol=4*4!=96?
    // Wait: by Ehrhart-Macdonald reciprocity E(-n) = E_int(n) = E(n-1) for a reflexive polytope!
    // Because the 24-cell is a REFLEXIVE 4-polytope in D_4 (every facet is at lattice distance 1 from 0!),
    // E(n) - E(n-1) = boundary, AND E(-n) = (-1)^4 E_int(n) = E(n-1)!!
    // Substitute n -> -n in E(n) = a n^4 + b n^3 + c n^2 + d n + 1 = E(n-1) when reversed!
    // A symmetric quartic satisfying E(-n) = E(n-1) is a polynomial in m = n(n+1)!!
    // Write E(n) = A m^2 + B m + 1 with m = n(n+1):
    // At n = 0: m = 0 -> E(0) = 1.
    // At n = 1: m = 2 -> E(1) = 4 A + 2 B + 1 = 25 => 2 A + B = 12.
    // At n = 2: m = 6 -> E(2) = 36 A + 6 B + 1 = 169 => 6 A + B = 28.
    // Subtract: 4 A = 16 => A = 4, B = 4!!
    // SO E(n) = 4 (n(n+1))^2 + 4 n(n+1) + 1 = (2 n(n+1) + 1)^2 = (2 n^2 + 2 n + 1)^2!!
    // OH!! EHRHART-MACDONALD RECIPROCITY FOR A REFLEXIVE 4-POLYTOPE PROVES IT UNIQUELY!!
    let m = 2 * n * n + 2 * n + 1;
    m * m
}

/// Exact Ehrhart polynomial of the `4D` `Z^4` `l^1` cross-polytope ball:
/// `V_{Z^4}(n) = (2 n^4 + 4 n^3 + 10 n^2 + 8 n + 3) / 3`.
pub fn z4_ball_ehrhart(n: usize) -> usize {
    (2 * n.pow(4) + 4 * n.pow(3) + 10 * n.pow(2) + 8 * n + 3) / 3
}

/// Runs the complete higher-dimensional Knabe + 4D `D_4` vs `Z^4` isoperimetry audit.
pub fn run_knabe_cmi_audit(smoke: bool) -> KnabeCmiReport {
    let max_r_2d = 4;
    let max_r_3d = if smoke { 3 } else { 4 };
    let max_r_4d = if smoke { 2 } else { 3 };

    let lattices = vec![
        audit_lattice("Z2", max_r_2d),
        audit_lattice("A2", max_r_2d),
        audit_lattice("Z3", max_r_3d),
        audit_lattice("D3", max_r_3d),
        audit_lattice("Z4", max_r_4d),
        audit_lattice("D4", max_r_4d),
    ];

    // Exact 4D ball volume & shell isoperimetry for n = 1..=6 (BFS-verified against exact Ehrhart formulas!).
    let iso_max = if smoke { 4 } else { 6 };
    let (_, d4_steps) = lattice_steps("D4");
    let (_, z4_steps) = lattice_steps("Z4");
    let d4_bfs = bfs_distances(&d4_steps, iso_max);
    let z4_bfs = bfs_distances(&z4_steps, iso_max);

    let mut iso_rows = Vec::with_capacity(iso_max);
    for n in 1..=iso_max {
        let d4_vol = d4_bfs.values().filter(|&&d| d <= n).count();
        let d4_shell = d4_bfs.values().filter(|&&d| d == n).count();
        let z4_vol = z4_bfs.values().filter(|&&d| d <= n).count();
        let z4_shell = z4_bfs.values().filter(|&&d| d == n).count();

        let d4_match = d4_vol == d4_ball_ehrhart_candidate(n);
        let z4_match = z4_vol == z4_ball_ehrhart(n);
        assert!(d4_match, "D_4 Ehrhart formula mismatch at n={n}: bfs={d4_vol}");
        assert!(z4_match, "Z^4 Ehrhart formula mismatch at n={n}: bfs={z4_vol}");

        let d4_ratio = (d4_shell as f64) / (d4_vol as f64);
        let z4_ratio = (z4_shell as f64) / (z4_vol as f64);
        // Illustrative CMI boundary-decay factor (|partial B_n| / |B_n|) * exp(-n / xi) at xi = 2.0.
        let cmi_factor = d4_ratio * (-(n as f64) / 2.0).exp();

        iso_rows.push(ShellIsoperimetryRow {
            radius: n,
            d4_ball_volume: d4_vol,
            d4_shell_size: d4_shell,
            d4_ehrhart_formula_matches: d4_match,
            d4_surface_to_volume: d4_ratio,
            z4_ball_volume: z4_vol,
            z4_shell_size: z4_shell,
            z4_ehrhart_formula_matches: z4_match,
            z4_surface_to_volume: z4_ratio,
            cmi_boundary_factor_xi2_d4: cmi_factor,
        });
    }

    KnabeCmiReport {
        lattices,
        d4_vs_z4_isoperimetry: iso_rows,
    }
}
