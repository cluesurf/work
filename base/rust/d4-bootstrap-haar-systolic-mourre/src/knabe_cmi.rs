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

        // Vertex-indexed site projectors H = sum_v P_v on closed radius-n balls B_n(c).
        // Unweighted autocorrelation: A_unw(y) = |B_n(0) intersect B_n(y)|, giving
        //   gamma_crit^(unw)(n) = 1 - c_adj / c_ov
        // on the unweighted ball block gap gamma(H_{B_n}).
        // Peak-normalized linear-cone block H_c^(w) = sum_{x in B_n(c)} ((n + 1 - dist(c, x)) / (n + 1)) P_x
        // satisfies sum_c H_c^(w) = (S_1 / (n + 1)) H and sum_c (H_c^(w))^2 = (W_0 / (n+1)^2) H + ...,
        // yielding the threshold
        //   gamma_crit^(lin)(n) = (W_0 - W_1) / ((n + 1) * S_1)
        // specifically on the peak-normalized cone block gap gamma(H_c^(w)) (NOT on gamma(H_{B_n})).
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
        // Peak-normalized linear-cone threshold on gamma(H_c^(w)) with max_x w_c(x) = 1.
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

/// Exact Ehrhart polynomial of the reflexive `4D` `D_4` graph ball (regular 24-cell):
/// uniquely fixed by Ehrhart-Macdonald reciprocity `E(-n) = E(n - 1)` together with
/// `E(0) = 1`, `E(1) = 25`, `E(2) = 169`, yielding `E(n) = (2 n^2 + 2 n + 1)^2`.
pub fn d4_ball_ehrhart(n: usize) -> usize {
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
    let r0_d4 = d4_steps[0];

    let mut iso_rows = Vec::with_capacity(iso_max);
    for n in 1..=iso_max {
        let d4_vol = d4_bfs.values().filter(|&&d| d <= n).count();
        let d4_shell = d4_bfs.values().filter(|&&d| d == n).count();
        let z4_vol = z4_bfs.values().filter(|&&d| d <= n).count();
        let z4_shell = z4_bfs.values().filter(|&&d| d == n).count();

        let d4_match = d4_vol == d4_ball_ehrhart(n);
        let z4_match = z4_vol == z4_ball_ehrhart(n);
        assert!(d4_match, "D_4 Ehrhart formula mismatch at n={n}: bfs={d4_vol}");
        assert!(z4_match, "Z^4 Ehrhart formula mismatch at n={n}: bfs={z4_vol}");

        // Verify adjacent-ball intersection formula c_adj(n) = |B_n(0) cap B_n(r_0)| = 2 n^2 (2 n^2 + 2 n + 1)
        // for every radius n < iso_max directly from the BFS distance map.
        if n < iso_max {
            let c_adj_bfs = d4_bfs
                .iter()
                .filter(|&(p, &d)| {
                    d <= n
                        && d4_bfs
                            .get(&sub_pt(*p, r0_d4))
                            .copied()
                            .unwrap_or(usize::MAX)
                            <= n
                })
                .count();
            let c_adj_formula = 2 * n * n * (2 * n * n + 2 * n + 1);
            assert_eq!(
                c_adj_bfs, c_adj_formula,
                "D_4 c_adj(n) mismatch at n={n}: bfs={c_adj_bfs}, formula={c_adj_formula}"
            );
        }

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
