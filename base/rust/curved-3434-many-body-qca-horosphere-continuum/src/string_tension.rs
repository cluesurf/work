#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 3: Curved `{3,4,3,4}` vs Flat `D_4` dynamical string tension, transverse flux-tube
//! excitation gap, and transverse excursion width.
//!
//! Compares exact pure-gauge spin-1/2 `U(1)` triangular-plaquette flux tubes of longitudinal
//! length `L ∈ {1, 2, 3, 4}` on:
//! 1. **Flat `D_4` triangular strip (`FlatStrip(L)`)**: longitudinal spine of length `L` plus a
//!    parallel flat rail of equal length `L` (`2L` triangles, outer parallel detour length `L + 2`,
//!    constant transverse excess `ΔL_flat = 2`).
//! 2. **Curved `{3,4,3,4}` hyperbolic fan (`CurvedFan(L)`)**: longitudinal spine of length `L`
//!    plus a negatively curved stretched outer arc of `2L - 1` links (`3L - 1` triangles, outer
//!    detour length `2L + 1`, linearly growing hyperbolic excess `ΔL_curv(L) = L + 1`).

use std::collections::{BTreeMap, VecDeque};

use nalgebra::DMatrix;
use serde::Serialize;

use crate::curved_cluster::{DirectedEdge, OrientedTriangle};

struct PureGaugePatch {
    num_vertices: usize,
    edges: Vec<DirectedEdge>,
    triangles: Vec<OrientedTriangle>,
    spine_edge_count: usize,
    outer_detour_length: usize,
    static_charges: Vec<i32>,
}

impl PureGaugePatch {
    /// Flat `D_4` triangular-plaquette strip of longitudinal length `L`.
    /// Vertices: `0..=L` (spine), `L+1..=2L+1` (parallel flat rail `w_0..=w_L`).
    fn flat_strip(l: usize) -> Self {
        let num_vertices = 2 * l + 2;
        let w = |k: usize| l + 1 + k;
        let mut edges = Vec::new();
        let mut edge_map = BTreeMap::<(usize, usize), usize>::new();
        let mut add_edge = |u: usize, v: usize| -> usize {
            if let Some(&idx) = edge_map.get(&(u, v)) {
                idx
            } else {
                let idx = edges.len();
                edges.push(DirectedEdge { src: u, dst: v });
                edge_map.insert((u, v), idx);
                idx
            }
        };

        // 0..l: spine edges k -> k+1
        let mut spine = Vec::with_capacity(l);
        for k in 0..l {
            spine.push(add_edge(k, k + 1));
        }
        // First rung 0 -> w_0, remaining rungs w_k -> k (k = 1..=l)
        let r0 = add_edge(0, w(0));
        let mut rungs = vec![r0];
        for k in 1..=l {
            rungs.push(add_edge(w(k), k));
        }
        // Parallel rail edges w_k -> w_{k+1} (k = 0..l)
        let mut rail = Vec::with_capacity(l);
        for k in 0..l {
            rail.push(add_edge(w(k), w(k + 1)));
        }
        // Diagonals k -> w_{k+1} (k = 0..l)
        let mut diag = Vec::with_capacity(l);
        for k in 0..l {
            diag.push(add_edge(k, w(k + 1)));
        }

        let mut triangles = Vec::with_capacity(2 * l);
        // k = 0: T_{0,a} = (+r0, +rail[0], -diag[0]), T_{0,b} = (+diag[0], +rungs[1], -spine[0])
        triangles.push(OrientedTriangle {
            edges: [r0, rail[0], diag[0]],
            signs: [1, 1, -1],
        });
        triangles.push(OrientedTriangle {
            edges: [diag[0], rungs[1], spine[0]],
            signs: [1, 1, -1],
        });
        for k in 1..l {
            // T_{k,a}: w_k -> k -> w_{k+1} vs w_k -> w_{k+1} => (+rungs[k], +diag[k], -rail[k])
            triangles.push(OrientedTriangle {
                edges: [rungs[k], diag[k], rail[k]],
                signs: [1, 1, -1],
            });
            // T_{k,b}: k -> w_{k+1} -> k+1 vs k -> k+1 => (+diag[k], +rungs[k+1], -spine[k])
            triangles.push(OrientedTriangle {
                edges: [diag[k], rungs[k + 1], spine[k]],
                signs: [1, 1, -1],
            });
        }

        let mut static_charges = vec![0i32; num_vertices];
        static_charges[0] = 1;
        static_charges[l] = -1;

        Self {
            num_vertices,
            edges,
            triangles,
            spine_edge_count: l,
            outer_detour_length: l + 2,
            static_charges,
        }
    }

    /// Curved `{3,4,3,4}` hyperbolic-fan triangular cluster of longitudinal length `L`.
    /// Vertices: `0..=L` (spine), `L+1..=3L` (stretched outer arc `u_0..=u_{2L-1}`).
    fn curved_fan(l: usize) -> Self {
        let num_vertices = 3 * l + 1;
        let u = |j: usize| l + 1 + j;
        let mut edges = Vec::new();
        let mut edge_map = BTreeMap::<(usize, usize), usize>::new();
        let mut add_edge = |a: usize, b: usize| -> usize {
            if let Some(&idx) = edge_map.get(&(a, b)) {
                idx
            } else {
                let idx = edges.len();
                edges.push(DirectedEdge { src: a, dst: b });
                edge_map.insert((a, b), idx);
                idx
            }
        };

        // 0..l: spine edges k -> k+1
        let mut spine = Vec::with_capacity(l);
        for k in 0..l {
            spine.push(add_edge(k, k + 1));
        }
        // Outer arc u_j -> u_{j+1} (j = 0..2L-1)
        let mut outer = Vec::with_capacity(2 * l - 1);
        for j in 0..(2 * l - 1) {
            outer.push(add_edge(u(j), u(j + 1)));
        }
        // Per-segment spokes & diagonals:
        // left_spoke[k]: k -> u_{2k}
        // diag[k]: k -> u_{2k+1}
        // right_spoke[k]: u_{2k+1} -> k+1
        let mut left_spoke = Vec::with_capacity(l);
        let mut diag = Vec::with_capacity(l);
        let mut right_spoke = Vec::with_capacity(l);
        for k in 0..l {
            left_spoke.push(add_edge(k, u(2 * k)));
            diag.push(add_edge(k, u(2 * k + 1)));
            right_spoke.push(add_edge(u(2 * k + 1), k + 1));
        }

        let mut triangles = Vec::with_capacity(3 * l - 1);
        for k in 0..l {
            // T_{k,a}: k -> u_{2k} -> u_{2k+1} vs k -> u_{2k+1}
            triangles.push(OrientedTriangle {
                edges: [left_spoke[k], outer[2 * k], diag[k]],
                signs: [1, 1, -1],
            });
            // T_{k,b}: k -> u_{2k+1} -> k+1 vs k -> k+1
            triangles.push(OrientedTriangle {
                edges: [diag[k], right_spoke[k], spine[k]],
                signs: [1, 1, -1],
            });
        }
        // Hyperbolic curvature-wedge triangles between segment k and k+1:
        // u_{2k+1} -> k+1 -> u_{2k+2} vs u_{2k+1} -> u_{2k+2}
        for k in 0..(l - 1) {
            triangles.push(OrientedTriangle {
                edges: [right_spoke[k], left_spoke[k + 1], outer[2 * k + 1]],
                signs: [1, 1, -1],
            });
        }

        let mut static_charges = vec![0i32; num_vertices];
        static_charges[0] = 1;
        static_charges[l] = -1;

        Self {
            num_vertices,
            edges,
            triangles,
            spine_edge_count: l,
            outer_detour_length: 2 * l + 1,
            static_charges,
        }
    }

    fn verify_gauss(&self, state: u64) -> bool {
        let mut g = vec![0i32; self.num_vertices];
        for (e_idx, edge) in self.edges.iter().enumerate() {
            let b = ((state >> e_idx) & 1) as i32;
            g[edge.src] += b;
            g[edge.dst] -= b;
        }
        g == self.static_charges
    }

    /// Discovers the exact connected Gauss-invariant flux-tube sector via BFS over magnetic
    /// plaquette flips starting from the bare geodesic spine string, then solves the exact
    /// Hamiltonian `H = (g^2 / 2) ∑_e b_e - K ∑_P (U_P + U_P†)`.
    fn solve_flux_tube(&self, g_sq: f64, plaq_k: f64) -> FluxTubePatchResult {
        let bare_string: u64 = (1u64 << self.spine_edge_count) - 1;
        assert!(self.verify_gauss(bare_string));

        let mut basis = Vec::new();
        let mut idx_map = BTreeMap::<u64, usize>::new();
        let mut queue = VecDeque::new();
        idx_map.insert(bare_string, 0);
        basis.push(bare_string);
        queue.push_back(bare_string);

        // Precompute plaquette masks
        let plaq_masks: Vec<(u64, u64)> = self
            .triangles
            .iter()
            .map(|tri| {
                let mut toggle = 0u64;
                let mut fwd = 0u64;
                for k in 0..3 {
                    let bit = 1u64 << tri.edges[k];
                    toggle |= bit;
                    if tri.signs[k] > 0 {
                        fwd |= bit;
                    }
                }
                (toggle, fwd)
            })
            .collect();

        while let Some(st) = queue.pop_front() {
            for &(toggle, fwd) in &plaq_masks {
                let masked = st & toggle;
                if masked == fwd || masked == (toggle ^ fwd) {
                    let next = st ^ toggle;
                    if let std::collections::btree_map::Entry::Vacant(entry) = idx_map.entry(next) {
                        assert!(self.verify_gauss(next));
                        let nid = basis.len();
                        entry.insert(nid);
                        basis.push(next);
                        queue.push_back(next);
                    }
                }
            }
        }

        let dim = basis.len();
        let mut h = DMatrix::<f64>::zeros(dim, dim);
        let spine_mask: u64 = (1u64 << self.spine_edge_count) - 1;
        let mut transverse_counts = Vec::with_capacity(dim);

        for (i, &st) in basis.iter().enumerate() {
            let total_links = st.count_ones() as usize;
            let trans_links = (st & !spine_mask).count_ones() as usize;
            transverse_counts.push(trans_links);
            h[(i, i)] = 0.5 * g_sq * (total_links as f64);

            for &(toggle, fwd) in &plaq_masks {
                let masked = st & toggle;
                if masked == fwd || masked == (toggle ^ fwd) {
                    let partner = st ^ toggle;
                    let j = idx_map[&partner];
                    h[(i, j)] -= plaq_k;
                }
            }
        }

        let eig = h.symmetric_eigen();
        let mut order: Vec<usize> = (0..dim).collect();
        order.sort_by(|&a, &b| eig.eigenvalues[a].total_cmp(&eig.eigenvalues[b]));

        let ground_energy = eig.eigenvalues[order[0]];
        let first_excited_energy = if dim > 1 {
            eig.eigenvalues[order[1]]
        } else {
            ground_energy
        };
        let gs = eig.eigenvectors.column(order[0]);
        let bare_string_weight = gs[0] * gs[0];
        let mut mean_transverse_links = 0.0;
        for i in 0..dim {
            mean_transverse_links += (gs[i] * gs[i]) * (transverse_counts[i] as f64);
        }

        FluxTubePatchResult {
            sector_dim: dim,
            num_edges: self.edges.len(),
            num_triangles: self.triangles.len(),
            outer_detour_length: self.outer_detour_length,
            ground_energy,
            first_excited_energy,
            transverse_gap: first_excited_energy - ground_energy,
            bare_string_weight,
            mean_transverse_links,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct FluxTubePatchResult {
    pub sector_dim: usize,
    pub num_edges: usize,
    pub num_triangles: usize,
    pub outer_detour_length: usize,
    pub ground_energy: f64,
    pub first_excited_energy: f64,
    pub transverse_gap: f64,
    pub bare_string_weight: f64,
    pub mean_transverse_links: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LengthComparisonRow {
    pub length_l: usize,
    pub g_sq: f64,
    pub flat: FluxTubePatchResult,
    pub curved: FluxTubePatchResult,
    pub energy_diff_curved_minus_flat: f64,
    pub gap_diff_curved_minus_flat: f64,
    pub sigma_eff_flat: f64,
    pub sigma_eff_curved: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CouplingStringTensionRow {
    pub g_sq: f64,
    pub bare_sigma_0: f64,
    pub sigma_flat_l1_to_l4: f64,
    pub sigma_curved_l1_to_l4: f64,
    pub sigma_diff_curved_minus_flat: f64,
    pub transverse_gap_flat_l3: f64,
    pub transverse_gap_curved_l3: f64,
    pub mean_transverse_flat_l3: f64,
    pub mean_transverse_curved_l3: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct StringTensionAudit {
    pub plaq_k: f64,
    pub d4_flat_transverse_neighbors: usize,
    pub coxeter3434_outward_branching: usize,
    pub d4_radius2_shell: usize,
    pub coxeter3434_commuting_4cycles: usize,
    pub length_scan_g2: Vec<LengthComparisonRow>,
    pub coupling_scan: Vec<CouplingStringTensionRow>,
}

pub fn run_string_tension_audit() -> StringTensionAudit {
    let plaq_k = 0.5;
    let mut length_scan_g2 = Vec::new();
    for l in 1..=4 {
        let flat = PureGaugePatch::flat_strip(l).solve_flux_tube(2.0, plaq_k);
        let curved = PureGaugePatch::curved_fan(l).solve_flux_tube(2.0, plaq_k);
        length_scan_g2.push(LengthComparisonRow {
            length_l: l,
            g_sq: 2.0,
            energy_diff_curved_minus_flat: curved.ground_energy - flat.ground_energy,
            gap_diff_curved_minus_flat: curved.transverse_gap - flat.transverse_gap,
            sigma_eff_flat: flat.ground_energy / (l as f64),
            sigma_eff_curved: curved.ground_energy / (l as f64),
            flat,
            curved,
        });
    }

    let couplings = [0.8, 1.2, 2.0, 4.0, 8.0];
    let mut coupling_scan = Vec::new();
    for &g_sq in &couplings {
        let f1 = PureGaugePatch::flat_strip(1).solve_flux_tube(g_sq, plaq_k);
        let f3 = PureGaugePatch::flat_strip(3).solve_flux_tube(g_sq, plaq_k);
        let f4 = PureGaugePatch::flat_strip(4).solve_flux_tube(g_sq, plaq_k);
        let c1 = PureGaugePatch::curved_fan(1).solve_flux_tube(g_sq, plaq_k);
        let c3 = PureGaugePatch::curved_fan(3).solve_flux_tube(g_sq, plaq_k);
        let c4 = PureGaugePatch::curved_fan(4).solve_flux_tube(g_sq, plaq_k);
        let sigma_flat = (f4.ground_energy - f1.ground_energy) / 3.0;
        let sigma_curved = (c4.ground_energy - c1.ground_energy) / 3.0;
        coupling_scan.push(CouplingStringTensionRow {
            g_sq,
            bare_sigma_0: 0.5 * g_sq,
            sigma_flat_l1_to_l4: sigma_flat,
            sigma_curved_l1_to_l4: sigma_curved,
            sigma_diff_curved_minus_flat: sigma_curved - sigma_flat,
            transverse_gap_flat_l3: f3.transverse_gap,
            transverse_gap_curved_l3: c3.transverse_gap,
            mean_transverse_flat_l3: f3.mean_transverse_links,
            mean_transverse_curved_l3: c3.mean_transverse_links,
        });
    }

    StringTensionAudit {
        plaq_k,
        d4_flat_transverse_neighbors: 22,
        coxeter3434_outward_branching: 18,
        d4_radius2_shell: 144,
        coxeter3434_commuting_4cycles: 96,
        length_scan_g2,
        coupling_scan,
    }
}
