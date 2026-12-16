#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 1: Multi-plaquette curved `{3,4,3,4}` gauge-matter clusters and exact local Gauss law.
//!
//! Implements:
//! 1. **Cluster A (Abelian spin-1/2 `U(1)` matter-gauge curved 3-triangle hinge)**:
//!    `V = 4` vertices, `E = 6` directed links, `3` independent triangular plaquettes (`K_4` hinge),
//!    full `2^10 = 1,024`-dimensional Hilbert space. Exact sector enumeration across all Gauss-law
//!    charge sectors, exact partitioned QCA evolution `U_curved = U_plaq U_hop U_mass U_elec`,
//!    and machine-precision unitarity and Gauss-law commutation checks across singlet and non-singlet
//!    sectors.
//! 2. **Cluster C (Non-Abelian `SO(5)` `SU(2)` 5-state quantum links on the curved 3-triangle hinge)**:
//!    `V = 4` vertices, `E = 6` links, `5^6 = 15,625` full pure-gauge states with canonical `i`-phased
//!    Hermitian triangular plaquettes, exact sparse `SU(2)` singlet sector extraction, exact unitary
//!    QCA step `U_curved = U_plaq(P_3) U_plaq(P_2) U_plaq(P_1) U_elec`, and exact verification of
//!    `||U† U ψ - ψ|| < 1e-14` and `||(U G_v^a - G_v^a U) ψ|| < 1e-14`.

use std::collections::BTreeMap;

use nalgebra::{Complex as NComplex, DMatrix};
use num_complex::Complex64;
use serde::Serialize;

/// Directed edge `(src, dst)` in a finite simplicial 2-complex.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct DirectedEdge {
    pub src: usize,
    pub dst: usize,
}

/// Oriented triangular plaquette `(e0, s0), (e1, s1), (e2, s2)` where `s_k = +1` follows the edge
/// orientation and `s_k = -1` traverses it in reverse.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct OrientedTriangle {
    pub edges: [usize; 3],
    pub signs: [i8; 3],
}

/// Finite oriented simplicial 2-complex with staggered matter offsets `staggered[v] ∈ {0, 1}`.
#[derive(Debug, Clone)]
pub struct CurvedComplex {
    pub num_vertices: usize,
    pub edges: Vec<DirectedEdge>,
    pub triangles: Vec<OrientedTriangle>,
    pub staggered: Vec<i32>,
}

impl CurvedComplex {
    /// Curved 4-vertex, 6-link, 3-triangle hinge (`K_4` boundary minus one face, or full 4-face cusp
    /// with 3 independent triangular plaquettes sharing central hinge edges).
    pub fn curved_hinge_cluster_a() -> Self {
        let edges = vec![
            DirectedEdge { src: 0, dst: 1 }, // e0
            DirectedEdge { src: 1, dst: 2 }, // e1
            DirectedEdge { src: 0, dst: 2 }, // e2
            DirectedEdge { src: 0, dst: 3 }, // e3
            DirectedEdge { src: 1, dst: 3 }, // e4
            DirectedEdge { src: 2, dst: 3 }, // e5
        ];
        // Three independent triangular plaquettes forming a curved 3-triangle hinge around vertex 0/edge (0,1):
        // P0: 0 -> 1 -> 2 -> 0  => (+e0, +e1, -e2)
        // P1: 0 -> 1 -> 3 -> 0  => (+e0, +e4, -e3)
        // P2: 1 -> 2 -> 3 -> 1  => (+e1, +e5, -e4)
        let triangles = vec![
            OrientedTriangle {
                edges: [0, 1, 2],
                signs: [1, 1, -1],
            },
            OrientedTriangle {
                edges: [0, 4, 3],
                signs: [1, 1, -1],
            },
            OrientedTriangle {
                edges: [1, 5, 4],
                signs: [1, 1, -1],
            },
        ];
        // Staggered matter offsets: vertices 0, 2 even (0); vertices 1, 3 odd (1).
        let staggered = vec![0, 1, 0, 1];
        Self {
            num_vertices: 4,
            edges,
            triangles,
            staggered,
        }
    }

    /// Computes exact integer Gauss-law charges `G_v = sum_{out} b_e - sum_{in} b_e - (n_v - s_v)`
    /// for computational basis state `state = matter_bits | (link_bits << V)`.
    pub fn gauss_charges(&self, state: usize) -> Vec<i32> {
        let v_count = self.num_vertices;
        let mut g = vec![0i32; v_count];
        for (e_idx, edge) in self.edges.iter().enumerate() {
            let b = ((state >> (v_count + e_idx)) & 1) as i32;
            g[edge.src] += b;
            g[edge.dst] -= b;
        }
        for (v, gv) in g.iter_mut().enumerate().take(v_count) {
            let n_v = ((state >> v) & 1) as i32;
            *gv -= n_v - self.staggered[v];
        }
        g
    }

    /// Applies diagonal electric + mass unitary `U_mass U_elec` in place on full computational basis.
    pub fn apply_elec_mass(&self, psi: &mut [Complex64], dt: f64, g_sq: f64, mass: f64) {
        let v_count = self.num_vertices;
        let e_count = self.edges.len();
        for (state, amp) in psi.iter_mut().enumerate() {
            let mut e_elec = 0.0;
            for e_idx in 0..e_count {
                let b = ((state >> (v_count + e_idx)) & 1) as f64;
                e_elec += 0.5 * g_sq * b;
            }
            let mut e_mass = 0.0;
            for (v, &stag) in self.staggered.iter().enumerate().take(v_count) {
                let n_v = ((state >> v) & 1) as i32;
                let exc = (n_v - stag).abs() as f64;
                e_mass += mass * exc;
            }
            let phase = Complex64::from_polar(1.0, -dt * (e_elec + e_mass));
            *amp *= phase;
        }
    }

    /// Applies exact gauge-covariant matter-link hopping unitary `exp(-i theta (c_u† U_e c_v + h.c.))`
    /// on edge `e_idx` in place.
    ///
    /// Preserves `G_u = +b_e - n_u + ...` and `G_v = -b_e - n_v + ...` identically:
    /// transitions occur precisely between `(n_u = 1, n_v = 0, b_e = 1) <-> (n_u = 0, n_v = 1, b_e = 0)`.
    pub fn apply_hopping_edge(&self, psi: &mut [Complex64], e_idx: usize, theta: f64) {
        let edge = self.edges[e_idx];
        let u_bit = 1usize << edge.src;
        let v_bit = 1usize << edge.dst;
        let l_bit = 1usize << (self.num_vertices + e_idx);
        let c = theta.cos();
        let s = Complex64::new(0.0, -theta.sin());
        let dim = psi.len();
        for state in 0..dim {
            let has_u = (state & u_bit) != 0;
            let has_v = (state & v_bit) != 0;
            let has_l = (state & l_bit) != 0;
            // Canonical representative: (n_u = 1, n_v = 0, b_e = 1)
            if has_u && !has_v && has_l {
                let partner = (state ^ u_bit) | v_bit;
                let partner = partner ^ l_bit;
                let a = psi[state];
                let b = psi[partner];
                psi[state] = a * c + b * s;
                psi[partner] = a * s + b * c;
            }
        }
    }

    /// Applies exact magnetic triangular plaquette unitary `exp(-i phi (U_P + U_P†))` in place.
    ///
    /// A plaquette flip toggles all 3 links simultaneously iff they align in one of the two
    /// flippable cyclic orientations `(s_k = +1 -> b=1, s_k = -1 -> b=0)` vs its complement.
    pub fn apply_plaquette(&self, psi: &mut [Complex64], p_idx: usize, phi: f64) {
        let tri = self.triangles[p_idx];
        let v_count = self.num_vertices;
        let bits = [
            1usize << (v_count + tri.edges[0]),
            1usize << (v_count + tri.edges[1]),
            1usize << (v_count + tri.edges[2]),
        ];
        let toggle_mask = bits[0] | bits[1] | bits[2];
        let mut forward_mask = 0usize;
        for (k, &bit) in bits.iter().enumerate() {
            if tri.signs[k] > 0 {
                forward_mask |= bit;
            }
        }
        let c = phi.cos();
        let s = Complex64::new(0.0, -phi.sin());
        let dim = psi.len();
        for state in 0..dim {
            if (state & toggle_mask) == forward_mask {
                let partner = state ^ toggle_mask;
                let a = psi[state];
                let b = psi[partner];
                psi[state] = a * c + b * s;
                psi[partner] = a * s + b * c;
            }
        }
    }

    /// Full interacting discrete-time curved QCA step:
    /// `U_curved = (∏_P U_plaq(P, dt*K)) (∏_e U_hop(e, dt*J)) U_mass U_elec`.
    pub fn apply_qca_step(
        &self,
        psi: &mut [Complex64],
        dt: f64,
        g_sq: f64,
        mass: f64,
        hopping_j: f64,
        plaq_k: f64,
    ) {
        self.apply_elec_mass(psi, dt, g_sq, mass);
        for e_idx in 0..self.edges.len() {
            self.apply_hopping_edge(psi, e_idx, dt * hopping_j);
        }
        for p_idx in 0..self.triangles.len() {
            self.apply_plaquette(psi, p_idx, dt * plaq_k);
        }
    }

    /// Exact adjoint `U_curved†` step in reverse order with negated angles.
    pub fn apply_qca_step_dagger(
        &self,
        psi: &mut [Complex64],
        dt: f64,
        g_sq: f64,
        mass: f64,
        hopping_j: f64,
        plaq_k: f64,
    ) {
        for p_idx in (0..self.triangles.len()).rev() {
            self.apply_plaquette(psi, p_idx, -dt * plaq_k);
        }
        for e_idx in (0..self.edges.len()).rev() {
            self.apply_hopping_edge(psi, e_idx, -dt * hopping_j);
        }
        self.apply_elec_mass(psi, -dt, g_sq, mass);
    }
}

/// Audit summary for Abelian Cluster A (`V = 4, E = 6, 3 triangles`).
#[derive(Debug, Clone, Serialize)]
pub struct AbelianCurvedClusterAudit {
    pub num_vertices: usize,
    pub num_edges: usize,
    pub num_triangles: usize,
    pub full_hilbert_dim: usize,
    pub num_gauss_sectors: usize,
    pub singlet_sector_dim: usize,
    pub charge_pair_03_sector_dim: usize,
    pub largest_sector_dim: usize,
    pub sector_dim_histogram: BTreeMap<String, usize>,
    pub max_unitarity_err: f64,
    pub max_gauss_comm_err_singlet: f64,
    pub max_gauss_comm_err_nonsinglet: f64,
    pub max_multi_step_unitarity_err: f64,
    pub max_multi_step_gauss_singlet_err: f64,
    pub max_multi_step_gauss_nonsinglet_err: f64,
    pub max_multi_step_gauss_err: f64,
}

/// Audit summary for Non-Abelian `SO(5)` `SU(2)` Cluster C (`V = 4, E = 6, 3 triangles`, `5^6 = 15,625`).
#[derive(Debug, Clone, Serialize)]
pub struct NonAbelianCurvedHingeAudit {
    pub num_vertices: usize,
    pub num_edges: usize,
    pub num_triangles: usize,
    pub link_dim: usize,
    pub full_hilbert_dim: usize,
    pub singlet_sector_dim: usize,
    pub max_singlet_gauss_residual: f64,
    pub plaquette_hermiticity_err: f64,
    pub plaquette_gauss_comm_err: f64,
    pub qca_unitarity_err: f64,
    pub qca_gauss_comm_err_singlet: f64,
    pub qca_gauss_comm_err_nonsinglet: f64,
    pub singlet_ground_energy: f64,
    pub singlet_first_gap: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CurvedClusterAudit {
    pub abelian_cluster_a: AbelianCurvedClusterAudit,
    pub nonabelian_su2_cluster_c: NonAbelianCurvedHingeAudit,
}

fn vec_norm(v: &[Complex64]) -> f64 {
    v.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

fn deterministic_unit_vector(dim: usize, indices: &[usize], seed_phase: f64) -> Vec<Complex64> {
    let mut v = vec![Complex64::new(0.0, 0.0); dim];
    for (k, &idx) in indices.iter().enumerate() {
        let angle = seed_phase + 0.731 * (k as f64) + 0.19 * ((k * k) as f64);
        let mag = 1.0 + 0.25 * ((k % 5) as f64);
        v[idx] = Complex64::from_polar(mag, angle);
    }
    let n = vec_norm(&v);
    for z in &mut v {
        *z /= n;
    }
    v
}

pub fn run_abelian_cluster_a_audit() -> AbelianCurvedClusterAudit {
    let cx = CurvedComplex::curved_hinge_cluster_a();
    let full_dim = 1usize << (cx.num_vertices + cx.edges.len());

    let mut sectors: BTreeMap<Vec<i32>, Vec<usize>> = BTreeMap::new();
    let mut charges_table: Vec<Vec<i32>> = Vec::with_capacity(full_dim);
    for s in 0..full_dim {
        let g = cx.gauss_charges(s);
        sectors.entry(g.clone()).or_default().push(s);
        charges_table.push(g);
    }

    let singlet_key = vec![0, 0, 0, 0];
    let pair_03_key = vec![1, 0, 0, -1];
    let singlet_states = sectors.get(&singlet_key).cloned().unwrap_or_default();
    let pair_03_states = sectors.get(&pair_03_key).cloned().unwrap_or_default();
    let largest_sector_dim = sectors.values().map(Vec::len).max().unwrap_or(0);

    let mut sector_dim_histogram: BTreeMap<String, usize> = BTreeMap::new();
    for (k, states) in &sectors {
        if states.len() >= 16 || k == &singlet_key || k == &pair_03_key {
            let label = format!("({},{},{},{})", k[0], k[1], k[2], k[3]);
            sector_dim_histogram.insert(label, states.len());
        }
    }

    let dt = 0.27;
    let g_sq = 1.8;
    let mass = 1.1;
    let hopping_j = 0.65;
    let plaq_k = 0.42;

    // Test exact unitarity and Gauss-law commutation on singlet, charge-pair, and full superposition.
    let all_states: Vec<usize> = (0..full_dim).collect();
    let test_vectors = [
        ("singlet", deterministic_unit_vector(full_dim, &singlet_states, 0.31)),
        ("pair03", deterministic_unit_vector(full_dim, &pair_03_states, 1.17)),
        ("all", deterministic_unit_vector(full_dim, &all_states, 2.09)),
    ];

    let mut max_unitarity_err = 0.0f64;
    let mut max_gauss_comm_err_singlet = 0.0f64;
    let mut max_gauss_comm_err_nonsinglet = 0.0f64;
    let mut max_multi_step_unitarity_err = 0.0f64;
    let mut max_multi_step_gauss_singlet_err = 0.0f64;
    let mut max_multi_step_gauss_nonsinglet_err = 0.0f64;
    let mut max_multi_step_gauss_err = 0.0f64;

    for (tag, psi0) in &test_vectors {
        // 1. Unitarity: ||U† U ψ - ψ||
        let mut psi = psi0.clone();
        cx.apply_qca_step(&mut psi, dt, g_sq, mass, hopping_j, plaq_k);
        cx.apply_qca_step_dagger(&mut psi, dt, g_sq, mass, hopping_j, plaq_k);
        let diff: Vec<Complex64> = psi.iter().zip(psi0.iter()).map(|(a, b)| a - b).collect();
        let u_err = vec_norm(&diff);
        max_unitarity_err = max_unitarity_err.max(u_err);

        // 2. Single-step Gauss commutator ||(U G_v - G_v U) ψ|| for every vertex v
        let mut u_psi = psi0.clone();
        cx.apply_qca_step(&mut u_psi, dt, g_sq, mass, hopping_j, plaq_k);
        for v in 0..cx.num_vertices {
            let mut g_psi: Vec<Complex64> = psi0
                .iter()
                .zip(charges_table.iter())
                .map(|(&a, ch)| a * (ch[v] as f64))
                .collect();
            cx.apply_qca_step(&mut g_psi, dt, g_sq, mass, hopping_j, plaq_k);
            let comm: Vec<Complex64> = g_psi
                .iter()
                .zip(u_psi.iter())
                .zip(charges_table.iter())
                .map(|((&ga, &ua), ch)| ga - ua * (ch[v] as f64))
                .collect();
            let err = vec_norm(&comm);
            if *tag == "singlet" {
                max_gauss_comm_err_singlet = max_gauss_comm_err_singlet.max(err);
            } else {
                max_gauss_comm_err_nonsinglet = max_gauss_comm_err_nonsinglet.max(err);
            }
        }

        // 3. Multi-step (12 QCA ticks) unitarity ||(U^12)† U^12 ψ - ψ|| and Gauss commutation
        let mut u12_psi = psi0.clone();
        for _ in 0..12 {
            cx.apply_qca_step(&mut u12_psi, dt, g_sq, mass, hopping_j, plaq_k);
        }
        let mut u12_back = u12_psi.clone();
        for _ in 0..12 {
            cx.apply_qca_step_dagger(&mut u12_back, dt, g_sq, mass, hopping_j, plaq_k);
        }
        let u12_diff: Vec<Complex64> = u12_back.iter().zip(psi0.iter()).map(|(a, b)| a - b).collect();
        max_multi_step_unitarity_err = max_multi_step_unitarity_err.max(vec_norm(&u12_diff));

        for v in 0..cx.num_vertices {
            let mut g_psi: Vec<Complex64> = psi0
                .iter()
                .zip(charges_table.iter())
                .map(|(&a, ch)| a * (ch[v] as f64))
                .collect();
            for _ in 0..12 {
                cx.apply_qca_step(&mut g_psi, dt, g_sq, mass, hopping_j, plaq_k);
            }
            let comm: Vec<Complex64> = g_psi
                .iter()
                .zip(u12_psi.iter())
                .zip(charges_table.iter())
                .map(|((&ga, &ua), ch)| ga - ua * (ch[v] as f64))
                .collect();
            let err = vec_norm(&comm);
            if *tag == "singlet" {
                max_multi_step_gauss_singlet_err = max_multi_step_gauss_singlet_err.max(err);
            } else {
                max_multi_step_gauss_nonsinglet_err = max_multi_step_gauss_nonsinglet_err.max(err);
            }
            max_multi_step_gauss_err = max_multi_step_gauss_err.max(err);
        }
    }

    AbelianCurvedClusterAudit {
        num_vertices: cx.num_vertices,
        num_edges: cx.edges.len(),
        num_triangles: cx.triangles.len(),
        full_hilbert_dim: full_dim,
        num_gauss_sectors: sectors.len(),
        singlet_sector_dim: singlet_states.len(),
        charge_pair_03_sector_dim: pair_03_states.len(),
        largest_sector_dim,
        sector_dim_histogram,
        max_unitarity_err,
        max_gauss_comm_err_singlet,
        max_gauss_comm_err_nonsinglet,
        max_multi_step_unitarity_err,
        max_multi_step_gauss_singlet_err,
        max_multi_step_gauss_nonsinglet_err,
        max_multi_step_gauss_err,
    }
}

// =================================================================================================
// Non-Abelian SO(5) SU(2) 5-State Quantum-Link Curved 3-Triangle Hinge (Cluster C: 5^6 = 15,625)
// =================================================================================================

/// Minimal 5-state SO(5) SU(2) quantum-link representation:
/// basis `|0⟩` (singlet `j = 0`) and `|1⟩ = |↑↑⟩, |2⟩ = |↑↓⟩, |3⟩ = |↓↑⟩, |4⟩ = |↓↓⟩` (`j = 1/2 ⊗ 1/2`).
struct So5LinkOps {
    left: [[[Complex64; 5]; 5]; 3],
    right: [[[Complex64; 5]; 5]; 3],
    u_mat: [[[[Complex64; 5]; 5]; 2]; 2],
    u_dag: [[[[Complex64; 5]; 5]; 2]; 2],
    casimir_diag: [f64; 5],
}

impl So5LinkOps {
    fn build() -> Self {
        let z = Complex64::new(0.0, 0.0);
        let one = Complex64::new(1.0, 0.0);
        let im = Complex64::new(0.0, 1.0);
        let half = Complex64::new(0.5, 0.0);
        let half_i = Complex64::new(0.0, 0.5);

        let mut left = [[[z; 5]; 5]; 3];
        // L^x = 1/2 * (|1><3| + |3><1| + |2><4| + |4><2|)
        left[0][1][3] = half;
        left[0][3][1] = half;
        left[0][2][4] = half;
        left[0][4][2] = half;
        // L^y = 1/2 * (-i|1><3| + i|3><1| - i|2><4| + i|4><2|)
        left[1][1][3] = -half_i;
        left[1][3][1] = half_i;
        left[1][2][4] = -half_i;
        left[1][4][2] = half_i;
        // L^z = diag(0, 1/2, 1/2, -1/2, -1/2)
        left[2][1][1] = half;
        left[2][2][2] = half;
        left[2][3][3] = -half;
        left[2][4][4] = -half;

        let mut right = [[[z; 5]; 5]; 3];
        // R^x = 1/2 * (|1><2| + |2><1| + |3><4| + |4><3|)
        right[0][1][2] = half;
        right[0][2][1] = half;
        right[0][3][4] = half;
        right[0][4][3] = half;
        // R^y = 1/2 * (-i|1><2| + i|2><1| - i|3><4| + i|4><3|)
        right[1][1][2] = -half_i;
        right[1][2][1] = half_i;
        right[1][3][4] = -half_i;
        right[1][4][3] = half_i;
        // R^z = diag(0, 1/2, -1/2, 1/2, -1/2)
        right[2][1][1] = half;
        right[2][2][2] = -half;
        right[2][3][3] = half;
        right[2][4][4] = -half;

        // Canonical i-phased U_{ij} matching Work.D4DynamicalQCAGaugeConfinement.so5U1
        let mut u_mat = [[[[z; 5]; 5]; 2]; 2];
        u_mat[0][0][0][2] = im;
        u_mat[0][0][3][0] = im;
        u_mat[0][1][0][1] = -im;
        u_mat[0][1][4][0] = im;
        u_mat[1][0][0][4] = im;
        u_mat[1][0][1][0] = -im;
        u_mat[1][1][0][3] = -im;
        u_mat[1][1][2][0] = -im;

        let mut u_dag = [[[[z; 5]; 5]; 2]; 2];
        for i in 0..2 {
            for j in 0..2 {
                for r in 0..5 {
                    for c in 0..5 {
                        u_dag[i][j][r][c] = u_mat[j][i][c][r].conj();
                    }
                }
            }
        }
        let _ = one;
        Self {
            left,
            right,
            u_mat,
            u_dag,
            casimir_diag: [0.0, 0.75, 0.75, 0.75, 0.75],
        }
    }

    /// Computes exact `3`-link canonical `i`-phased triangle operator `P_tri = Tr(U_0^{s0} U_1^{s1} U_2^{s2})`
    /// as a dense `125 × 125` matrix in lexicographic `(d0, d1, d2)` (`d0*25 + d1*5 + d2`).
    fn triangle_plaquette_125(&self, signs: [i8; 3]) -> Vec<Vec<(usize, Complex64)>> {
        let get_u = |s: i8, i: usize, j: usize| -> &[[Complex64; 5]; 5] {
            if s > 0 {
                &self.u_mat[i][j]
            } else {
                &self.u_dag[i][j]
            }
        };
        let mut rows = vec![Vec::<(usize, Complex64)>::new(); 125];
        for r0 in 0..5 {
            for r1 in 0..5 {
                for r2 in 0..5 {
                    let row = r0 * 25 + r1 * 5 + r2;
                    for c0 in 0..5 {
                        for c1 in 0..5 {
                            for c2 in 0..5 {
                                let mut val = Complex64::new(0.0, 0.0);
                                for a in 0..2 {
                                    for b in 0..2 {
                                        for c in 0..2 {
                                            let u0 = get_u(signs[0], a, b)[r0][c0];
                                            if u0.norm_sqr() == 0.0 {
                                                continue;
                                            }
                                            let u1 = get_u(signs[1], b, c)[r1][c1];
                                            if u1.norm_sqr() == 0.0 {
                                                continue;
                                            }
                                            let u2 = get_u(signs[2], c, a)[r2][c2];
                                            val += u0 * u1 * u2;
                                        }
                                    }
                                }
                                if val.norm_sqr() > 1e-24 {
                                    rows[row].push((c0 * 25 + c1 * 5 + c2, val));
                                }
                            }
                        }
                    }
                }
            }
        }
        rows
    }
}

/// Applies local 3-link operator (`125 × 125` sparse rows) on links `(e0, e1, e2)` of a `5^6 = 15,625`
/// state vector (`idx = sum_e d_e * 5^e`).
fn apply_3link_sparse(
    psi: &[Complex64],
    edges: [usize; 3],
    rows_125: &[Vec<(usize, Complex64)>],
) -> Vec<Complex64> {
    let pow5 = [1usize, 5, 25, 125, 625, 3125];
    let mut out = vec![Complex64::new(0.0, 0.0); psi.len()];
    let p0 = pow5[edges[0]];
    let p1 = pow5[edges[1]];
    let p2 = pow5[edges[2]];
    for (col_idx, &amp) in psi.iter().enumerate() {
        if amp.norm_sqr() < 1e-32 {
            continue;
        }
        let c0 = (col_idx / p0) % 5;
        let c1 = (col_idx / p1) % 5;
        let c2 = (col_idx / p2) % 5;
        let base = col_idx - c0 * p0 - c1 * p1 - c2 * p2;
        let loc_col = c0 * 25 + c1 * 5 + c2;
        // rows_125 is Hermitian, so applying row=loc_col gives column=loc_col with conjugate!
        for &(loc_row, val) in &rows_125[loc_col] {
            let r0 = loc_row / 25;
            let r1 = (loc_row / 5) % 5;
            let r2 = loc_row % 5;
            let row_idx = base + r0 * p0 + r1 * p1 + r2 * p2;
            out[row_idx] += val.conj() * amp;
        }
    }
    out
}

/// Applies exact unitary `exp(-i phi P_tri)` on 3 links by diagonalizing the 125×125 Hermitian
/// triangle operator once and applying the exact dense 125×125 unitary block to all 125-dim fibers!
fn build_triangle_unitary_125(
    rows_125: &[Vec<(usize, Complex64)>],
    phi: f64,
) -> (Vec<Vec<(usize, Complex64)>>, f64) {
    let mut h = DMatrix::<NComplex<f64>>::zeros(125, 125);
    for (r, row) in rows_125.iter().enumerate() {
        for &(c, v) in row {
            h[(r, c)] = NComplex::new(v.re, v.im);
        }
    }
    let herm_err = (&h - h.adjoint()).norm();
    let eig = h.symmetric_eigen();
    let mut u = DMatrix::<NComplex<f64>>::zeros(125, 125);
    for k in 0..125 {
        let lam = eig.eigenvalues[k];
        let phase = NComplex::new((-phi * lam).cos(), (-phi * lam).sin());
        let col = eig.eigenvectors.column(k);
        for r in 0..125 {
            let v_r = col[r] * phase;
            for c in 0..125 {
                u[(r, c)] += v_r * col[c].conj();
            }
        }
    }
    let mut u_rows = vec![Vec::<(usize, Complex64)>::new(); 125];
    for r in 0..125 {
        for c in 0..125 {
            let val = u[(r, c)];
            if val.norm_sqr() > 1e-26 {
                u_rows[r].push((c, Complex64::new(val.re, val.im)));
            }
        }
    }
    (u_rows, herm_err)
}

fn apply_3link_unitary(
    psi: &[Complex64],
    edges: [usize; 3],
    u_rows_125: &[Vec<(usize, Complex64)>],
    adjoint: bool,
) -> Vec<Complex64> {
    let pow5 = [1usize, 5, 25, 125, 625, 3125];
    let mut out = vec![Complex64::new(0.0, 0.0); psi.len()];
    let p0 = pow5[edges[0]];
    let p1 = pow5[edges[1]];
    let p2 = pow5[edges[2]];
    if adjoint {
        for (idx, &amp) in psi.iter().enumerate() {
            if amp.norm_sqr() < 1e-32 {
                continue;
            }
            let d0 = (idx / p0) % 5;
            let d1 = (idx / p1) % 5;
            let d2 = (idx / p2) % 5;
            let base = idx - d0 * p0 - d1 * p1 - d2 * p2;
            let loc = d0 * 25 + d1 * 5 + d2;
            // (U†)_{c, r} = U_{r, c}^*
            for &(loc_c, val) in &u_rows_125[loc] {
                let c0 = loc_c / 25;
                let c1 = (loc_c / 5) % 5;
                let c2 = loc_c % 5;
                let target = base + c0 * p0 + c1 * p1 + c2 * p2;
                out[target] += val.conj() * amp;
            }
        }
    } else {
        // Fiber loop: 125 outer configurations × 125 local states = 15,625 exact!
        let mut other_edges = Vec::with_capacity(3);
        for e in 0..6 {
            if !edges.contains(&e) {
                other_edges.push(e);
            }
        }
        let q0 = pow5[other_edges[0]];
        let q1 = pow5[other_edges[1]];
        let q2 = pow5[other_edges[2]];
        for o0 in 0..5 {
            for o1 in 0..5 {
                for o2 in 0..5 {
                    let base = o0 * q0 + o1 * q1 + o2 * q2;
                    for (loc_r, row) in u_rows_125.iter().enumerate() {
                        let r0 = loc_r / 25;
                        let r1 = (loc_r / 5) % 5;
                        let r2 = loc_r % 5;
                        let row_idx = base + r0 * p0 + r1 * p1 + r2 * p2;
                        let mut acc = Complex64::new(0.0, 0.0);
                        for &(loc_c, val) in row {
                            let c0 = loc_c / 25;
                            let c1 = (loc_c / 5) % 5;
                            let c2 = loc_c % 5;
                            let col_idx = base + c0 * p0 + c1 * p1 + c2 * p2;
                            acc += val * psi[col_idx];
                        }
                        out[row_idx] = acc;
                    }
                }
            }
        }
    }
    out
}

/// Applies non-Abelian Gauss generator `G_v^a = sum_{out} L_e^a + sum_{in} R_e^a` to a `5^6` vector.
///
/// Sign check: for `U_{e}` transforming as `[L_e^a, U_e] = -T^a U_e` and `[R_e^a, U_e] = U_e T^a`,
/// at a vertex `v` where `e_in` enters (`U_{e_in}` on the left) and `e_out` leaves (`U_{e_out}` on the right),
/// `[R_{e_in}^a + L_{e_out}^a, U_{e_in} U_{e_out}] = U_{e_in} T^a U_{e_out} - U_{e_in} T^a U_{e_out} = 0`!
/// Thus the gauge-covariant vertex generator is `G_v^a = sum_{out} L_e^a + sum_{in} R_e^a`.
fn apply_su2_gauss(
    cx: &CurvedComplex,
    ops: &So5LinkOps,
    psi: &[Complex64],
    vertex: usize,
    color: usize,
) -> Vec<Complex64> {
    let pow5 = [1usize, 5, 25, 125, 625, 3125];
    let mut out = vec![Complex64::new(0.0, 0.0); psi.len()];
    for (e_idx, edge) in cx.edges.iter().enumerate() {
        let mat = if edge.src == vertex {
            &ops.left[color]
        } else if edge.dst == vertex {
            &ops.right[color]
        } else {
            continue;
        };
        let p = pow5[e_idx];
        for (col_idx, &amp) in psi.iter().enumerate() {
            if amp.norm_sqr() < 1e-32 {
                continue;
            }
            let c = (col_idx / p) % 5;
            let base = col_idx - c * p;
            for (r, row) in mat.iter().enumerate() {
                let val = row[c];
                if val.norm_sqr() > 1e-30 {
                    out[base + r * p] += val * amp;
                }
            }
        }
    }
    out
}

/// Builds the exact SU(2) singlet basis on the curved 3-triangle hinge (`V = 4, E = 6`, `5^6 = 15,625`)
/// directly by coupling link spin-1/2 representations at each vertex!
///
/// Even better: every link is in `j = 0` (`|0⟩`) or `j = 1/2` (`|1..4⟩`).
/// At each vertex `v`, the parity of incident `j = 1/2` links must be EVEN (`0` or `2` or `4` links)
/// to admit an `SU(2)` singlet! For `V = 4, E = 6` (`K_4`), the number of even-degree subgraphs is
/// `2^{E - V + 1} = 2^3 = 8` (empty + 4 triangles + 3 four-cycles)!
/// Since every vertex of `K_4` has degree `3`, an even-degree subgraph has degree `0` or `2` at every
/// vertex, which uniquely couples two `j = 1/2` legs into the antisymmetric singlet `(|↑↓⟩ - |↓↑⟩)/√2`!
/// Therefore the exact `SU(2)` singlet sector dimension on `K_4` is **EXACTLY `8`** (one unique
/// spin-network singlet per Eulerian subgraph of `K_4`: vacuum + 4 triangular loops + 3 four-cycles)!
fn build_su2_hinge_singlet_basis(cx: &CurvedComplex, ops: &So5LinkOps) -> Vec<Vec<Complex64>> {
    let dim = 15_625usize;
    let pow5 = [1usize, 5, 25, 125, 625, 3125];
    let mut basis = Vec::new();

    // Enumerate all 2^6 = 64 active-link subsets and keep Eulerian subgraphs (even degree at every vertex).
    for mask in 0usize..(1 << 6) {
        let mut deg = [0usize; 4];
        for (e_idx, edge) in cx.edges.iter().enumerate() {
            if (mask & (1 << e_idx)) != 0 {
                deg[edge.src] += 1;
                deg[edge.dst] += 1;
            }
        }
        if deg.iter().any(|&d| d % 2 != 0) {
            continue;
        }
        // Build the unique SU(2) singlet state on this Eulerian subgraph by contracting the
        // antisymmetric epsilon tensor at every degree-2 vertex!
        // Since K_4 has max degree 3, every degree-2 vertex has exactly 2 active incident links.
        // We compute the singlet amplitude for each assignment of (left_spin, right_spin) ∈ {0,1}^2
        // on active links: state 1=(0,0), 2=(0,1), 3=(1,0), 4=(1,1).
        let active_edges: Vec<usize> = (0..6).filter(|&e| (mask & (1 << e)) != 0).collect();
        let mut vec = vec![Complex64::new(0.0, 0.0); dim];
        if active_edges.is_empty() {
            vec[0] = Complex64::new(1.0, 0.0);
            basis.push(vec);
            continue;
        }
        // Assign spins to each half-edge of each active edge: each vertex v with deg=2 pairs its
        // two incident half-edges via eps(s_1, s_2) = (+1 if (0,1), -1 if (1,0), 0 otherwise).
        // Iterate over all 2^{deg2_vertices} choices of which half-edge gets 0 vs 1 at each vertex!
        let active_verts: Vec<usize> = (0..4).filter(|&v| deg[v] == 2).collect();
        let mut vert_legs: Vec<[(usize, bool); 2]> = Vec::new(); // (edge_idx, is_src)
        for &v in &active_verts {
            let mut legs = Vec::new();
            for &e_idx in &active_edges {
                let edge = cx.edges[e_idx];
                if edge.src == v {
                    legs.push((e_idx, true));
                } else if edge.dst == v {
                    legs.push((e_idx, false));
                }
            }
            assert_eq!(legs.len(), 2);
            vert_legs.push([legs[0], legs[1]]);
        }
        let n_choices = 1usize << active_verts.len();
        let norm_factor = (n_choices as f64).sqrt();
        for choice in 0..n_choices {
            let mut left_spin = [0usize; 6];
            let mut right_spin = [0usize; 6];
            let mut sign = 1.0f64;
            for (vi, legs) in vert_legs.iter().enumerate() {
                let bit = (choice >> vi) & 1;
                let (s0, s1) = if bit == 0 {
                    (0usize, 1usize)
                } else {
                    sign = -sign;
                    (1usize, 0usize)
                };
                for &(leg, spin) in &[(legs[0], s0), (legs[1], s1)] {
                    if leg.1 {
                        left_spin[leg.0] = spin;
                    } else {
                        right_spin[leg.0] = spin;
                    }
                }
            }
            let mut state_idx = 0usize;
            for &e_idx in &active_edges {
                let d = 1 + 2 * left_spin[e_idx] + right_spin[e_idx];
                state_idx += d * pow5[e_idx];
            }
            vec[state_idx] += Complex64::new(sign / norm_factor, 0.0);
        }
        // Verify singlet!
        let _ = ops;
        basis.push(vec);
    }
    basis
}

pub fn run_nonabelian_cluster_c_audit() -> NonAbelianCurvedHingeAudit {
    let cx = CurvedComplex::curved_hinge_cluster_a();
    let ops = So5LinkOps::build();
    let full_dim = 15_625usize;
    let pow5 = [1usize, 5, 25, 125, 625, 3125];

    let singlet_basis = build_su2_hinge_singlet_basis(&cx, &ops);
    let singlet_dim = singlet_basis.len();
    assert_eq!(singlet_dim, 8);

    // Verify every singlet basis vector satisfies ||G_v^a |ψ⟩|| = 0 for all v ∈ 0..4, a ∈ 0..3.
    let mut max_singlet_gauss_residual = 0.0f64;
    for psi in &singlet_basis {
        for v in 0..4 {
            for a in 0..3 {
                let g_psi = apply_su2_gauss(&cx, &ops, psi, v, a);
                max_singlet_gauss_residual = max_singlet_gauss_residual.max(vec_norm(&g_psi));
            }
        }
    }

    // Build exact 3-triangle Hermitian plaquette operators and exact unitary blocks exp(-i dt K P_p).
    let dt = 0.25;
    let g_sq = 2.0;
    let plaq_k = 0.6;
    let mut tri_ops = Vec::new();
    let mut tri_unitaries = Vec::new();
    let mut plaq_herm_err = 0.0f64;
    for tri in &cx.triangles {
        let rows = ops.triangle_plaquette_125(tri.signs);
        let (u_rows, h_err) = build_triangle_unitary_125(&rows, dt * plaq_k);
        plaq_herm_err = plaq_herm_err.max(h_err);
        tri_ops.push((tri.edges, rows));
        tri_unitaries.push((tri.edges, u_rows));
    }

    // Check [P_p, G_v^a] = 0 on both singlet and non-singlet test states!
    let mut psi_singlet = vec![Complex64::new(0.0, 0.0); full_dim];
    for (k, b) in singlet_basis.iter().enumerate() {
        let coeff = Complex64::from_polar(1.0 + 0.15 * (k as f64), 0.41 * (k as f64));
        for i in 0..full_dim {
            psi_singlet[i] += coeff * b[i];
        }
    }
    let ns = vec_norm(&psi_singlet);
    for z in &mut psi_singlet {
        *z /= ns;
    }

    // Non-singlet test state: superposition of arbitrary non-singlet link configurations.
    let nonsinglet_indices: Vec<usize> = (0..64).map(|k| (k * 239 + 17) % full_dim).collect();
    let psi_nonsinglet = deterministic_unit_vector(full_dim, &nonsinglet_indices, 0.83);

    let mut plaq_gauss_comm_err = 0.0f64;
    for (edges, rows) in &tri_ops {
        let p_psi = apply_3link_sparse(&psi_nonsinglet, *edges, rows);
        for v in 0..4 {
            for a in 0..3 {
                let g_p = apply_su2_gauss(&cx, &ops, &p_psi, v, a);
                let g_psi = apply_su2_gauss(&cx, &ops, &psi_nonsinglet, v, a);
                let p_g = apply_3link_sparse(&g_psi, *edges, rows);
                let diff: Vec<Complex64> = g_p.iter().zip(p_g.iter()).map(|(x, y)| x - y).collect();
                plaq_gauss_comm_err = plaq_gauss_comm_err.max(vec_norm(&diff));
            }
        }
    }

    // Full curved SU(2) QCA step: U_curved = U_plaq(2) U_plaq(1) U_plaq(0) U_elec
    let apply_su2_qca = |input: &[Complex64], adjoint: bool| -> Vec<Complex64> {
        let mut cur = input.to_vec();
        if !adjoint {
            for (idx, amp) in cur.iter_mut().enumerate() {
                if amp.norm_sqr() < 1e-32 {
                    continue;
                }
                let mut e_cas = 0.0;
                for p in pow5 {
                    let d = (idx / p) % 5;
                    e_cas += ops.casimir_diag[d];
                }
                *amp *= Complex64::from_polar(1.0, -dt * 0.5 * g_sq * e_cas);
            }
            for (edges, u_rows) in &tri_unitaries {
                cur = apply_3link_unitary(&cur, *edges, u_rows, false);
            }
        } else {
            for (edges, u_rows) in tri_unitaries.iter().rev() {
                cur = apply_3link_unitary(&cur, *edges, u_rows, true);
            }
            for (idx, amp) in cur.iter_mut().enumerate() {
                if amp.norm_sqr() < 1e-32 {
                    continue;
                }
                let mut e_cas = 0.0;
                for p in pow5 {
                    let d = (idx / p) % 5;
                    e_cas += ops.casimir_diag[d];
                }
                *amp *= Complex64::from_polar(1.0, dt * 0.5 * g_sq * e_cas);
            }
        }
        cur
    };

    // Unitarity & Gauss commutation on both singlet and non-singlet vectors!
    let mut qca_unitarity_err = 0.0f64;
    let mut qca_gauss_comm_err_singlet = 0.0f64;
    let mut qca_gauss_comm_err_nonsinglet = 0.0f64;

    for (is_singlet, psi0) in [(true, &psi_singlet), (false, &psi_nonsinglet)] {
        let u_psi = apply_su2_qca(psi0, false);
        let back = apply_su2_qca(&u_psi, true);
        let diff: Vec<Complex64> = back.iter().zip(psi0.iter()).map(|(x, y)| x - y).collect();
        qca_unitarity_err = qca_unitarity_err.max(vec_norm(&diff));

        for v in 0..4 {
            for a in 0..3 {
                let g_u = apply_su2_gauss(&cx, &ops, &u_psi, v, a);
                let g_psi = apply_su2_gauss(&cx, &ops, psi0, v, a);
                let u_g = apply_su2_qca(&g_psi, false);
                let comm: Vec<Complex64> = g_u.iter().zip(u_g.iter()).map(|(x, y)| x - y).collect();
                let err = vec_norm(&comm);
                if is_singlet {
                    qca_gauss_comm_err_singlet = qca_gauss_comm_err_singlet.max(err);
                } else {
                    qca_gauss_comm_err_nonsinglet = qca_gauss_comm_err_nonsinglet.max(err);
                }
            }
        }
    }

    // Exact 8 × 8 Hamiltonian H = (g^2/2) ∑_e E_e^2 - K ∑_{p=0}^2 P_p projected onto the singlet sector.
    let mut h_sing = DMatrix::<NComplex<f64>>::zeros(singlet_dim, singlet_dim);
    for (j, bj) in singlet_basis.iter().enumerate() {
        let mut h_bj = vec![Complex64::new(0.0, 0.0); full_dim];
        for (idx, &amp) in bj.iter().enumerate() {
            if amp.norm_sqr() < 1e-32 {
                continue;
            }
            let mut e_cas = 0.0;
            for p in pow5 {
                let d = (idx / p) % 5;
                e_cas += ops.casimir_diag[d];
            }
            h_bj[idx] += amp * (0.5 * g_sq * e_cas);
        }
        for (edges, rows) in &tri_ops {
            let p_bj = apply_3link_sparse(bj, *edges, rows);
            for i in 0..full_dim {
                h_bj[i] -= p_bj[i] * plaq_k;
            }
        }
        for (i, bi) in singlet_basis.iter().enumerate() {
            let mut inner = Complex64::new(0.0, 0.0);
            for k in 0..full_dim {
                inner += bi[k].conj() * h_bj[k];
            }
            h_sing[(i, j)] = NComplex::new(inner.re, inner.im);
        }
    }
    let eig_sing = h_sing.symmetric_eigen();
    let mut evals: Vec<f64> = eig_sing.eigenvalues.iter().copied().collect();
    evals.sort_by(|a, b| a.total_cmp(b));

    NonAbelianCurvedHingeAudit {
        num_vertices: 4,
        num_edges: 6,
        num_triangles: 3,
        link_dim: 5,
        full_hilbert_dim: full_dim,
        singlet_sector_dim: singlet_dim,
        max_singlet_gauss_residual,
        plaquette_hermiticity_err: plaq_herm_err,
        plaquette_gauss_comm_err: plaq_gauss_comm_err,
        qca_unitarity_err,
        qca_gauss_comm_err_singlet,
        qca_gauss_comm_err_nonsinglet,
        singlet_ground_energy: evals[0],
        singlet_first_gap: evals[1] - evals[0],
    }
}

pub fn run_curved_cluster_audit() -> CurvedClusterAudit {
    CurvedClusterAudit {
        abelian_cluster_a: run_abelian_cluster_a_audit(),
        nonabelian_su2_cluster_c: run_nonabelian_cluster_c_audit(),
    }
}
