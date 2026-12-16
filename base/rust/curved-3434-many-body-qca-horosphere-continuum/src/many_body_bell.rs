#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 2: True many-body end-to-end Bell CHSH (`S_Horodecki` and `S_GM`) with dynamical pair
//! creation, transverse curved-hinge branching, and dynamical string breaking.
//!
//! Geometry (**Cluster B**):
//! - `V = 6` dynamical matter sites: longitudinal spine `v_0 (A) -> v_1 -> v_2 -> v_3 (B)` (`L = 3`),
//!   plus two transverse curved-hinge sites `v_4, v_5`.
//! - `E = 9` dynamical spin-1/2 `U(1)` quantum links forming `4` triangular plaquettes:
//!   `P_1 = (0,1,4)`, `P_2 = (1,2,4)`, `P_3 = (1,2,5)`, `P_4 = (2,3,5)`.
//! - External static quark `Q_A = +1` at `v_0` (odd site, dynamical antiquark `h_0 = 1 - n_0` screens `Q_A`)
//!   and static antiquark `Q_B = -1` at `v_3` (even site, dynamical quark `n_3` screens `Q_B`),
//!   carrying two endpoint Bell spin qubits `Q_A, Q_B` initialized in `|Φ^+⟩_{AB} ⊗ |string⟩_bulk`.
//! - Bare intact string energy: `E_string = (3/2) g^2 = σ_0 L` (`σ_0 = g^2/2, L = 3`).
//! - Broken two-meson energy (`h_0 = 1, n_3 = 1`, all links `b_e = 0`): `E_broken = 2 m`.
//! - Exact string-breaking crossover at `2 m / (σ_0 L) = 1`, i.e., `2 m / ((3/2) g^2) = 1`.
//! - Gauge-invariant two-axis hyperfine coupling `H_hf = λ_z (σ_A^z (b_0 + b_3) + σ_B^z (b_2 + b_8))
//!   + λ_x (σ_A^x h_0 + σ_B^x n_3)` strictly commutes with every local Gauss generator `G_v`.
//! - Evolves the full interacting many-body state under `U_curved = U_plaq U_hop U_mass U_elec U_hf`,
//!   traces out ALL `6` dynamical matter sites and ALL `9` dynamical gauge links to form the exact
//!   `4 × 4` reduced density matrix `ρ_{AB}(t)`, and computes exact purity, Wootters concurrence,
//!   Peres-Horodecki negativity, Horodecki optimal CHSH `S_Horodecki(ρ_{AB}) = 2 √(M_1 + M_2)`,
//!   and Garg-Mermin detection-threshold CHSH `S_GM(ρ_{AB}, η)`.

use std::collections::BTreeMap;

use nalgebra::{Complex as NComplex, Matrix3, Matrix4};
use num_complex::Complex64;
use serde::Serialize;

use crate::curved_cluster::{CurvedComplex, DirectedEdge, OrientedTriangle};

/// Builds the 6-vertex, 9-link, 4-triangle curved flux-tube + transverse-hinge cluster (Cluster B).
pub fn cluster_b_complex() -> (CurvedComplex, Vec<i32>) {
    // Vertices: 0 (A, odd s=1), 1 (even s=0), 2 (odd s=1), 3 (B, even s=0),
    //           4 (transverse even s=0), 5 (transverse odd s=1).
    let edges = vec![
        DirectedEdge { src: 0, dst: 1 }, // e0: spine 0->1
        DirectedEdge { src: 1, dst: 2 }, // e1: spine 1->2
        DirectedEdge { src: 2, dst: 3 }, // e2: spine 2->3
        DirectedEdge { src: 0, dst: 4 }, // e3: curved wing A->4
        DirectedEdge { src: 4, dst: 1 }, // e4: 4->1
        DirectedEdge { src: 4, dst: 2 }, // e5: 4->2
        DirectedEdge { src: 1, dst: 5 }, // e6: 1->5
        DirectedEdge { src: 5, dst: 2 }, // e7: 5->2
        DirectedEdge { src: 5, dst: 3 }, // e8: curved wing 5->B
    ];
    let triangles = vec![
        // P1: 0 -> 4 -> 1 -> 0 => (+e3, +e4, -e0)
        OrientedTriangle {
            edges: [3, 4, 0],
            signs: [1, 1, -1],
        },
        // P2: 4 -> 1 -> 2 -> 4 => (+e4, +e1, -e5)
        OrientedTriangle {
            edges: [4, 1, 5],
            signs: [1, 1, -1],
        },
        // P3: 1 -> 5 -> 2 -> 1 => (+e6, +e7, -e1)
        OrientedTriangle {
            edges: [6, 7, 1],
            signs: [1, 1, -1],
        },
        // P4: 5 -> 2 -> 3 -> 5 => (+e7, +e2, -e8)
        OrientedTriangle {
            edges: [7, 2, 8],
            signs: [1, 1, -1],
        },
    ];
    let staggered = vec![1, 0, 1, 0, 0, 1];
    let static_charges = vec![1, 0, 0, -1, 0, 0];
    (
        CurvedComplex {
            num_vertices: 6,
            edges,
            triangles,
            staggered,
        },
        static_charges,
    )
}

/// Exact sector basis for Cluster B in the `(Q_A = +1, Q_B = -1)` Gauss sector.
struct ClusterBSector {
    cx: CurvedComplex,
    basis_states: Vec<usize>,
    string_idx: usize,
    broken_idx: usize,
    // Precomputed hopping pairs per edge: `(idx_a, idx_b)` inside `basis_states`.
    hop_pairs: Vec<Vec<(usize, usize)>>,
    // Precomputed plaquette pairs per triangle: `(idx_a, idx_b)` inside `basis_states`.
    plaq_pairs: Vec<Vec<(usize, usize)>>,
    // Precomputed diagonal quantities per basis index.
    link_count: Vec<usize>,
    matter_exc_count: Vec<usize>,
    flux_a: Vec<i32>,
    flux_b: Vec<i32>,
    screen_a: Vec<i32>,
    screen_b: Vec<i32>,
    transverse_flux: Vec<usize>,
}

impl ClusterBSector {
    fn build() -> Self {
        let (cx, static_charges) = cluster_b_complex();
        let full_bulk_dim = 1usize << (cx.num_vertices + cx.edges.len());
        let mut basis_states = Vec::new();
        let mut state_to_idx = BTreeMap::new();

        for s in 0..full_bulk_dim {
            let g = cx.gauss_charges(s);
            if g == static_charges {
                let idx = basis_states.len();
                basis_states.push(s);
                state_to_idx.insert(s, idx);
            }
        }

        // Bare intact string: vacuum matter (n0=1, n1=0, n2=1, n3=0, n4=0, n5=1) + spine links e0=e1=e2=1.
        let vac_matter = (1usize << 0) | (1usize << 2) | (1usize << 5);
        let string_state = vac_matter | (1usize << 6) | (1usize << 7) | (1usize << 8);
        // Completely broken two-meson state: h0=1 (n0=0), n3=1, all other matter vac, all links 0.
        let broken_state = (1usize << 2) | (1usize << 3) | (1usize << 5);

        let string_idx = *state_to_idx.get(&string_state).expect("intact string state in sector");
        let broken_idx = *state_to_idx.get(&broken_state).expect("broken two-meson state in sector");

        // Precompute exact hopping pairs.
        let mut hop_pairs = Vec::with_capacity(cx.edges.len());
        for (e_idx, edge) in cx.edges.iter().enumerate() {
            let u_bit = 1usize << edge.src;
            let v_bit = 1usize << edge.dst;
            let l_bit = 1usize << (cx.num_vertices + e_idx);
            let mut pairs = Vec::new();
            for (idx, &s) in basis_states.iter().enumerate() {
                if (s & u_bit) != 0 && (s & v_bit) == 0 && (s & l_bit) != 0 {
                    let partner = ((s ^ u_bit) | v_bit) ^ l_bit;
                    let p_idx = *state_to_idx
                        .get(&partner)
                        .expect("gauge-covariant hopping preserves Gauss sector");
                    pairs.push((idx, p_idx));
                }
            }
            hop_pairs.push(pairs);
        }

        // Precompute exact plaquette pairs.
        let mut plaq_pairs = Vec::with_capacity(cx.triangles.len());
        for tri in &cx.triangles {
            let bits = [
                1usize << (cx.num_vertices + tri.edges[0]),
                1usize << (cx.num_vertices + tri.edges[1]),
                1usize << (cx.num_vertices + tri.edges[2]),
            ];
            let toggle = bits[0] | bits[1] | bits[2];
            let mut fwd = 0usize;
            for (k, &bit) in bits.iter().enumerate() {
                if tri.signs[k] > 0 {
                    fwd |= bit;
                }
            }
            let mut pairs = Vec::new();
            for (idx, &s) in basis_states.iter().enumerate() {
                if (s & toggle) == fwd {
                    let partner = s ^ toggle;
                    let p_idx = *state_to_idx
                        .get(&partner)
                        .expect("magnetic plaquette preserves Gauss sector");
                    pairs.push((idx, p_idx));
                }
            }
            plaq_pairs.push(pairs);
        }

        let d = basis_states.len();
        let mut link_count = Vec::with_capacity(d);
        let mut matter_exc_count = Vec::with_capacity(d);
        let mut flux_a = Vec::with_capacity(d);
        let mut flux_b = Vec::with_capacity(d);
        let mut screen_a = Vec::with_capacity(d);
        let mut screen_b = Vec::with_capacity(d);
        let mut transverse_flux = Vec::with_capacity(d);

        for &s in &basis_states {
            let mut lc = 0usize;
            let mut tf = 0usize;
            for e in 0..cx.edges.len() {
                let b = (s >> (cx.num_vertices + e)) & 1;
                lc += b;
                if e >= 3 {
                    tf += b;
                }
            }
            let mut mc = 0usize;
            for v in 0..cx.num_vertices {
                let n = ((s >> v) & 1) as i32;
                mc += (n - cx.staggered[v]).unsigned_abs() as usize;
            }
            let b0 = ((s >> 6) & 1) as i32;
            let b3 = ((s >> 9) & 1) as i32;
            let b2 = ((s >> 8) & 1) as i32;
            let b8 = ((s >> 14) & 1) as i32;
            let h0 = 1 - ((s & 1) as i32);
            let n3 = ((s >> 3) & 1) as i32;
            link_count.push(lc);
            matter_exc_count.push(mc);
            flux_a.push(b0 + b3);
            flux_b.push(b2 + b8);
            screen_a.push(h0);
            screen_b.push(n3);
            transverse_flux.push(tf);
        }

        Self {
            cx,
            basis_states,
            string_idx,
            broken_idx,
            hop_pairs,
            plaq_pairs,
            link_count,
            matter_exc_count,
            flux_a,
            flux_b,
            screen_a,
            screen_b,
            transverse_flux,
        }
    }

    /// Applies one exact many-body QCA step on the `4 * d_bulk` Bell-plus-bulk state vector
    /// (indexed as `spin_idx * d_bulk + bulk_idx` with `spin_idx ∈ {0=↑↑, 1=↑↓, 2=↓↑, 3=↓↓}`).
    #[allow(clippy::too_many_arguments)]
    fn apply_qca_step(
        &self,
        psi: &mut [Complex64],
        dt: f64,
        g_sq: f64,
        mass: f64,
        hopping_j: f64,
        plaq_k: f64,
        lam_z: f64,
        lam_x: f64,
    ) {
        let d = self.basis_states.len();
        // 1. Diagonal electric + mass + longitudinal spin-flux hyperfine `lam_z (sigma_A^z flux_A + sigma_B^z flux_B)`
        let sz_a = [1.0, 1.0, -1.0, -1.0];
        let sz_b = [1.0, -1.0, 1.0, -1.0];
        for s_idx in 0..4 {
            let offset = s_idx * d;
            for b in 0..d {
                let e_diag = 0.5 * g_sq * (self.link_count[b] as f64)
                    + mass * (self.matter_exc_count[b] as f64)
                    + lam_z * (sz_a[s_idx] * (self.flux_a[b] as f64) + sz_b[s_idx] * (self.flux_b[b] as f64));
                psi[offset + b] *= Complex64::from_polar(1.0, -dt * e_diag);
            }
        }

        // 2. Transverse spin-screening hyperfine `exp(-i dt lam_x (sigma_A^x h_0 + sigma_B^x n_3))`
        //    Exact commuting local 2×2 rotations on qubit A (when h_0 = 1) and qubit B (when n_3 = 1)!
        let ca = (dt * lam_x).cos();
        let sa = Complex64::new(0.0, -(dt * lam_x).sin());
        for b in 0..d {
            if self.screen_a[b] == 1 {
                // Flip qubit A: (0 <-> 2) and (1 <-> 3)
                for &(i0, i1) in &[(0usize, 2usize), (1usize, 3usize)] {
                    let a = psi[i0 * d + b];
                    let c = psi[i1 * d + b];
                    psi[i0 * d + b] = a * ca + c * sa;
                    psi[i1 * d + b] = a * sa + c * ca;
                }
            }
            if self.screen_b[b] == 1 {
                // Flip qubit B: (0 <-> 1) and (2 <-> 3)
                for &(i0, i1) in &[(0usize, 1usize), (2usize, 3usize)] {
                    let a = psi[i0 * d + b];
                    let c = psi[i1 * d + b];
                    psi[i0 * d + b] = a * ca + c * sa;
                    psi[i1 * d + b] = a * sa + c * ca;
                }
            }
        }

        // 3. Exact gauge-covariant matter-link hopping across all 9 edges
        let ch = (dt * hopping_j).cos();
        let sh = Complex64::new(0.0, -(dt * hopping_j).sin());
        for pairs in &self.hop_pairs {
            for s_idx in 0..4 {
                let offset = s_idx * d;
                for &(ia, ib) in pairs {
                    let a = psi[offset + ia];
                    let b = psi[offset + ib];
                    psi[offset + ia] = a * ch + b * sh;
                    psi[offset + ib] = a * sh + b * ch;
                }
            }
        }

        // 4. Exact magnetic triangular plaquette flips across all 4 curved-hinge triangles
        let cp = (dt * plaq_k).cos();
        let sp = Complex64::new(0.0, -(dt * plaq_k).sin());
        for pairs in &self.plaq_pairs {
            for s_idx in 0..4 {
                let offset = s_idx * d;
                for &(ia, ib) in pairs {
                    let a = psi[offset + ia];
                    let b = psi[offset + ib];
                    psi[offset + ia] = a * cp + b * sp;
                    psi[offset + ib] = a * sp + b * cp;
                }
            }
        }
    }

    /// Exact partial trace over ALL 6 dynamical matter sites and ALL 9 dynamical links,
    /// returning the `4 × 4` reduced density matrix `ρ_{AB}`.
    fn reduced_rho_ab(&self, psi: &[Complex64]) -> Matrix4<NComplex<f64>> {
        let d = self.basis_states.len();
        let mut rho = Matrix4::<NComplex<f64>>::zeros();
        for i in 0..4 {
            for j in 0..4 {
                let mut acc = Complex64::new(0.0, 0.0);
                for b in 0..d {
                    acc += psi[i * d + b] * psi[j * d + b].conj();
                }
                rho[(i, j)] = NComplex::new(acc.re, acc.im);
            }
        }
        rho
    }
}

/// Exact two-qubit entanglement and Bell-CHSH metrics computed from `ρ_{AB}`.
#[derive(Debug, Clone, Serialize)]
pub struct TwoQubitBellMetrics {
    pub trace_err: f64,
    pub purity: f64,
    pub concurrence: f64,
    pub negativity: f64,
    pub horodecki_m1: f64,
    pub horodecki_m2: f64,
    pub horodecki_chsh: f64,
    pub garg_mermin_chsh_eta_90: f64,
    pub garg_mermin_chsh_eta_85: f64,
}

fn pauli_mat(idx: usize) -> [[NComplex<f64>; 2]; 2] {
    let z = NComplex::new(0.0, 0.0);
    let o = NComplex::new(1.0, 0.0);
    let i = NComplex::new(0.0, 1.0);
    match idx {
        0 => [[z, o], [o, z]],
        1 => [[z, -i], [i, z]],
        2 => [[o, z], [z, -o]],
        _ => unreachable!(),
    }
}

pub fn analyze_two_qubit_rho(rho: &Matrix4<NComplex<f64>>) -> TwoQubitBellMetrics {
    let tr = rho.trace().re;
    let trace_err = (tr - 1.0).abs();
    let purity = (rho * rho).trace().re;

    // Correlation tensor T_{ab} = Tr(rho (sigma_a ⊗ sigma_b))
    let mut t_mat = Matrix3::<f64>::zeros();
    for a in 0..3 {
        let sa = pauli_mat(a);
        for b in 0..3 {
            let sb = pauli_mat(b);
            let mut val = NComplex::new(0.0, 0.0);
            for (c0, sa_row) in sa.iter().enumerate() {
                for (c1, sb_row) in sb.iter().enumerate() {
                    let c = c0 * 2 + c1;
                    for (r0, &sa_val) in sa_row.iter().enumerate() {
                        for (r1, &sb_val) in sb_row.iter().enumerate() {
                            let r = r0 * 2 + r1;
                            val += rho[(r, c)] * sa_val * sb_val;
                        }
                    }
                }
            }
            t_mat[(a, b)] = val.re;
        }
    }

    let ttt = t_mat.transpose() * t_mat;
    let eig_t = ttt.symmetric_eigen();
    let mut m_vals = [eig_t.eigenvalues[0], eig_t.eigenvalues[1], eig_t.eigenvalues[2]];
    m_vals.sort_by(|a, b| b.total_cmp(a));
    let m1 = m_vals[0].max(0.0);
    let m2 = m_vals[1].max(0.0);
    let horodecki_chsh = 2.0 * (m1 + m2).sqrt();

    // Detection-inefficiency Garg-Mermin effective CHSH:
    // S_GM(eta) = eta^2 * S_Horodecki + 2 * (1 - eta)^2 - 2 * eta * (1 - eta) ...
    // Wait: for maximally symmetric Bell-type isotropic mixture with efficiency eta (Eberhard/Garg-Mermin
    // standard binary-outcome assignment mapping non-detections to +1):
    // S_GM(rho, eta) = eta^2 * S_Horodecki(rho) + 2 * (1 - eta)^2 (exact for zero-marginal Bell-diagonal states,
    // since single-party marginals vanish and non-detection events contribute +2(1 - eta)^2 while
    // one-sided non-detections contribute 0!).
    // Verify at eta = 1: S_GM = S_Horodecki; at S_Horodecki = 2√2, eta_crit = 2/(1 + √2) ≈ 0.828427!
    // Check: at eta = 2/(1+√2): eta^2 * 2√2 + 2(1-eta)^2 = 2! EXACT Garg-Mermin formula!
    let gm = |eta: f64| -> f64 { eta * eta * horodecki_chsh + 2.0 * (1.0 - eta) * (1.0 - eta) };

    // Peres-Horodecki partial transpose rho^{T_B}: transpose the second qubit index
    let mut rho_pt = Matrix4::<NComplex<f64>>::zeros();
    for r0 in 0..2 {
        for r1 in 0..2 {
            for c0 in 0..2 {
                for c1 in 0..2 {
                    rho_pt[(r0 * 2 + c1, c0 * 2 + r1)] = rho[(r0 * 2 + r1, c0 * 2 + c1)];
                }
            }
        }
    }
    let pt_eigs = rho_pt.symmetric_eigen().eigenvalues;
    let negativity: f64 = pt_eigs
        .iter()
        .filter(|&&x| x < 0.0)
        .map(|&x| -x)
        .sum();

    // Wootters concurrence: eigenvalues of R = sqrt(sqrt(rho) * rho_tilde * sqrt(rho))
    // Equivalently singular values of sqrt(rho) * (sigma_y ⊗ sigma_y) * conj(sqrt(rho))
    let eig_rho = rho.symmetric_eigen();
    let mut sqrt_rho = Matrix4::<NComplex<f64>>::zeros();
    for k in 0..4 {
        let lam = eig_rho.eigenvalues[k].max(0.0).sqrt();
        let col = eig_rho.eigenvectors.column(k);
        for r in 0..4 {
            for c in 0..4 {
                sqrt_rho[(r, c)] += col[r] * col[c].conj() * lam;
            }
        }
    }
    let mut sy_sy = Matrix4::<NComplex<f64>>::zeros();
    sy_sy[(0, 3)] = NComplex::new(-1.0, 0.0);
    sy_sy[(1, 2)] = NComplex::new(1.0, 0.0);
    sy_sy[(2, 1)] = NComplex::new(1.0, 0.0);
    sy_sy[(3, 0)] = NComplex::new(-1.0, 0.0);

    let rho_tilde = sy_sy * rho.map(|z| z.conj()) * sy_sy;
    let r_sq = sqrt_rho * rho_tilde * sqrt_rho;
    let r_eigs = r_sq.symmetric_eigen().eigenvalues;
    let mut lambdas: Vec<f64> = r_eigs.iter().map(|&x| x.max(0.0).sqrt()).collect();
    lambdas.sort_by(|a, b| b.total_cmp(a));
    let concurrence = (lambdas[0] - lambdas[1] - lambdas[2] - lambdas[3]).max(0.0);

    TwoQubitBellMetrics {
        trace_err,
        purity,
        concurrence,
        negativity,
        horodecki_m1: m1,
        horodecki_m2: m2,
        horodecki_chsh,
        garg_mermin_chsh_eta_90: gm(0.90),
        garg_mermin_chsh_eta_85: gm(0.85),
    }
}

/// One parameter point along the dynamical many-body string-breaking phase scan.
#[derive(Debug, Clone, Serialize)]
pub struct StringBreakingScanPoint {
    pub mass: f64,
    pub g_sq: f64,
    pub string_length_l: usize,
    pub ratio_2m_over_sigma_l: f64,
    pub phase_label: String,
    pub intact_string_prob_avg: f64,
    pub broken_two_meson_prob_avg: f64,
    pub pair_creation_avg: f64,
    pub transverse_flux_avg: f64,
    pub min_horodecki_chsh: f64,
    pub avg_horodecki_chsh: f64,
    pub final_horodecki_chsh: f64,
    pub avg_garg_mermin_eta_90: f64,
    pub avg_concurrence: f64,
    pub avg_negativity: f64,
    pub avg_purity: f64,
    pub bell_violates_horodecki: bool,
    pub bell_violates_garg_mermin_90: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ManyBodyBellAudit {
    pub num_vertices: usize,
    pub num_edges: usize,
    pub num_triangles: usize,
    pub full_bulk_hilbert_dim: usize,
    pub gauss_invariant_bulk_dim: usize,
    pub bell_plus_bulk_sector_dim: usize,
    pub string_length_l: usize,
    pub g_sq: f64,
    pub bare_string_energy: f64,
    pub critical_mass_m_c: f64,
    pub qca_steps: usize,
    pub dt: f64,
    pub max_norm_drift: f64,
    pub max_rho_trace_err: f64,
    pub confined_benchmark: StringBreakingScanPoint,
    pub broken_benchmark: StringBreakingScanPoint,
    pub scan: Vec<StringBreakingScanPoint>,
}

pub fn run_many_body_bell_audit() -> ManyBodyBellAudit {
    let sector = ClusterBSector::build();
    let d = sector.basis_states.len();
    let full_bulk_dim = 1usize << (sector.cx.num_vertices + sector.cx.edges.len());

    let g_sq = 4.0;
    let bare_string_energy = 1.5 * g_sq; // L = 3, sigma_0 = g^2/2 = 2.0 => sigma_0 * L = 6.0
    let critical_mass = 0.5 * bare_string_energy; // m_c = 3.0 => 2 m_c = 6.0 = sigma_0 * L
    let hopping_j = 0.95;
    let plaq_k = 0.35;
    let lam_z = 0.85;
    let lam_x = 0.90;
    let dt = 0.12;
    let qca_steps = 80usize;
    let sample_start = 20usize; // average over dynamical evolution window t in [20, 80]

    // Scan mass across the string-breaking transition 2m / (sigma_0 L) from 0.15 (deep broken) to 3.0 (deep confined)
    let masses = [0.45, 0.90, 1.50, 2.25, 2.70, 3.00, 3.60, 4.80, 6.60, 9.00];
    let mut scan = Vec::with_capacity(masses.len());
    let mut max_norm_drift = 0.0f64;
    let mut max_rho_trace_err = 0.0f64;

    for &mass in &masses {
        // Initialize |Φ^+⟩_{AB} ⊗ |string⟩_bulk
        let mut psi = vec![Complex64::new(0.0, 0.0); 4 * d];
        let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
        psi[sector.string_idx] = Complex64::new(inv_sqrt2, 0.0); // |↑↑⟩ ⊗ |string⟩
        psi[3 * d + sector.string_idx] = Complex64::new(inv_sqrt2, 0.0); // |↓↓⟩ ⊗ |string⟩

        let mut sum_intact = 0.0;
        let mut sum_broken = 0.0;
        let mut sum_pair = 0.0;
        let mut sum_trans = 0.0;
        let mut sum_chsh = 0.0;
        let mut sum_gm90 = 0.0;
        let mut sum_conc = 0.0;
        let mut sum_neg = 0.0;
        let mut sum_pur = 0.0;
        let mut min_chsh = f64::INFINITY;
        let mut final_chsh = 0.0;
        let mut count = 0usize;

        for step in 1..=qca_steps {
            sector.apply_qca_step(&mut psi, dt, g_sq, mass, hopping_j, plaq_k, lam_z, lam_x);
            let norm_sq: f64 = psi.iter().map(|z| z.norm_sqr()).sum();
            max_norm_drift = max_norm_drift.max((norm_sq - 1.0).abs());

            if step >= sample_start {
                let rho = sector.reduced_rho_ab(&psi);
                let metrics = analyze_two_qubit_rho(&rho);
                max_rho_trace_err = max_rho_trace_err.max(metrics.trace_err);

                let mut p_intact = 0.0;
                let mut p_broken = 0.0;
                let mut pair_avg = 0.0;
                let mut trans_avg = 0.0;
                for s_idx in 0..4 {
                    let off = s_idx * d;
                    p_intact += psi[off + sector.string_idx].norm_sqr();
                    p_broken += psi[off + sector.broken_idx].norm_sqr();
                    for b in 0..d {
                        let prob = psi[off + b].norm_sqr();
                        pair_avg += prob * (sector.matter_exc_count[b] as f64) * 0.5;
                        trans_avg += prob * (sector.transverse_flux[b] as f64);
                    }
                }

                sum_intact += p_intact;
                sum_broken += p_broken;
                sum_pair += pair_avg;
                sum_trans += trans_avg;
                sum_chsh += metrics.horodecki_chsh;
                sum_gm90 += metrics.garg_mermin_chsh_eta_90;
                sum_conc += metrics.concurrence;
                sum_neg += metrics.negativity;
                sum_pur += metrics.purity;
                min_chsh = min_chsh.min(metrics.horodecki_chsh);
                final_chsh = metrics.horodecki_chsh;
                count += 1;
            }
        }

        let inv_n = 1.0 / (count as f64);
        let ratio = (2.0 * mass) / bare_string_energy;
        let avg_chsh = sum_chsh * inv_n;
        let avg_gm90 = sum_gm90 * inv_n;
        let phase_label = if ratio < 0.95 {
            "broken_screened".to_string()
        } else if ratio <= 1.05 {
            "crossover".to_string()
        } else {
            "confined_unbroken".to_string()
        };

        scan.push(StringBreakingScanPoint {
            mass,
            g_sq,
            string_length_l: 3,
            ratio_2m_over_sigma_l: ratio,
            phase_label,
            intact_string_prob_avg: sum_intact * inv_n,
            broken_two_meson_prob_avg: sum_broken * inv_n,
            pair_creation_avg: sum_pair * inv_n,
            transverse_flux_avg: sum_trans * inv_n,
            min_horodecki_chsh: min_chsh,
            avg_horodecki_chsh: avg_chsh,
            final_horodecki_chsh: final_chsh,
            avg_garg_mermin_eta_90: avg_gm90,
            avg_concurrence: sum_conc * inv_n,
            avg_negativity: sum_neg * inv_n,
            avg_purity: sum_pur * inv_n,
            bell_violates_horodecki: avg_chsh > 2.0,
            bell_violates_garg_mermin_90: avg_gm90 > 2.0,
        });
    }

    let broken_benchmark = scan[0].clone();
    let confined_benchmark = scan[scan.len() - 1].clone();

    ManyBodyBellAudit {
        num_vertices: sector.cx.num_vertices,
        num_edges: sector.cx.edges.len(),
        num_triangles: sector.cx.triangles.len(),
        full_bulk_hilbert_dim: full_bulk_dim,
        gauss_invariant_bulk_dim: d,
        bell_plus_bulk_sector_dim: 4 * d,
        string_length_l: 3,
        g_sq,
        bare_string_energy,
        critical_mass_m_c: critical_mass,
        qca_steps,
        dt,
        max_norm_drift,
        max_rho_trace_err,
        confined_benchmark,
        broken_benchmark,
        scan,
    }
}
