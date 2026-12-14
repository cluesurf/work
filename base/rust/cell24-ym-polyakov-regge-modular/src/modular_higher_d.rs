//! Higher-dimensional (`2D A_2`, `3D D_3`, `4D D_4`) exact dense many-body modular Hamiltonian
//! locality (`K_A = -ln ρ_A`), Pauli-weight decomposition (`f_1, f_2, f_{≥3}`), Bisognano-Wichmann
//! local-Hamiltonian alignment, critical/gapless breakdown, and mid-spectrum chaotic scrambling.

use base::linalg::symmetric_eigen_sorted;
use serde::Serialize;

/// Exact finite lattice cluster built from integer root-lattice coordinates with exact bond distance.
#[derive(Clone, Debug)]
pub struct LatticeCluster {
    pub name: String,
    pub dimension: usize,
    pub bulk_coordination: usize,
    pub num_sites: usize,
    pub edges: Vec<[usize; 2]>,
    pub subsystem_a: Vec<usize>,
    pub mean_degree: f64,
    pub boundary_edges_a_to_b: usize,
    pub internal_edges_a: usize,
}

fn build_cluster_from_coords(
    name: &str,
    dimension: usize,
    bulk_coordination: usize,
    coords: &[[i64; 4]],
    bond_dist_sq: i64,
    subsystem_a: Vec<usize>,
) -> LatticeCluster {
    let n = coords.len();
    let mut edges = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            let d2: i64 = (0..4).map(|k| (coords[i][k] - coords[j][k]).pow(2)).sum();
            if d2 == bond_dist_sq {
                edges.push([i, j]);
            }
        }
    }
    let mean_degree = (2.0 * (edges.len() as f64)) / (n as f64);
    let mut boundary_edges_a_to_b = 0;
    let mut internal_edges_a = 0;
    for &[u, v] in &edges {
        let ua = subsystem_a.contains(&u);
        let va = subsystem_a.contains(&v);
        if ua && va {
            internal_edges_a += 1;
        } else if ua != va {
            boundary_edges_a_to_b += 1;
        }
    }
    LatticeCluster {
        name: name.to_string(),
        dimension,
        bulk_coordination,
        num_sites: n,
        edges,
        subsystem_a,
        mean_degree,
        boundary_edges_a_to_b,
        internal_edges_a,
    }
}

/// `2D A_2` triangular lattice cluster (`x + y + z = 0`, `w = 0`, nearest-neighbor `d^2 = 2`).
fn cluster_a2(num_sites: usize, n_a: usize) -> LatticeCluster {
    // Origin + 6 nearest neighbors + 3 outer shell sites forming contiguous triangles
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],   // 0: center (degree 6)
        [1, -1, 0, 0],  // 1
        [1, 0, -1, 0],  // 2
        [0, 1, -1, 0],  // 3
        [-1, 1, 0, 0],  // 4
        [-1, 0, 1, 0],  // 5
        [0, -1, 1, 0],  // 6
        [2, -1, -1, 0], // 7: outer triangle touching 1, 2
        [1, 1, -2, 0],  // 8: outer triangle touching 2, 3
        [-1, 2, -1, 0], // 9: outer triangle touching 3, 4
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("2d_a2_triangular", 2, 6, &all_coords[..num_sites], 2, sub_a)
}

/// `3D D_3` FCC root lattice cluster (`x + y + z ≡ 0 mod 2`, `w = 0`, nearest-neighbor `d^2 = 2`).
fn cluster_d3(num_sites: usize, n_a: usize) -> LatticeCluster {
    // Origin + 9 FCC nearest neighbors from {±e_i ± e_j}
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],  // 0: center
        [1, 1, 0, 0],  // 1
        [1, 0, 1, 0],  // 2
        [0, 1, 1, 0],  // 3
        [1, -1, 0, 0], // 4
        [1, 0, -1, 0], // 5
        [0, 1, -1, 0], // 6
        [-1, 1, 0, 0], // 7
        [-1, 0, 1, 0], // 8
        [0, -1, 1, 0], // 9
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("3d_d3_fcc", 3, 12, &all_coords[..num_sites], 2, sub_a)
}

/// `4D D_4` root lattice cluster (`∑ x_μ ≡ 0 mod 2`, nearest-neighbor `d^2 = 2`).
fn cluster_d4(num_sites: usize, n_a: usize) -> LatticeCluster {
    // Origin + 6 octahedral facet roots (1, ±1, 0, 0), (1, 0, ±1, 0), (1, 0, 0, ±1)
    // + 3 mutually adjacent roots (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],  // 0: center
        [1, 1, 0, 0],  // 1
        [1, 0, 1, 0],  // 2
        [1, 0, 0, 1],  // 3
        [1, -1, 0, 0], // 4
        [1, 0, -1, 0], // 5
        [1, 0, 0, -1], // 6
        [0, 1, 1, 0],  // 7
        [0, 1, 0, 1],  // 8
        [0, 0, 1, 1],  // 9
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("4d_d4_root", 4, 24, &all_coords[..num_sites], 2, sub_a)
}

/// Builds exact dense real symmetric `2^N × 2^N` Hamiltonian:
/// `H = -h_x ∑ X_i - h_z ∑ Z_i - J ∑_{(i,j)∈E} (Z_i Z_j + η_{XY} (X_i X_j + Y_i Y_j))`.
fn build_dense_hamiltonian(
    cluster: &LatticeCluster,
    j_coupling: f64,
    h_x: f64,
    h_z: f64,
    eta_xy: f64,
) -> Vec<f64> {
    let n = cluster.num_sites;
    let dim = 1_usize << n;
    let mut h = vec![0.0_f64; dim * dim];

    for s in 0..dim {
        // Diagonal terms: -h_z ∑ Z_i - J ∑ Z_i Z_j
        let mut diag = 0.0_f64;
        for i in 0..n {
            let zi = if (s >> i) & 1 == 0 { 1.0 } else { -1.0 };
            diag -= h_z * zi;
        }
        for &[u, v] in &cluster.edges {
            let zu = if (s >> u) & 1 == 0 { 1.0 } else { -1.0 };
            let zv = if (s >> v) & 1 == 0 { 1.0 } else { -1.0 };
            diag -= j_coupling * zu * zv;
        }
        h[s * dim + s] += diag;

        // Transverse field: -h_x ∑ X_i
        if h_x != 0.0 {
            for i in 0..n {
                let t = s ^ (1_usize << i);
                h[s * dim + t] -= h_x;
            }
        }

        // Spin-flip XX + YY = 2 (σ^+ σ^- + σ^- σ^+) on opposite spins
        if j_coupling != 0.0 && eta_xy != 0.0 {
            let flip_amp = -2.0 * j_coupling * eta_xy;
            for &[u, v] in &cluster.edges {
                let bu = (s >> u) & 1;
                let bv = (s >> v) & 1;
                if bu != bv {
                    let t = s ^ (1_usize << u) ^ (1_usize << v);
                    h[s * dim + t] += flip_amp;
                }
            }
        }
    }
    h
}

/// Computes exact reduced density matrix `ρ_A = Tr_B |ψ⟩⟨ψ|` for a normalized real state `psi`
/// (`subsystem_a` assumed to be `0..n_a`).
fn reduced_density_matrix(n: usize, n_a: usize, psi: &[f64]) -> Vec<f64> {
    let dim_a = 1_usize << n_a;
    let dim_b = 1_usize << (n - n_a);
    let mut rho = vec![0.0_f64; dim_a * dim_a];

    for b in 0..dim_b {
        let base_b = b << n_a;
        for a1 in 0..dim_a {
            let v1 = psi[base_b | a1];
            for a2 in 0..dim_a {
                rho[a1 * dim_a + a2] += v1 * psi[base_b | a2];
            }
        }
    }
    rho
}

#[derive(Debug, Clone, Serialize)]
pub struct ModularLocalityMetrics {
    pub entanglement_entropy_s_a: f64,
    pub rho_min_eigenvalue: f64,
    pub rho_max_eigenvalue: f64,
    pub clipped_schmidt_count: usize,
    pub f_1_body: f64,
    pub f_2_body: f64,
    pub f_ge_3_body: f64,
    pub parseval_residual: f64,
    pub odd_y_max_coeff: f64,
    pub bisognano_wichmann_local_alignment: f64,
    pub traceless_modular_frob_norm: f64,
}

/// Computes exact `K_A = -ln ρ_A`, full Pauli-weight fractions `(f_1, f_2, f_{≥3})`, Parseval
/// completeness residual, and Bisognano-Wichmann local-Hamiltonian alignment.
fn analyze_modular_hamiltonian(
    cluster: &LatticeCluster,
    rho_a: &[f64],
    h_x: f64,
    h_z: f64,
    eta_xy: f64,
) -> ModularLocalityMetrics {
    let n_a = cluster.subsystem_a.len();
    let dim_a = 1_usize << n_a;
    let (eigs, vecs) = symmetric_eigen_sorted(dim_a, rho_a);

    let floor = 1e-13_f64;
    let mut clipped = 0_usize;
    let mut entropy = 0.0_f64;
    let mut k_eigs = Vec::with_capacity(dim_a);
    for &lam in &eigs {
        if lam > 1e-15 {
            entropy -= lam * lam.ln();
        }
        if lam < floor {
            clipped += 1;
            k_eigs.push(-floor.ln());
        } else {
            k_eigs.push(-lam.ln());
        }
    }

    // Reconstruct K_A = ∑_m (-ln λ_m) |u_m⟩⟨u_m|
    let mut k_mat = vec![0.0_f64; dim_a * dim_a];
    for m in 0..dim_a {
        let km = k_eigs[m];
        for r in 0..dim_a {
            let ur = vecs[r * dim_a + m];
            for c in 0..dim_a {
                k_mat[r * dim_a + c] += km * ur * vecs[c * dim_a + m];
            }
        }
    }

    // Traceless part K̃_A = K_A - (Tr K_A / dim_a) I
    let trace_k: f64 = (0..dim_a).map(|i| k_mat[i * dim_a + i]).sum();
    let shift = trace_k / (dim_a as f64);
    for i in 0..dim_a {
        k_mat[i * dim_a + i] -= shift;
    }

    let frob_sq_norm: f64 = k_mat.iter().map(|v| v * v).sum::<f64>() / (dim_a as f64);

    // Exact full Pauli decomposition over all 4^{n_a} - 1 non-identity Pauli strings!
    // Encode Pauli string p ∈ 1..(1 << (2 * n_a)) with 2 bits per qubit:
    //   0 => I, 1 => X, 2 => Y, 3 => Z
    let total_paulis = 1_usize << (2 * n_a);
    let mut w1_sq = 0.0_f64;
    let mut w2_sq = 0.0_f64;
    let mut w3p_sq = 0.0_f64;
    let mut odd_y_max = 0.0_f64;

    // Also record coefficients of local Hamiltonian basis terms inside A for BW alignment:
    //   Single-site h_i = -h_x X_i - h_z Z_i
    //   Edge term h_{ij} = -Z_i Z_j - eta_xy (X_i X_j + Y_i Y_j)
    let mut coeff_x = vec![0.0_f64; n_a];
    let mut coeff_z = vec![0.0_f64; n_a];
    let mut coeff_xx = vec![vec![0.0_f64; n_a]; n_a];
    let mut coeff_yy = vec![vec![0.0_f64; n_a]; n_a];
    let mut coeff_zz = vec![vec![0.0_f64; n_a]; n_a];

    for p in 1..total_paulis {
        let mut weight = 0_usize;
        let mut y_count = 0_usize;
        let mut x_mask = 0_usize; // bits flipped (X or Y)
        let mut z_mask = 0_usize; // bits carrying Z phase (Y or Z)
        let mut y_mask = 0_usize; // bits carrying Y

        for q in 0..n_a {
            let code = (p >> (2 * q)) & 3;
            if code != 0 {
                weight += 1;
            }
            if code == 1 || code == 2 {
                x_mask |= 1_usize << q;
            }
            if code == 2 || code == 3 {
                z_mask |= 1_usize << q;
            }
            if code == 2 {
                y_mask |= 1_usize << q;
                y_count += 1;
            }
        }

        // Action of P on basis state |s⟩:
        //   P |s⟩ = i^{y_count} (-1)^{popcount(s & z_mask)} |s ^ x_mask⟩
        // Wait: check Y |0⟩ = i |1⟩ (bit 0 => +i), Y |1⟩ = -i |0⟩ (bit 1 => -i = i * (-1))!
        // And Z |0⟩ = |0⟩, Z |1⟩ = -|1⟩!
        // YES! So for every qubit:
        //   code 0 (I): factor 1
        //   code 1 (X): flips bit, factor 1
        //   code 2 (Y): flips bit, factor i * (-1)^{bit}
        //   code 3 (Z): keeps bit, factor (-1)^{bit}
        // Therefore Tr(P K̃) = ∑_s ⟨s| P |s^x_mask⟩ K̃[s^x_mask, s]
        //   = i^{y_count} ∑_s (-1)^{popcount((s ^ x_mask) & z_mask)} K̃[s ^ x_mask, s]
        // (and since K̃ is real symmetric, odd y_count gives 0 identically!).
        let mut raw_sum = 0.0_f64;
        for s in 0..dim_a {
            let t = s ^ x_mask;
            let sign_bits = (t & z_mask).count_ones();
            let sign = if sign_bits % 2 == 0 { 1.0 } else { -1.0 };
            raw_sum += sign * k_mat[t * dim_a + s];
        }
        let coeff = raw_sum / (dim_a as f64);
        if y_count % 2 == 1 {
            odd_y_max = odd_y_max.max(coeff.abs());
            continue;
        }
        // i^{2 m} = (-1)^m
        let phase_sign = if (y_count / 2) % 2 == 0 { 1.0 } else { -1.0 };
        let c_real = phase_sign * coeff;
        let c2 = c_real * c_real;

        match weight {
            1 => {
                w1_sq += c2;
                // Identify site & Pauli type
                for q in 0..n_a {
                    let code = (p >> (2 * q)) & 3;
                    if code == 1 {
                        coeff_x[q] = c_real;
                    } else if code == 3 {
                        coeff_z[q] = c_real;
                    }
                }
            }
            2 => {
                w2_sq += c2;
                let mut qs = [0_usize; 2];
                let mut cs = [0_usize; 2];
                let mut idx = 0;
                for q in 0..n_a {
                    let code = (p >> (2 * q)) & 3;
                    if code != 0 {
                        qs[idx] = q;
                        cs[idx] = code;
                        idx += 1;
                    }
                }
                if cs[0] == 1 && cs[1] == 1 {
                    coeff_xx[qs[0]][qs[1]] = c_real;
                } else if cs[0] == 2 && cs[1] == 2 {
                    coeff_yy[qs[0]][qs[1]] = c_real;
                } else if cs[0] == 3 && cs[1] == 3 {
                    coeff_zz[qs[0]][qs[1]] = c_real;
                }
            }
            _ => {
                w3p_sq += c2;
            }
        }
        let _ = y_mask;
    }

    let sum_sq = w1_sq + w2_sq + w3p_sq;
    let parseval_res = (sum_sq - frob_sq_norm).abs();

    // Exact Bisognano-Wichmann local-Hamiltonian projection weight:
    // Each local operator h_i = -h_x X_i - h_z Z_i has HS norm^2 = h_x^2 + h_z^2,
    // and inner product with K̃_A is -h_x c_{X_i} - h_z c_{Z_i}.
    // Each edge operator h_{ij} = -Z_i Z_j - eta_xy (X_i X_j + Y_i Y_j) on (i,j) ⊂ A has
    // HS norm^2 = 1 + 2 eta_xy^2, and inner product -c_{Z_i Z_j} - eta_xy (c_{X_i X_j} + c_{Y_i Y_j}).
    // All these operators are mutually HS-orthogonal!
    let mut bw_proj_sq = 0.0_f64;
    let site_norm_sq = h_x * h_x + h_z * h_z;
    if site_norm_sq > 1e-14 {
        for q in 0..n_a {
            let dot = -h_x * coeff_x[q] - h_z * coeff_z[q];
            bw_proj_sq += (dot * dot) / site_norm_sq;
        }
    }
    let edge_norm_sq = 1.0 + 2.0 * eta_xy * eta_xy;
    for &[u, v] in &cluster.edges {
        if u < n_a && v < n_a {
            let a = u.min(v);
            let b = u.max(v);
            let dot = -coeff_zz[a][b] - eta_xy * (coeff_xx[a][b] + coeff_yy[a][b]);
            bw_proj_sq += (dot * dot) / edge_norm_sq;
        }
    }
    let bw_align = if sum_sq > 1e-15 {
        (bw_proj_sq / sum_sq).clamp(0.0, 1.0).sqrt()
    } else {
        0.0
    };

    ModularLocalityMetrics {
        entanglement_entropy_s_a: entropy,
        rho_min_eigenvalue: eigs[0],
        rho_max_eigenvalue: *eigs.last().unwrap(),
        clipped_schmidt_count: clipped,
        f_1_body: w1_sq / sum_sq,
        f_2_body: w2_sq / sum_sq,
        f_ge_3_body: w3p_sq / sum_sq,
        parseval_residual: parseval_res,
        odd_y_max_coeff: odd_y_max,
        bisognano_wichmann_local_alignment: bw_align,
        traceless_modular_frob_norm: sum_sq.sqrt(),
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct CouplingSweepRow {
    pub j_coupling: f64,
    pub spectral_gap_delta: f64,
    pub ratio_j_over_delta: f64,
    pub effective_cluster_param_z_j_over_delta: f64,
    pub ground_state: ModularLocalityMetrics,
}

#[derive(Debug, Clone, Serialize)]
pub struct LatticeModularReport {
    pub lattice_name: String,
    pub dimension: usize,
    pub bulk_coordination: usize,
    pub num_sites: usize,
    pub num_edges: usize,
    pub mean_degree: f64,
    pub subsystem_a_size: usize,
    pub internal_edges_a: usize,
    pub boundary_edges_a_to_b: usize,
    pub gapped_to_critical_sweep: Vec<CouplingSweepRow>,
    pub critical_xxz_gapless_delta: f64,
    pub critical_xxz_gapless_control: ModularLocalityMetrics,
    pub mid_spectrum_chaotic_eigenvalue: f64,
    pub mid_spectrum_chaotic_control: ModularLocalityMetrics,
}

#[derive(Debug, Clone, Serialize)]
pub struct TenQubitCrossCheckRow {
    pub lattice_name: String,
    pub dimension: usize,
    pub num_sites: usize,
    pub subsystem_a_size: usize,
    pub gapped_j008_delta: f64,
    pub gapped_j008_f_ge_3: f64,
    pub gapped_j008_bw_alignment: f64,
    pub mid_spectrum_chaotic_f_ge_3: f64,
    pub mid_spectrum_chaotic_s_a: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HigherDModularAuditReport {
    pub h_x: f64,
    pub h_z: f64,
    pub eta_xy: f64,
    pub exact_haar_gue_f_ge_3_n4: f64,
    pub exact_haar_goe_f_ge_3_n4: f64,
    pub exact_haar_gue_f_ge_3_n5: f64,
    pub exact_haar_goe_f_ge_3_n5: f64,
    pub lattices_9q_na4: Vec<LatticeModularReport>,
    pub ten_qubit_na5_crosscheck: Vec<TenQubitCrossCheckRow>,
}

fn audit_single_lattice_9q(
    cluster: &LatticeCluster,
    h_x: f64,
    h_z: f64,
    eta_xy: f64,
) -> LatticeModularReport {
    let n = cluster.num_sites;
    let n_a = cluster.subsystem_a.len();
    let dim = 1_usize << n;

    let js = [0.04, 0.08, 0.15, 0.25, 0.40, 0.65, 1.00];
    let mut sweep = Vec::with_capacity(js.len());

    let mut mid_eig_val = 0.0_f64;
    let mut mid_metrics: Option<ModularLocalityMetrics> = None;

    for &j_val in &js {
        let h_mat = build_dense_hamiltonian(cluster, j_val, h_x, h_z, eta_xy);
        let (eigs, vecs) = symmetric_eigen_sorted(dim, &h_mat);
        let delta = eigs[1] - eigs[0];
        let psi0: Vec<f64> = (0..dim).map(|r| vecs[r * dim]).collect();
        let rho0 = reduced_density_matrix(n, n_a, &psi0);
        let m0 = analyze_modular_hamiltonian(cluster, &rho0, h_x, h_z, eta_xy);

        sweep.push(CouplingSweepRow {
            j_coupling: j_val,
            spectral_gap_delta: delta,
            ratio_j_over_delta: j_val / delta,
            effective_cluster_param_z_j_over_delta: cluster.mean_degree * j_val / delta,
            ground_state: m0,
        });

        // At J = 0.65 (strongly interacting non-integrable regime), audit mid-spectrum chaotic eigenstate
        if (j_val - 0.65).abs() < 1e-9 {
            let mid_idx = dim / 2;
            mid_eig_val = eigs[mid_idx];
            let psi_mid: Vec<f64> = (0..dim).map(|r| vecs[r * dim + mid_idx]).collect();
            let rho_mid = reduced_density_matrix(n, n_a, &psi_mid);
            mid_metrics = Some(analyze_modular_hamiltonian(cluster, &rho_mid, h_x, h_z, eta_xy));
        }
    }

    // Gapless / critical negative control: antiferromagnetic Heisenberg/XXZ (J = -1.0, eta_xy = 1.0,
    // tiny symmetry-breaking h_x = 0.02, h_z = 0.01 so ground state is unique with near-vanishing gap!)
    let h_gapless = build_dense_hamiltonian(cluster, -1.0, 0.02, 0.01, 1.0);
    let (eigs_g, vecs_g) = symmetric_eigen_sorted(dim, &h_gapless);
    let delta_gapless = eigs_g[1] - eigs_g[0];
    let psi_g: Vec<f64> = (0..dim).map(|r| vecs_g[r * dim]).collect();
    let rho_g = reduced_density_matrix(n, n_a, &psi_g);
    let m_gapless = analyze_modular_hamiltonian(cluster, &rho_g, 0.02, 0.01, 1.0);

    LatticeModularReport {
        lattice_name: cluster.name.clone(),
        dimension: cluster.dimension,
        bulk_coordination: cluster.bulk_coordination,
        num_sites: cluster.num_sites,
        num_edges: cluster.edges.len(),
        mean_degree: cluster.mean_degree,
        subsystem_a_size: n_a,
        internal_edges_a: cluster.internal_edges_a,
        boundary_edges_a_to_b: cluster.boundary_edges_a_to_b,
        gapped_to_critical_sweep: sweep,
        critical_xxz_gapless_delta: delta_gapless,
        critical_xxz_gapless_control: m_gapless,
        mid_spectrum_chaotic_eigenvalue: mid_eig_val,
        mid_spectrum_chaotic_control: mid_metrics.expect("mid-spectrum chaotic state"),
    }
}

pub fn run_higher_d_modular_audit(smoke: bool) -> HigherDModularAuditReport {
    let h_x = 1.0_f64;
    let h_z = 0.25_f64;
    let eta_xy = 0.20_f64;

    let clusters_9 = [cluster_a2(9, 4), cluster_d3(9, 4), cluster_d4(9, 4)];
    let mut lattices_9q_na4 = Vec::with_capacity(3);
    for c in &clusters_9 {
        lattices_9q_na4.push(audit_single_lattice_9q(c, h_x, h_z, eta_xy));
    }

    // 10-qubit (dim = 1024, n_A = 5, 1023 Pauli strings) cross-check in full mode
    let mut ten_qubit_na5_crosscheck = Vec::new();
    if !smoke {
        let clusters_10 = [cluster_a2(10, 5), cluster_d3(10, 5), cluster_d4(10, 5)];
        for c in &clusters_10 {
            let dim = 1_usize << 10;
            // Gapped point J = 0.08
            let h_gap = build_dense_hamiltonian(c, 0.08, h_x, h_z, eta_xy);
            let (eg, vg) = symmetric_eigen_sorted(dim, &h_gap);
            let psi_g: Vec<f64> = (0..dim).map(|r| vg[r * dim]).collect();
            let rho_g = reduced_density_matrix(10, 5, &psi_g);
            let mg = analyze_modular_hamiltonian(c, &rho_g, h_x, h_z, eta_xy);

            // Mid-spectrum chaotic point J = 0.65
            let h_ch = build_dense_hamiltonian(c, 0.65, h_x, h_z, eta_xy);
            let (_ec, vc) = symmetric_eigen_sorted(dim, &h_ch);
            let mid_idx = dim / 2;
            let psi_m: Vec<f64> = (0..dim).map(|r| vc[r * dim + mid_idx]).collect();
            let rho_m = reduced_density_matrix(10, 5, &psi_m);
            let mm = analyze_modular_hamiltonian(c, &rho_m, h_x, h_z, eta_xy);

            ten_qubit_na5_crosscheck.push(TenQubitCrossCheckRow {
                lattice_name: c.name.clone(),
                dimension: c.dimension,
                num_sites: 10,
                subsystem_a_size: 5,
                gapped_j008_delta: eg[1] - eg[0],
                gapped_j008_f_ge_3: mg.f_ge_3_body,
                gapped_j008_bw_alignment: mg.bisognano_wichmann_local_alignment,
                mid_spectrum_chaotic_f_ge_3: mm.f_ge_3_body,
                mid_spectrum_chaotic_s_a: mm.entanglement_entropy_s_a,
            });
        }
    }

    HigherDModularAuditReport {
        h_x,
        h_z,
        eta_xy,
        exact_haar_gue_f_ge_3_n4: 63.0 / 85.0,
        exact_haar_goe_f_ge_3_n4: 97.0 / 135.0,
        exact_haar_gue_f_ge_3_n5: 306.0 / 341.0,
        exact_haar_goe_f_ge_3_n5: 467.0 / 527.0,
        lattices_9q_na4,
        ten_qubit_na5_crosscheck,
    }
}
