//! Higher-dimensional (`2D A_2`, `3D D_3`, `4D D_4`) exact dense many-body modular Hamiltonian
//! locality (`K_A = -ln ρ_A`) for thermal Gibbs states, `T = 0` gapped-to-critical ground states,
//! and mid-spectrum chaotic eigenstates with exact Pauli-weight decomposition (`f_1, f_2, f_{≥3}`)
//! and Bisognano-Wichmann / local-Hamiltonian alignment.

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
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],
        [1, -1, 0, 0],
        [1, 0, -1, 0],
        [0, 1, -1, 0],
        [-1, 1, 0, 0],
        [-1, 0, 1, 0],
        [0, -1, 1, 0],
        [2, -1, -1, 0],
        [1, 1, -2, 0],
        [-1, 2, -1, 0],
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("2d_a2_triangular", 2, 6, &all_coords[..num_sites], 2, sub_a)
}

/// `3D D_3` FCC root lattice cluster (`x + y + z ≡ 0 mod 2`, `w = 0`, nearest-neighbor `d^2 = 2`).
fn cluster_d3(num_sites: usize, n_a: usize) -> LatticeCluster {
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [0, 1, 1, 0],
        [1, -1, 0, 0],
        [1, 0, -1, 0],
        [0, 1, -1, 0],
        [-1, 1, 0, 0],
        [-1, 0, 1, 0],
        [0, -1, 1, 0],
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("3d_d3_fcc", 3, 12, &all_coords[..num_sites], 2, sub_a)
}

/// `4D D_4` root lattice cluster (`∑ x_μ ≡ 0 mod 2`, nearest-neighbor `d^2 = 2`).
fn cluster_d4(num_sites: usize, n_a: usize) -> LatticeCluster {
    let all_coords: [[i64; 4]; 10] = [
        [0, 0, 0, 0],
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [1, 0, 0, 1],
        [1, -1, 0, 0],
        [1, 0, -1, 0],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, 0, 1],
        [0, 0, 1, 1],
    ];
    let sub_a: Vec<usize> = (0..n_a).collect();
    build_cluster_from_coords("4d_d4_root", 4, 24, &all_coords[..num_sites], 2, sub_a)
}

/// Builds exact dense real symmetric `2^N × 2^N` Hamiltonian with optional deterministic
/// site-dependent longitudinal field `h_z_site[i]` (used to break cluster reflection degeneracy
/// in the mid-spectrum chaotic eigenstate negative control; zero PRNG).
fn build_dense_hamiltonian_sites(
    cluster: &LatticeCluster,
    j_coupling: f64,
    h_x: f64,
    h_z_sites: &[f64],
    eta_xy: f64,
) -> Vec<f64> {
    let n = cluster.num_sites;
    let dim = 1_usize << n;
    let mut h = vec![0.0_f64; dim * dim];

    for s in 0..dim {
        let mut diag = 0.0_f64;
        for i in 0..n {
            let zi = if (s >> i) & 1 == 0 { 1.0 } else { -1.0 };
            diag -= h_z_sites[i] * zi;
        }
        for &[u, v] in &cluster.edges {
            let zu = if (s >> u) & 1 == 0 { 1.0 } else { -1.0 };
            let zv = if (s >> v) & 1 == 0 { 1.0 } else { -1.0 };
            diag -= j_coupling * zu * zv;
        }
        h[s * dim + s] += diag;

        if h_x != 0.0 {
            for i in 0..n {
                let t = s ^ (1_usize << i);
                h[s * dim + t] -= h_x;
            }
        }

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

/// Uniform-field wrapper for `build_dense_hamiltonian_sites`.
fn build_dense_hamiltonian(
    cluster: &LatticeCluster,
    j_coupling: f64,
    h_x: f64,
    h_z: f64,
    eta_xy: f64,
) -> Vec<f64> {
    let hz_vec = vec![h_z; cluster.num_sites];
    build_dense_hamiltonian_sites(cluster, j_coupling, h_x, &hz_vec, eta_xy)
}

/// Pure-state reduced density matrix `ρ_A = Tr_B |ψ⟩⟨ψ|`.
fn reduced_density_matrix_pure(n: usize, n_a: usize, psi: &[f64]) -> Vec<f64> {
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

/// Exact thermal Gibbs reduced density matrix `ρ_A(β) = Tr_B(e^{-β H} / Z)` from full spectrum
/// `(eigs, vecs)` (exact over all `2^N` eigenstates, zero clipping!).
fn reduced_density_matrix_gibbs(
    n: usize,
    n_a: usize,
    beta: f64,
    eigs: &[f64],
    vecs: &[f64],
) -> Vec<f64> {
    let dim = 1_usize << n;
    let dim_a = 1_usize << n_a;
    let dim_b = 1_usize << (n - n_a);
    let e0 = eigs[0];

    let mut weights = Vec::with_capacity(dim);
    let mut z_part = 0.0_f64;
    for &e in eigs {
        let w = (-beta * (e - e0)).exp();
        weights.push(w);
        z_part += w;
    }
    for w in &mut weights {
        *w /= z_part;
    }

    // ρ_A[a1, a2] = ∑_k w_k ∑_b vecs[(b<<n_a)|a1, k] * vecs[(b<<n_a)|a2, k]
    let mut rho = vec![0.0_f64; dim_a * dim_a];
    for k in 0..dim {
        let wk = weights[k];
        if wk < 1e-18 {
            continue;
        }
        for b in 0..dim_b {
            let base_b = b << n_a;
            for a1 in 0..dim_a {
                let v1 = wk * vecs[(base_b | a1) * dim + k];
                for a2 in a1..dim_a {
                    rho[a1 * dim_a + a2] += v1 * vecs[(base_b | a2) * dim + k];
                }
            }
        }
    }
    for a1 in 0..dim_a {
        for a2 in (a1 + 1)..dim_a {
            rho[a2 * dim_a + a1] = rho[a1 * dim_a + a2];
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

    let trace_k: f64 = (0..dim_a).map(|i| k_mat[i * dim_a + i]).sum();
    let shift = trace_k / (dim_a as f64);
    for i in 0..dim_a {
        k_mat[i * dim_a + i] -= shift;
    }

    let frob_sq_norm: f64 = k_mat.iter().map(|v| v * v).sum::<f64>() / (dim_a as f64);

    let total_paulis = 1_usize << (2 * n_a);
    let mut w1_sq = 0.0_f64;
    let mut w2_sq = 0.0_f64;
    let mut w3p_sq = 0.0_f64;
    let mut odd_y_max = 0.0_f64;

    let mut coeff_x = vec![0.0_f64; n_a];
    let mut coeff_z = vec![0.0_f64; n_a];
    let mut coeff_xx = vec![vec![0.0_f64; n_a]; n_a];
    let mut coeff_yy = vec![vec![0.0_f64; n_a]; n_a];
    let mut coeff_zz = vec![vec![0.0_f64; n_a]; n_a];

    for p in 1..total_paulis {
        let mut weight = 0_usize;
        let mut y_count = 0_usize;
        let mut x_mask = 0_usize;
        let mut z_mask = 0_usize;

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
                y_count += 1;
            }
        }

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
        let phase_sign = if (y_count / 2) % 2 == 0 { 1.0 } else { -1.0 };
        let c_real = phase_sign * coeff;
        let c2 = c_real * c_real;

        match weight {
            1 => {
                w1_sq += c2;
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
    }

    let sum_sq = w1_sq + w2_sq + w3p_sq;
    let parseval_res = (sum_sq - frob_sq_norm).abs();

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
    pub thermal_gibbs_beta1: ModularLocalityMetrics,
    pub ground_state_t0: ModularLocalityMetrics,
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
    pub gibbs_j010_f_ge_3: f64,
    pub gibbs_j010_bw_alignment: f64,
    pub gibbs_j010_parseval_residual: f64,
    pub gibbs_j010_odd_y_max_coeff: f64,
    pub gibbs_j010_clipped_schmidt_count: usize,
    pub gapped_j010_delta: f64,
    pub mid_spectrum_chaotic_f_ge_3: f64,
    pub mid_spectrum_chaotic_s_a: f64,
    pub mid_spectrum_chaotic_max_parseval_residual: f64,
    pub mid_spectrum_chaotic_max_odd_y_coeff: f64,
    pub mid_spectrum_chaotic_clipped_schmidt_count: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct HigherDModularAuditReport {
    pub h_x: f64,
    pub h_z: f64,
    pub eta_xy: f64,
    pub gibbs_beta: f64,
    pub xxz_gapless_gibbs_beta: f64,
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
    gibbs_beta: f64,
) -> LatticeModularReport {
    let n = cluster.num_sites;
    let n_a = cluster.subsystem_a.len();
    let dim = 1_usize << n;

    let js = [0.00, 0.05, 0.10, 0.20, 0.35, 0.55, 0.85];
    let mut sweep = Vec::with_capacity(js.len());

    for &j_val in &js {
        let h_mat = build_dense_hamiltonian(cluster, j_val, h_x, h_z, eta_xy);
        let (eigs, vecs) = symmetric_eigen_sorted(dim, &h_mat);
        let delta = eigs[1] - eigs[0];

        // Exact thermal Gibbs modular Hamiltonian at β = gibbs_beta (strictly full-rank, zero clipping!)
        let rho_gibbs = reduced_density_matrix_gibbs(n, n_a, gibbs_beta, &eigs, &vecs);
        let m_gibbs = analyze_modular_hamiltonian(cluster, &rho_gibbs, h_x, h_z, eta_xy);

        // Exact T = 0 ground-state modular Hamiltonian
        let psi0: Vec<f64> = (0..dim).map(|r| vecs[r * dim]).collect();
        let rho0 = reduced_density_matrix_pure(n, n_a, &psi0);
        let m0 = analyze_modular_hamiltonian(cluster, &rho0, h_x, h_z, eta_xy);

        sweep.push(CouplingSweepRow {
            j_coupling: j_val,
            spectral_gap_delta: delta,
            ratio_j_over_delta: j_val / delta,
            effective_cluster_param_z_j_over_delta: cluster.mean_degree * j_val / delta,
            thermal_gibbs_beta1: m_gibbs,
            ground_state_t0: m0,
        });
    }

    // Mid-spectrum chaotic eigenstate negative control in the strongly non-integrable tilted-field
    // chaotic regime (h_x = 0.90, deterministic site-broken h_z(i) = 0.80 + 0.13 sin(i + 1),
    // J = 0.70, η_XY = 0.35), averaged over the 11 central microcanonical eigenstates [dim/2-5..=dim/2+5]
    let hz_chaos: Vec<f64> = (0..n)
        .map(|i| 0.80 + 0.13 * ((i + 1) as f64).sin())
        .collect();
    let h_chaos = build_dense_hamiltonian_sites(cluster, 0.70, 0.90, &hz_chaos, 0.35);
    let (eigs_c, vecs_c) = symmetric_eigen_sorted(dim, &h_chaos);
    let mid_idx = dim / 2;
    let mid_eig_val = eigs_c[mid_idx];
    let window = 11_usize;
    let start_idx = mid_idx - window / 2;
    let mut sum_s_a = 0.0;
    let mut sum_f1 = 0.0;
    let mut sum_f2 = 0.0;
    let mut sum_f3 = 0.0;
    let mut sum_bw = 0.0;
    let mut sum_frob = 0.0;
    let mut max_parseval = 0.0_f64;
    let mut max_odd_y = 0.0_f64;
    let mut min_rho = f64::INFINITY;
    let mut max_rho = 0.0_f64;
    let mut tot_clipped = 0_usize;
    for k in start_idx..(start_idx + window) {
        let psi_k: Vec<f64> = (0..dim).map(|r| vecs_c[r * dim + k]).collect();
        let rho_k = reduced_density_matrix_pure(n, n_a, &psi_k);
        let mk = analyze_modular_hamiltonian(cluster, &rho_k, 0.90, 0.80, 0.35);
        sum_s_a += mk.entanglement_entropy_s_a;
        sum_f1 += mk.f_1_body;
        sum_f2 += mk.f_2_body;
        sum_f3 += mk.f_ge_3_body;
        sum_bw += mk.bisognano_wichmann_local_alignment;
        sum_frob += mk.traceless_modular_frob_norm;
        max_parseval = max_parseval.max(mk.parseval_residual);
        max_odd_y = max_odd_y.max(mk.odd_y_max_coeff);
        min_rho = min_rho.min(mk.rho_min_eigenvalue);
        max_rho = max_rho.max(mk.rho_max_eigenvalue);
        tot_clipped += mk.clipped_schmidt_count;
    }
    let wf = window as f64;
    let mid_metrics = ModularLocalityMetrics {
        entanglement_entropy_s_a: sum_s_a / wf,
        rho_min_eigenvalue: min_rho,
        rho_max_eigenvalue: max_rho,
        clipped_schmidt_count: tot_clipped,
        f_1_body: sum_f1 / wf,
        f_2_body: sum_f2 / wf,
        f_ge_3_body: sum_f3 / wf,
        parseval_residual: max_parseval,
        odd_y_max_coeff: max_odd_y,
        bisognano_wichmann_local_alignment: sum_bw / wf,
        traceless_modular_frob_norm: sum_frob / wf,
    };

    // Gapless / critical negative control: antiferromagnetic Heisenberg/XXZ evaluated in the
    // strictly full-rank low-temperature Gibbs state (β_XXZ = 8.0) so clipped_schmidt_count == 0
    // across ALL three lattices (2D A_2, 3D D_3, 4D D_4) with zero Schmidt-tail artifacts!
    let xxz_beta = 8.0_f64;
    let h_gapless = build_dense_hamiltonian(cluster, -1.0, 0.02, 0.01, 1.0);
    let (eigs_g, vecs_g) = symmetric_eigen_sorted(dim, &h_gapless);
    let delta_gapless = eigs_g[1] - eigs_g[0];
    let rho_g = reduced_density_matrix_gibbs(n, n_a, xxz_beta, &eigs_g, &vecs_g);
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
        mid_spectrum_chaotic_control: mid_metrics,
    }
}

pub fn run_higher_d_modular_audit(smoke: bool) -> HigherDModularAuditReport {
    let h_x = 1.0_f64;
    let h_z = 0.08_f64; // Weak longitudinal breaking keeps ground state unique while allowing sharp gap dip
    let eta_xy = 0.20_f64;
    let gibbs_beta = 1.0_f64;

    let clusters_9 = [cluster_a2(9, 4), cluster_d3(9, 4), cluster_d4(9, 4)];
    let mut lattices_9q_na4 = Vec::with_capacity(3);
    for c in &clusters_9 {
        lattices_9q_na4.push(audit_single_lattice_9q(c, h_x, h_z, eta_xy, gibbs_beta));
    }

    let mut ten_qubit_na5_crosscheck = Vec::new();
    if !smoke {
        let clusters_10 = [cluster_a2(10, 5), cluster_d3(10, 5), cluster_d4(10, 5)];
        for c in &clusters_10 {
            let dim = 1_usize << 10;
            let h_gap = build_dense_hamiltonian(c, 0.10, h_x, h_z, eta_xy);
            let (eg, vg) = symmetric_eigen_sorted(dim, &h_gap);
            let rho_gibbs = reduced_density_matrix_gibbs(10, 5, gibbs_beta, &eg, &vg);
            let mg = analyze_modular_hamiltonian(c, &rho_gibbs, h_x, h_z, eta_xy);

            let hz_ch: Vec<f64> = (0..10)
                .map(|i| 0.80 + 0.13 * ((i + 1) as f64).sin())
                .collect();
            let h_ch = build_dense_hamiltonian_sites(c, 0.70, 0.90, &hz_ch, 0.35);
            let (_ec, vc) = symmetric_eigen_sorted(dim, &h_ch);
            let mid_idx = dim / 2;
            let mut sum_f3 = 0.0;
            let mut sum_sa = 0.0;
            let mut max_parseval_c = 0.0_f64;
            let mut max_odd_y_c = 0.0_f64;
            let mut tot_clipped_c = 0_usize;
            for k in (mid_idx - 2)..=(mid_idx + 2) {
                let psi_m: Vec<f64> = (0..dim).map(|r| vc[r * dim + k]).collect();
                let rho_m = reduced_density_matrix_pure(10, 5, &psi_m);
                let mm = analyze_modular_hamiltonian(c, &rho_m, 0.90, 0.80, 0.35);
                sum_f3 += mm.f_ge_3_body;
                sum_sa += mm.entanglement_entropy_s_a;
                max_parseval_c = max_parseval_c.max(mm.parseval_residual);
                max_odd_y_c = max_odd_y_c.max(mm.odd_y_max_coeff);
                tot_clipped_c += mm.clipped_schmidt_count;
            }

            assert_eq!(
                mg.clipped_schmidt_count, 0,
                "10q Gibbs J=0.10 on {} must have zero clipped Schmidt eigenvalues",
                c.name
            );
            assert!(
                mg.parseval_residual < 1e-11,
                "10q Gibbs J=0.10 Parseval residual too large on {}: {:.3e}",
                c.name,
                mg.parseval_residual
            );
            assert!(
                mg.odd_y_max_coeff < 1e-11,
                "10q Gibbs J=0.10 odd-Y coeff too large on {}: {:.3e}",
                c.name,
                mg.odd_y_max_coeff
            );
            assert_eq!(
                tot_clipped_c, 0,
                "10q chaotic eigenstates on {} must have zero clipped Schmidt eigenvalues",
                c.name
            );
            assert!(
                max_parseval_c < 1e-11,
                "10q chaotic Parseval residual too large on {}: {:.3e}",
                c.name,
                max_parseval_c
            );
            assert!(
                max_odd_y_c < 1e-11,
                "10q chaotic odd-Y coeff too large on {}: {:.3e}",
                c.name,
                max_odd_y_c
            );

            ten_qubit_na5_crosscheck.push(TenQubitCrossCheckRow {
                lattice_name: c.name.clone(),
                dimension: c.dimension,
                num_sites: 10,
                subsystem_a_size: 5,
                gibbs_j010_f_ge_3: mg.f_ge_3_body,
                gibbs_j010_bw_alignment: mg.bisognano_wichmann_local_alignment,
                gibbs_j010_parseval_residual: mg.parseval_residual,
                gibbs_j010_odd_y_max_coeff: mg.odd_y_max_coeff,
                gibbs_j010_clipped_schmidt_count: mg.clipped_schmidt_count,
                gapped_j010_delta: eg[1] - eg[0],
                mid_spectrum_chaotic_f_ge_3: sum_f3 / 5.0,
                mid_spectrum_chaotic_s_a: sum_sa / 5.0,
                mid_spectrum_chaotic_max_parseval_residual: max_parseval_c,
                mid_spectrum_chaotic_max_odd_y_coeff: max_odd_y_c,
                mid_spectrum_chaotic_clipped_schmidt_count: tot_clipped_c,
            });
        }
    }

    HigherDModularAuditReport {
        h_x,
        h_z,
        eta_xy,
        gibbs_beta,
        xxz_gapless_gibbs_beta: 8.0,
        exact_haar_gue_f_ge_3_n4: 63.0 / 85.0,
        exact_haar_goe_f_ge_3_n4: 97.0 / 135.0,
        exact_haar_gue_f_ge_3_n5: 306.0 / 341.0,
        exact_haar_goe_f_ge_3_n5: 467.0 / 527.0,
        lattices_9q_na4,
        ten_qubit_na5_crosscheck,
    }
}
