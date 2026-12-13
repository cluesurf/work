//! Exact real-time Lieb-Robinson commutator-norm verifier on 1D spin chains (`L = 8`) and
//! `D_4` lattice clusters (`K_4`, `O_6`), paired with explicit Hastings Gaussian spectral-filter
//! operator localization audits `||O_gamma - O_gamma^{(r)}||_op`.

use base::d4::{d4_roots_24, dot4_i32};
use base::linalg::{hermitian_eigenvalues, symmetric_eigen_sorted};
use num_complex::Complex64;
use serde::Serialize;

/// Single `(distance, time)` measurement of the exact Lieb-Robinson commutator norm `||[A(t), B_r]||_op`.
#[derive(Debug, Clone, Serialize)]
pub struct LiebRobinsonPoint {
    pub geometry: String,
    pub distance: usize,
    pub time: f64,
    pub commutator_op_norm: f64,
    pub factorial_tail_bound: Option<f64>,
}

/// Hastings Gaussian spectral-filter localization error row for gap `gamma`, radius `r`, and width `q`.
#[derive(Debug, Clone, Serialize)]
pub struct HastingsFilterRow {
    pub field_g: f64,
    pub spectral_gap: f64,
    pub filter_q: f64,
    pub radius: usize,
    pub localization_op_error: f64,
    pub local_evolution_op_error: f64,
    pub excited_leakage_max: f64,
    pub analytical_gaussian_ceiling: f64,
}

/// Complete Lieb-Robinson and Hastings spectral-filter verification report.
#[derive(Debug, Clone, Serialize)]
pub struct LiebRobinsonHastingsReport {
    pub chain_l8_points: Vec<LiebRobinsonPoint>,
    pub d4_k4_points: Vec<LiebRobinsonPoint>,
    pub d4_o6_points: Vec<LiebRobinsonPoint>,
    pub chain_lightcone_decay_verified: bool,
    pub d4_o6_distance_hierarchy_verified: bool,
    pub hastings_filter_rows: Vec<HastingsFilterRow>,
    pub hastings_decay_verified: bool,
    pub hastings_gap_sharpening_verified: bool,
}

/// Computes the exact operator norm `||A||_op` of a Hermitian or skew-Hermitian complex matrix `A`.
/// Since `[A(t), B_r]` is skew-Hermitian for Hermitian `A(t), B_r`, `i * [A(t), B_r]` is Hermitian
/// with the exact same singular values (operator norm = max |lambda|).
pub fn skew_hermitian_op_norm(n: usize, mat: &[Complex64]) -> f64 {
    let i_unit = Complex64::i();
    let herm: Vec<Complex64> = mat.iter().map(|&z| i_unit * z).collect();
    let eigs = hermitian_eigenvalues(n, &herm);
    eigs.into_iter().map(f64::abs).fold(0.0f64, f64::max)
}

/// Computes the exact operator norm `||A||_op` of a Hermitian complex matrix `A`.
pub fn hermitian_op_norm(n: usize, mat: &[Complex64]) -> f64 {
    let eigs = hermitian_eigenvalues(n, mat);
    eigs.into_iter().map(f64::abs).fold(0.0f64, f64::max)
}

/// Builds a transverse-field Ising / XXZ real symmetric Hamiltonian on an arbitrary undirected graph:
/// `H = -J_z sum_{(i,j)} Z_i Z_j - J_x sum_{(i,j)} X_i X_j - g sum_i X_i`.
pub fn build_qubit_graph_hamiltonian(
    n_sites: usize,
    edges: &[(usize, usize)],
    j_z: f64,
    j_x: f64,
    field_g: f64,
) -> Vec<f64> {
    let dim = 1usize << n_sites;
    let mut h = vec![0.0f64; dim * dim];
    for st in 0..dim {
        // Diagonal -J_z sum Z_i Z_j.
        let mut diag = 0.0;
        for &(i, j) in edges {
            let zi = if (st >> i) & 1 == 0 { 1.0 } else { -1.0 };
            let zj = if (st >> j) & 1 == 0 { 1.0 } else { -1.0 };
            diag -= j_z * zi * zj;
        }
        h[st * dim + st] += diag;

        // Off-diagonal -J_x sum X_i X_j.
        if j_x != 0.0 {
            for &(i, j) in edges {
                let flipped = st ^ (1usize << i) ^ (1usize << j);
                h[flipped * dim + st] -= j_x;
            }
        }

        // Off-diagonal -g sum X_i.
        if field_g != 0.0 {
            for i in 0..n_sites {
                let flipped = st ^ (1usize << i);
                h[flipped * dim + st] -= field_g;
            }
        }
    }
    h
}

/// Constructs single-site Pauli `Z_site` in `2^n_sites` dimensions (diagonal `+-1`).
fn pauli_z_diag(n_sites: usize, site: usize) -> Vec<f64> {
    let dim = 1usize << n_sites;
    (0..dim)
        .map(|st| if (st >> site) & 1 == 0 { 1.0 } else { -1.0 })
        .collect()
}

/// Transforms a diagonal operator `diag(d)` into the real eigenbasis `V`: `M = V^T diag(d) V`.
fn diag_to_eigenbasis(dim: usize, vecs: &[f64], diag: &[f64]) -> Vec<f64> {
    let mut out = vec![0.0f64; dim * dim];
    // out[a, b] = sum_s vecs[s, a] * diag[s] * vecs[s, b]
    for s in 0..dim {
        let ds = diag[s];
        let row = &vecs[s * dim..(s + 1) * dim];
        for a in 0..dim {
            let da = ds * row[a];
            let out_row = &mut out[a * dim..(a + 1) * dim];
            for b in 0..dim {
                out_row[b] += da * row[b];
            }
        }
    }
    out
}

/// Transforms a real matrix `M_eig` in eigenbasis `V` back to the computational basis with phases
/// `e^{i (E_a - E_b) t}`: `A(t) = V (e^{i (E_a - E_b) t} M_eig) V^T`.
fn evolve_from_eigenbasis(
    dim: usize,
    vals: &[f64],
    vecs: &[f64],
    m_eig: &[f64],
    time: f64,
) -> Vec<Complex64> {
    // Phase-weighted matrix P[a, b] = exp(i (E_a - E_b) t) * m_eig[a, b]
    // Notice exp(i E_a t) * m_eig[a, b] * exp(-i E_b t) = (V_phase * m_eig) * V_phase^dagger!
    // Where V_phase[s, a] = vecs[s, a] * exp(i E_a t).
    let phases: Vec<Complex64> = vals
        .iter()
        .map(|&e| Complex64::from_polar(1.0, e * time))
        .collect();
    let mut v_phase = vec![Complex64::ZERO; dim * dim];
    for s in 0..dim {
        for a in 0..dim {
            v_phase[s * dim + a] = phases[a] * vecs[s * dim + a];
        }
    }
    // tmp[s, b] = sum_a v_phase[s, a] * m_eig[a, b]
    let mut tmp = vec![Complex64::ZERO; dim * dim];
    for s in 0..dim {
        for a in 0..dim {
            let vp = v_phase[s * dim + a];
            let m_row = &m_eig[a * dim..(a + 1) * dim];
            let t_row = &mut tmp[s * dim..(s + 1) * dim];
            for b in 0..dim {
                t_row[b] += vp * m_row[b];
            }
        }
    }
    // out[s, r] = sum_b tmp[s, b] * conj(v_phase[r, b])
    let mut out = vec![Complex64::ZERO; dim * dim];
    for s in 0..dim {
        for r in 0..dim {
            let mut acc = Complex64::ZERO;
            let t_row = &tmp[s * dim..(s + 1) * dim];
            let r_row = &v_phase[r * dim..(r + 1) * dim];
            for b in 0..dim {
                acc += t_row[b] * r_row[b].conj();
            }
            out[s * dim + r] = acc;
        }
    }
    out
}

/// Computes exact `||[A(t), Y_site]||_op` for Hermitian complex matrix `a_t` (`dim x dim`).
/// Using `Y_site` (which anticommutes with both `X_site` and `Z_site`) captures the exact leading
/// `O(t^d)` Lieb-Robinson wavefront regardless of interaction axis.
fn commutator_with_pauli_y_norm(n_sites: usize, a_t: &[Complex64], site: usize) -> f64 {
    let dim = 1usize << n_sites;
    let bit = 1usize << site;
    let i_unit = Complex64::i();
    let mut comm = vec![Complex64::ZERO; dim * dim];
    // Y|0> = i|1>, Y|1> = -i|0>:
    // (A Y)[r, c] = A[r, c ^ bit] * (i if bit(c)=0 else -i)
    // (Y A)[r, c] = (-i if bit(r)=0 else i) * A[r ^ bit, c]
    for r in 0..dim {
        let rf = r ^ bit;
        let y_left = if (r & bit) == 0 { -i_unit } else { i_unit };
        for c in 0..dim {
            let y_right = if (c & bit) == 0 { i_unit } else { -i_unit };
            comm[r * dim + c] = a_t[r * dim + (c ^ bit)] * y_right - y_left * a_t[rf * dim + c];
        }
    }
    skew_hermitian_op_norm(dim, &comm)
}

/// Exact `K_4` regular tetrahedral cluster inside the `D_4` lattice (4 vertices, 6 edges,
/// every pair separated by squared Euclidean distance `2`).
pub fn d4_k4_edges() -> (usize, Vec<(usize, usize)>, Vec<usize>) {
    let verts: [[i32; 4]; 4] = [[0, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0]];
    let mut edges = Vec::new();
    for i in 0..4 {
        for j in (i + 1)..4 {
            let diff = [
                verts[i][0] - verts[j][0],
                verts[i][1] - verts[j][1],
                verts[i][2] - verts[j][2],
                verts[i][3] - verts[j][3],
            ];
            assert_eq!(dot4_i32(diff, diff), 2);
            edges.push((i, j));
        }
    }
    let dists = vec![0, 1, 1, 1];
    (4, edges, dists)
}

/// Exact 3D octahedral cell `O_6` of the 24-cell extracted directly from `base::d4::d4_roots_24()`
/// (the 6 roots with first coordinate `+1`, forming 12 edges of squared distance `2` and 3 antipodal
/// diagonals at graph distance `2`).
pub fn d4_o6_edges() -> (usize, Vec<(usize, usize)>, Vec<usize>) {
    let verts: Vec<[i32; 4]> = d4_roots_24().into_iter().filter(|v| v[0] == 1).collect();
    assert_eq!(verts.len(), 6);
    let mut edges = Vec::new();
    for i in 0..6 {
        for j in (i + 1)..6 {
            let diff = [
                verts[i][0] - verts[j][0],
                verts[i][1] - verts[j][1],
                verts[i][2] - verts[j][2],
                verts[i][3] - verts[j][3],
            ];
            if dot4_i32(diff, diff) == 2 {
                edges.push((i, j));
            }
        }
    }
    assert_eq!(edges.len(), 12);
    // Graph distance from vertex 0: 0 -> dist 0, adjacent -> dist 1, antipodal (dot4(diff,diff)==4) -> dist 2.
    let mut dists = vec![0usize; 6];
    for j in 1..6 {
        let diff = [
            verts[0][0] - verts[j][0],
            verts[0][1] - verts[j][1],
            verts[0][2] - verts[j][2],
            verts[0][3] - verts[j][3],
        ];
        dists[j] = if dot4_i32(diff, diff) == 2 { 1 } else { 2 };
    }
    (6, edges, dists)
}

/// Evaluates real-time Lieb-Robinson commutator norms `||[Z_0(t), X_v]||_op` on an arbitrary graph.
fn run_lr_on_graph(
    name: &str,
    n_sites: usize,
    edges: &[(usize, usize)],
    dists: &[usize],
    j_z: f64,
    j_x: f64,
    field_g: f64,
    times: &[f64],
    v_lr_est: f64,
) -> Vec<LiebRobinsonPoint> {
    let dim = 1usize << n_sites;
    let h = build_qubit_graph_hamiltonian(n_sites, edges, j_z, j_x, field_g);
    let (vals, vecs) = symmetric_eigen_sorted(dim, &h);
    let z0 = pauli_z_diag(n_sites, 0);
    let z0_eig = diag_to_eigenbasis(dim, &vecs, &z0);

    let max_d = *dists.iter().max().unwrap_or(&0);
    let mut points = Vec::new();

    for &t in times {
        let a_t = evolve_from_eigenbasis(dim, &vals, &vecs, &z0_eig, t);
        for d in 0..=max_d {
            // Take the max commutator norm across all vertices at graph distance `d`.
            let mut max_norm = 0.0f64;
            for (v, &dv) in dists.iter().enumerate() {
                if dv == d {
                    let nrm = commutator_with_pauli_y_norm(n_sites, &a_t, v);
                    if nrm > max_norm {
                        max_norm = nrm;
                    }
                }
            }
            let tail_bound = if d >= 1 && v_lr_est * t.abs() <= d as f64 {
                let base = std::f64::consts::E * v_lr_est * t.abs() / (d as f64);
                Some((2.0 * base.powi(d as i32)).min(2.0))
            } else {
                None
            };
            points.push(LiebRobinsonPoint {
                geometry: name.to_string(),
                distance: d,
                time: t,
                commutator_op_norm: max_norm,
                factorial_tail_bound: tail_bound,
            });
        }
    }
    points
}

/// Conditional expectation (normalized partial trace outside `[0, radius]`) projecting an `L`-qubit
/// Hermitian matrix `op` (`2^L x 2^L`) onto the subalgebra supported on sites `0..=radius`.
fn truncate_operator_to_radius(n_sites: usize, op: &[f64], radius: usize) -> Vec<f64> {
    let dim = 1usize << n_sites;
    let keep = radius + 1;
    let keep_dim = 1usize << keep;
    let env_sites = n_sites - keep;
    let env_dim = 1usize << env_sites;
    let inv_env = 1.0 / (env_dim as f64);

    // Reduced matrix red[a, b] = (1 / 2^{L - keep}) sum_e op[a | (e << keep), b | (e << keep)]
    let mut red = vec![0.0f64; keep_dim * keep_dim];
    for a in 0..keep_dim {
        for b in 0..keep_dim {
            let mut acc = 0.0;
            for e in 0..env_dim {
                let r = a | (e << keep);
                let c = b | (e << keep);
                acc += op[r * dim + c];
            }
            red[a * keep_dim + b] = acc * inv_env;
        }
    }

    // Re-embed red tensor I_env.
    let mut out = vec![0.0f64; dim * dim];
    for a in 0..keep_dim {
        for b in 0..keep_dim {
            let val = red[a * keep_dim + b];
            if val != 0.0 {
                for e in 0..env_dim {
                    let r = a | (e << keep);
                    let c = b | (e << keep);
                    out[r * dim + c] = val;
                }
            }
        }
    }
    out
}

/// Exact Gaussian-filtered operator `O_gamma` in the computational basis for real symmetric `H`:
/// `(O_gamma)_{ab} = exp(-(E_a - E_b)^2 / (2 q)) O_{ab}` (real symmetric!).
fn build_gaussian_filtered_operator(
    dim: usize,
    vals: &[f64],
    vecs: &[f64],
    o_eig: &[f64],
    q: f64,
) -> (Vec<f64>, f64) {
    let mut filt_eig = vec![0.0f64; dim * dim];
    let mut max_exc_leak = 0.0f64;
    for a in 0..dim {
        for b in 0..dim {
            let de = vals[a] - vals[b];
            let weight = (-de * de / (2.0 * q)).exp();
            let val = weight * o_eig[a * dim + b];
            filt_eig[a * dim + b] = val;
            if a == 0 && b >= 1 {
                max_exc_leak = max_exc_leak.max(val.abs());
            }
        }
    }
    // Transform back: V * filt_eig * V^T.
    let mut tmp = vec![0.0f64; dim * dim];
    for s in 0..dim {
        for a in 0..dim {
            let vsa = vecs[s * dim + a];
            let f_row = &filt_eig[a * dim..(a + 1) * dim];
            let t_row = &mut tmp[s * dim..(s + 1) * dim];
            for b in 0..dim {
                t_row[b] += vsa * f_row[b];
            }
        }
    }
    let mut out = vec![0.0f64; dim * dim];
    for s in 0..dim {
        for r in 0..dim {
            let mut acc = 0.0;
            let t_row = &tmp[s * dim..(s + 1) * dim];
            let r_row = &vecs[r * dim..(r + 1) * dim];
            for b in 0..dim {
                acc += t_row[b] * r_row[b];
            }
            out[s * dim + r] = acc;
        }
    }
    (out, max_exc_leak)
}

/// Real symmetric operator norm `||A - B||_op`.
fn real_symmetric_diff_op_norm(dim: usize, a: &[f64], b: &[f64]) -> f64 {
    let diff: Vec<f64> = a.iter().zip(b.iter()).map(|(x, y)| x - y).collect();
    let eigs = base::linalg::symmetric_eigenvalues(dim, &diff);
    eigs.into_iter().map(f64::abs).fold(0.0f64, f64::max)
}

/// Runs the Hastings Gaussian spectral-filter localization audit on the gapped `L = 8` TFIM chain
/// across two spectral gaps (`g = 2.0`, `g = 3.5`) and truncation radii `r = 0..=6`.
fn audit_hastings_filter_l8() -> Vec<HastingsFilterRow> {
    let n_sites = 8usize;
    let dim = 1usize << n_sites;
    let edges: Vec<(usize, usize)> = (0..(n_sites - 1)).map(|i| (i, i + 1)).collect();
    let z0_full = pauli_z_diag(n_sites, 0);

    let mut rows = Vec::new();
    for &g in &[2.0f64, 3.5f64] {
        let h_full = build_qubit_graph_hamiltonian(n_sites, &edges, 1.0, 0.0, g);
        let (vals, vecs) = symmetric_eigen_sorted(dim, &h_full);
        let gap = vals[1] - vals[0];
        // Choose filter width q = gap^2 / 12 so exp(-gap^2 / (2 q)) = exp(-6) ≈ 2.48e-3 uniformly,
        // so larger gap allows larger q (shorter real-time support -> tighter spatial localization!).
        let q = gap * gap / 12.0;
        let analytical_ceiling = (-gap * gap / (2.0 * q)).exp();

        let z0_eig = diag_to_eigenbasis(dim, &vecs, &z0_full);
        let (o_gamma, max_exc_leak) = build_gaussian_filtered_operator(dim, &vals, &vecs, &z0_eig, q);

        for radius in 0..=(n_sites - 2) {
            // 1. Optimal Hilbert-Schmidt / conditional-expectation truncation error ||O_gamma - E_r(O_gamma)||_op.
            let o_trunc = truncate_operator_to_radius(n_sites, &o_gamma, radius);
            let loc_err = real_symmetric_diff_op_norm(dim, &o_gamma, &o_trunc);

            // 2. Local-Hamiltonian filtered approximation O_gamma^{(r, loc)} evolved strictly under H_{[0, radius]}!
            let loc_sites = radius + 1;
            let loc_dim = 1usize << loc_sites;
            let loc_edges: Vec<(usize, usize)> = (0..radius).map(|i| (i, i + 1)).collect();
            let h_loc = build_qubit_graph_hamiltonian(loc_sites, &loc_edges, 1.0, 0.0, g);
            let (l_vals, l_vecs) = symmetric_eigen_sorted(loc_dim, &h_loc);
            let z0_loc = pauli_z_diag(loc_sites, 0);
            let z0_loc_eig = diag_to_eigenbasis(loc_dim, &l_vecs, &z0_loc);
            let (o_loc_small, _) =
                build_gaussian_filtered_operator(loc_dim, &l_vals, &l_vecs, &z0_loc_eig, q);

            // Embed o_loc_small tensor I_env into 2^8 x 2^8.
            let env_dim = 1usize << (n_sites - loc_sites);
            let mut o_loc_full = vec![0.0f64; dim * dim];
            for a in 0..loc_dim {
                for b in 0..loc_dim {
                    let val = o_loc_small[a * loc_dim + b];
                    if val != 0.0 {
                        for e in 0..env_dim {
                            let r = a | (e << loc_sites);
                            let c = b | (e << loc_sites);
                            o_loc_full[r * dim + c] = val;
                        }
                    }
                }
            }
            let local_evol_err = real_symmetric_diff_op_norm(dim, &o_gamma, &o_loc_full);

            rows.push(HastingsFilterRow {
                field_g: g,
                spectral_gap: gap,
                filter_q: q,
                radius,
                localization_op_error: loc_err,
                local_evolution_op_error: local_evol_err,
                excited_leakage_max: max_exc_leak,
                analytical_gaussian_ceiling: analytical_ceiling,
            });
        }
    }
    rows
}

/// Runs the complete Lieb-Robinson and Hastings spectral-filter verifier suite.
pub fn run_lieb_robinson_hastings_audit() -> LiebRobinsonHastingsReport {
    // 1. 1D L = 8 chain (H = -sum Z_i Z_{i+1} - 0.5 sum X_i X_{i+1} - 1.5 sum X_i).
    let l8_edges: Vec<(usize, usize)> = (0..7).map(|i| (i, i + 1)).collect();
    let l8_dists: Vec<usize> = (0..8).collect();
    let times_chain = [0.15, 0.35, 0.70, 1.20];
    let chain_l8_points =
        run_lr_on_graph("chain_L8", 8, &l8_edges, &l8_dists, 1.0, 0.5, 1.5, &times_chain, 4.0);

    // Check monotonic spatial decay outside the light cone at t = 0.15 across r = 1..=7.
    let t0_norms: Vec<f64> = chain_l8_points
        .iter()
        .filter(|p| (p.time - 0.15).abs() < 1e-12 && p.distance >= 1)
        .map(|p| p.commutator_op_norm)
        .collect();
    let chain_lightcone_decay_verified =
        t0_norms.len() == 7 && t0_norms.windows(2).all(|w| w[1] < w[0]) && t0_norms[6] < 1e-6;

    // 2. D_4 clusters: K_4 and O_6.
    let (k4_n, k4_edges, k4_dists) = d4_k4_edges();
    let (o6_n, o6_edges, o6_dists) = d4_o6_edges();
    let times_d4 = [0.10, 0.25, 0.50, 1.00];
    let d4_k4_points =
        run_lr_on_graph("D4_K4", k4_n, &k4_edges, &k4_dists, 0.6, 0.3, 1.2, &times_d4, 6.0);
    let d4_o6_points =
        run_lr_on_graph("D4_O6", o6_n, &o6_edges, &o6_dists, 0.6, 0.3, 1.2, &times_d4, 8.0);

    // At early time t = 0.10 on O_6, distance-2 antipodal commutator must be strictly smaller than distance-1.
    let o6_d1 = d4_o6_points
        .iter()
        .find(|p| (p.time - 0.10).abs() < 1e-12 && p.distance == 1)
        .map(|p| p.commutator_op_norm)
        .unwrap_or(0.0);
    let o6_d2 = d4_o6_points
        .iter()
        .find(|p| (p.time - 0.10).abs() < 1e-12 && p.distance == 2)
        .map(|p| p.commutator_op_norm)
        .unwrap_or(1.0);
    let d4_o6_distance_hierarchy_verified = o6_d2 < 0.2 * o6_d1 && o6_d1 > 0.0;

    // 3. Hastings Gaussian spectral filter on gapped L = 8 TFIM.
    let hastings_filter_rows = audit_hastings_filter_l8();
    let g20_rows: Vec<&HastingsFilterRow> = hastings_filter_rows
        .iter()
        .filter(|r| (r.field_g - 2.0).abs() < 1e-12)
        .collect();
    let g35_rows: Vec<&HastingsFilterRow> = hastings_filter_rows
        .iter()
        .filter(|r| (r.field_g - 3.5).abs() < 1e-12)
        .collect();

    let strict_mono_decay = |rows: &[&HastingsFilterRow]| -> bool {
        rows.len() == 7
            && rows
                .windows(2)
                .all(|w| w[1].localization_op_error < w[0].localization_op_error)
            && rows
                .windows(2)
                .all(|w| w[1].local_evolution_op_error < w[0].local_evolution_op_error)
    };

    let hastings_decay_verified = strict_mono_decay(&g20_rows)
        && strict_mono_decay(&g35_rows)
        && g20_rows[6].localization_op_error < 0.20 * g20_rows[0].localization_op_error
        && g35_rows[6].localization_op_error < 0.03 * g35_rows[0].localization_op_error
        && g35_rows[6].local_evolution_op_error < 0.03 * g35_rows[0].local_evolution_op_error
        && hastings_filter_rows
            .iter()
            .all(|r| r.excited_leakage_max <= r.analytical_gaussian_ceiling + 1e-12);
    let hastings_gap_sharpening_verified = g35_rows[6].localization_op_error
        < 0.20 * g20_rows[6].localization_op_error
        && g35_rows[6].local_evolution_op_error < 0.20 * g20_rows[6].local_evolution_op_error;

    LiebRobinsonHastingsReport {
        chain_l8_points,
        d4_k4_points,
        d4_o6_points,
        chain_lightcone_decay_verified,
        d4_o6_distance_hierarchy_verified,
        hastings_filter_rows,
        hastings_decay_verified,
        hastings_gap_sharpening_verified,
    }
}
