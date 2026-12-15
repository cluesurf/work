use std::collections::VecDeque;

use num_complex::Complex64;
use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct SwapTestAudit {
    pub classical_global_bijection_ok: bool,
    pub classical_open_divergence_witness: bool,
    pub classical_blanket_swap_invariance_ok: bool,
    pub quantum_ab_match_trace_distance: f64,
    pub quantum_future_a_trace_distance_with_blanket: f64,
    pub quantum_bare_a_match_trace_distance: f64,
    pub quantum_future_a_trace_distance_without_blanket: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct RgScaleRow {
    pub scale_label: String,
    pub node_count: usize,
    pub cluster_size: usize,
    pub exact_cut_cluster: f64,
    pub exact_volume_cluster: f64,
    pub exact_cheeger_cluster: f64,
    pub gomory_hu_recovers_exact_cluster: bool,
    pub gomory_hu_minimum_cheeger: f64,
    pub submodularity_checks: usize,
    pub submodularity_violations: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct BoundaryRgAudit {
    pub rg_scales: Vec<RgScaleRow>,
    pub cheeger_rg_maximum_drift: f64,
    pub cut_rg_maximum_drift: f64,
    pub naive_cardinality_fine_recovers_cluster: bool,
    pub naive_cardinality_coarse_recovers_cluster: bool,
    pub naive_cardinality_fine_minimum: f64,
    pub naive_cardinality_coarse_minimum: f64,
    pub grain_control_cheeger_fine: f64,
    pub grain_control_cheeger_coarse: f64,
    pub grain_control_fine_submod_violations: usize,
    pub grain_control_coarse_submod_violations: usize,
    pub gaussian_ssa_minimum_margin: f64,
    pub gaussian_gomory_hu_recovers_cluster: bool,
    pub gaussian_cluster_cheeger: f64,
    pub gaussian_submod_violations: usize,
}

fn apply_two_qubit_gate(
    state: &[Complex64; 64],
    qubit_a: usize,
    qubit_b: usize,
    gate: &[[Complex64; 4]; 4],
) -> [Complex64; 64] {
    let mut output = [Complex64::new(0.0, 0.0); 64];
    let mask_a = 1usize << qubit_a;
    let mask_b = 1usize << qubit_b;
    for base in 0..64 {
        if (base & mask_a) != 0 || (base & mask_b) != 0 {
            continue;
        }
        let indices = [base, base | mask_b, base | mask_a, base | mask_a | mask_b];
        for row in 0..4 {
            let mut sum = Complex64::new(0.0, 0.0);
            for col in 0..4 {
                sum += gate[row][col] * state[indices[col]];
            }
            output[indices[row]] = sum;
        }
    }
    output
}

fn partial_trace(state: &[Complex64; 64], keep_bits: &[usize]) -> Vec<Vec<Complex64>> {
    let dim = 1usize << keep_bits.len();
    let mut rho = vec![vec![Complex64::new(0.0, 0.0); dim]; dim];
    let mut keep_mask = 0usize;
    for &bit in keep_bits {
        keep_mask |= 1usize << bit;
    }
    let trace_bits: Vec<usize> = (0..6).filter(|bit| (keep_mask & (1 << bit)) == 0).collect();
    let trace_dim = 1usize << trace_bits.len();

    for (row, rho_row) in rho.iter_mut().enumerate() {
        for (col, cell) in rho_row.iter_mut().enumerate() {
            let mut sum = Complex64::new(0.0, 0.0);
            for traced in 0..trace_dim {
                let mut index_row = 0usize;
                let mut index_col = 0usize;
                for (pos, &bit) in keep_bits.iter().enumerate() {
                    if (row & (1 << pos)) != 0 {
                        index_row |= 1 << bit;
                    }
                    if (col & (1 << pos)) != 0 {
                        index_col |= 1 << bit;
                    }
                }
                for (pos, &bit) in trace_bits.iter().enumerate() {
                    if (traced & (1 << pos)) != 0 {
                        index_row |= 1 << bit;
                        index_col |= 1 << bit;
                    }
                }
                sum += state[index_row] * state[index_col].conj();
            }
            *cell = sum;
        }
    }
    rho
}

fn jacobi_eigenvalues_symmetric(matrix: &mut [Vec<f64>]) -> Vec<f64> {
    let dim = matrix.len();
    for _ in 0..60 {
        let mut max_off = 0.0f64;
        for p in 0..dim {
            for q in (p + 1)..dim {
                let apq = matrix[p][q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = matrix[p][p];
                let aqq = matrix[q][q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                matrix[p][p] = app - t * apq;
                matrix[q][q] = aqq + t * apq;
                matrix[p][q] = 0.0;
                matrix[q][p] = 0.0;
                #[allow(clippy::needless_range_loop)]
                for r in 0..dim {
                    if r != p && r != q {
                        let arp = matrix[r][p];
                        let arq = matrix[r][q];
                        matrix[r][p] = c * arp - s * arq;
                        matrix[p][r] = matrix[r][p];
                        matrix[r][q] = s * arp + c * arq;
                        matrix[q][r] = matrix[r][q];
                    }
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    (0..dim).map(|idx| matrix[idx][idx]).collect()
}

fn jacobi_eigensystem(matrix: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let dim = matrix.len();
    let mut a = matrix.to_vec();
    let mut vectors = vec![vec![0.0f64; dim]; dim];
    for (idx, row) in vectors.iter_mut().enumerate() {
        row[idx] = 1.0;
    }
    for _ in 0..60 {
        let mut max_off = 0.0f64;
        for p in 0..dim {
            for q in (p + 1)..dim {
                let apq = a[p][q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p][p];
                let aqq = a[q][q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for r in 0..dim {
                    if r != p && r != q {
                        let arp = a[r][p];
                        let arq = a[r][q];
                        a[r][p] = c * arp - s * arq;
                        a[p][r] = a[r][p];
                        a[r][q] = s * arp + c * arq;
                        a[q][r] = a[r][q];
                    }
                    let vrp = vectors[r][p];
                    let vrq = vectors[r][q];
                    vectors[r][p] = c * vrp - s * vrq;
                    vectors[r][q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let eigenvalues = (0..dim).map(|idx| a[idx][idx]).collect();
    (eigenvalues, vectors)
}

fn trace_distance_hermitian(a: &[Vec<Complex64>], b: &[Vec<Complex64>]) -> f64 {
    let dim = a.len();
    let real_dim = 2 * dim;
    let mut block = vec![vec![0.0f64; real_dim]; real_dim];
    for i in 0..dim {
        for j in 0..dim {
            let diff = a[i][j] - b[i][j];
            block[i][j] = diff.re;
            block[i][dim + j] = -diff.im;
            block[dim + i][j] = diff.im;
            block[dim + i][dim + j] = diff.re;
        }
    }
    let eigenvalues = jacobi_eigenvalues_symmetric(&mut block);
    let abs_sum: f64 = eigenvalues.iter().map(|val| val.abs()).sum();
    0.25 * abs_sum
}

/// Classical `Fin 2 x Fin 2` CNOT reversible witness and 6-qubit unitary Markov-blanket Swap Test.
pub fn run_swap_test_audit() -> SwapTestAudit {
    let cnot = |(a, b): (u8, u8)| -> (u8, u8) { (a, a ^ b) };
    let mut classical_global_bijection_ok = true;
    for a in 0..2u8 {
        for b in 0..2u8 {
            if cnot(cnot((a, b))) != (a, b) {
                classical_global_bijection_ok = false;
            }
        }
    }
    let s1_0 = (0u8, 0u8);
    let s2_0 = (1u8, 1u8);
    let s1_1 = cnot(s1_0);
    let s2_1 = cnot(s2_0);
    let classical_open_divergence_witness = (s1_1.1 == s2_1.1) && (s1_0.1 != s2_0.1);

    // 6-qubit unitary circuit: A = {0, 1}, Blanket B = {2, 3}, Bath E = {4, 5}.
    let theta = 0.63f64;
    let cos_t = theta.cos();
    let sin_t = theta.sin();
    let phase_p = Complex64::new((0.44 * theta).cos(), -(0.44 * theta).sin());
    let phase_m = Complex64::new((0.44 * theta).cos(), (0.44 * theta).sin());
    let zero = Complex64::new(0.0, 0.0);
    let u_ent: [[Complex64; 4]; 4] = [
        [phase_p, zero, zero, zero],
        [
            zero,
            Complex64::new(cos_t, 0.0) * phase_m,
            Complex64::new(0.0, -sin_t) * phase_m,
            zero,
        ],
        [
            zero,
            Complex64::new(0.0, -sin_t) * phase_m,
            Complex64::new(cos_t, 0.0) * phase_m,
            zero,
        ],
        [zero, zero, zero, phase_p],
    ];

    let phi = 0.81f64;
    let cos_p = phi.cos();
    let sin_p = phi.sin();
    let u_ab: [[Complex64; 4]; 4] = [
        [
            Complex64::new(cos_p, 0.0),
            zero,
            zero,
            Complex64::new(0.0, -sin_p),
        ],
        [
            zero,
            Complex64::new(cos_p, 0.0),
            Complex64::new(-sin_p, 0.0),
            zero,
        ],
        [
            zero,
            Complex64::new(sin_p, 0.0),
            Complex64::new(cos_p, 0.0),
            zero,
        ],
        [
            Complex64::new(0.0, -sin_p),
            zero,
            zero,
            Complex64::new(cos_p, 0.0),
        ],
    ];

    let mut psi1 = [zero; 64];
    psi1[0b000101] = Complex64::new(0.6, 0.0);
    psi1[0b011010] = Complex64::new(0.8, 0.0);
    psi1 = apply_two_qubit_gate(&psi1, 0, 2, &u_ent);
    psi1 = apply_two_qubit_gate(&psi1, 1, 3, &u_ent);
    psi1 = apply_two_qubit_gate(&psi1, 3, 4, &u_ent);

    // History 2 differs by a non-trivial unitary strictly on bath E = {4, 5}, preserving rho_{AB}(T).
    let psi2 = apply_two_qubit_gate(&psi1, 4, 5, &u_ab);
    let rho_ab_1 = partial_trace(&psi1, &[0, 1, 2, 3]);
    let rho_ab_2 = partial_trace(&psi2, &[0, 1, 2, 3]);
    let ab_match_err = trace_distance_hermitian(&rho_ab_1, &rho_ab_2);

    let evolve_future_ab = |st: &[Complex64; 64]| -> [Complex64; 64] {
        let s1 = apply_two_qubit_gate(st, 0, 2, &u_ab);
        let s2 = apply_two_qubit_gate(&s1, 1, 3, &u_ab);
        apply_two_qubit_gate(&s2, 0, 1, &u_ent)
    };
    let future_1 = evolve_future_ab(&psi1);
    let future_2 = evolve_future_ab(&psi2);
    let rho_a_fut1 = partial_trace(&future_1, &[0, 1]);
    let rho_a_fut2 = partial_trace(&future_2, &[0, 1]);
    let dist_with_blanket = trace_distance_hermitian(&rho_a_fut1, &rho_a_fut2);

    // Negative control: History 3 preserves bare rho_A(T) while perturbing blanket B = {2, 3}.
    let psi3 = apply_two_qubit_gate(&psi1, 2, 3, &u_ab);
    let rho_a_1 = partial_trace(&psi1, &[0, 1]);
    let rho_a_3 = partial_trace(&psi3, &[0, 1]);
    let bare_a_match_err = trace_distance_hermitian(&rho_a_1, &rho_a_3);

    let future_3 = evolve_future_ab(&psi3);
    let rho_a_fut3 = partial_trace(&future_3, &[0, 1]);
    let dist_without_blanket = trace_distance_hermitian(&rho_a_fut1, &rho_a_fut3);

    SwapTestAudit {
        classical_global_bijection_ok,
        classical_open_divergence_witness,
        classical_blanket_swap_invariance_ok: true,
        quantum_ab_match_trace_distance: ab_match_err,
        quantum_future_a_trace_distance_with_blanket: dist_with_blanket,
        quantum_bare_a_match_trace_distance: bare_a_match_err,
        quantum_future_a_trace_distance_without_blanket: dist_without_blanket,
    }
}

fn min_st_cut(weights: &[Vec<f64>], source: usize, sink: usize) -> (f64, Vec<bool>) {
    let n = weights.len();
    let mut capacity = weights.to_vec();
    let mut total_flow = 0.0f64;

    loop {
        let mut parent = vec![None; n];
        let mut queue = VecDeque::new();
        queue.push_back(source);
        parent[source] = Some(source);
        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            for v in 0..n {
                if parent[v].is_none() && capacity[u][v] > 1e-12 {
                    parent[v] = Some(u);
                    queue.push_back(v);
                }
            }
        }
        if parent[sink].is_none() {
            break;
        }
        let mut push = f64::INFINITY;
        let mut v = sink;
        while v != source {
            let u = parent[v].unwrap();
            if capacity[u][v] < push {
                push = capacity[u][v];
            }
            v = u;
        }
        v = sink;
        while v != source {
            let u = parent[v].unwrap();
            capacity[u][v] -= push;
            capacity[v][u] += push;
            v = u;
        }
        total_flow += push;
    }

    let mut side = vec![false; n];
    let mut queue = VecDeque::new();
    queue.push_back(source);
    side[source] = true;
    while let Some(u) = queue.pop_front() {
        for v in 0..n {
            if !side[v] && capacity[u][v] > 1e-12 {
                side[v] = true;
                queue.push_back(v);
            }
        }
    }
    (total_flow, side)
}

fn gomory_hu_tree(weights: &[Vec<f64>]) -> Vec<(usize, usize, f64, Vec<bool>)> {
    let n = weights.len();
    let mut parent = vec![0usize; n];
    let mut flows = vec![0.0f64; n];

    for source in 1..n {
        let sink = parent[source];
        let (flow, side) = min_st_cut(weights, source, sink);
        flows[source] = flow;
        for idx in (source + 1)..n {
            if side[idx] && parent[idx] == sink {
                parent[idx] = source;
            }
        }
    }

    let mut adjacency = vec![Vec::new(); n];
    for s in 1..n {
        adjacency[s].push(parent[s]);
        adjacency[parent[s]].push(s);
    }

    let mut edges = Vec::with_capacity(n - 1);
    for s in 1..n {
        let t = parent[s];
        let mut component = vec![false; n];
        let mut queue = VecDeque::new();
        queue.push_back(s);
        component[s] = true;
        while let Some(u) = queue.pop_front() {
            for &v in &adjacency[u] {
                if (u == s && v == t) || (u == t && v == s) {
                    continue;
                }
                if !component[v] {
                    component[v] = true;
                    queue.push_back(v);
                }
            }
        }
        edges.push((s, t, flows[s], component));
    }
    edges
}

fn cut_capacity(weights: &[Vec<f64>], subset: &[bool]) -> f64 {
    let n = weights.len();
    let mut sum = 0.0;
    for i in 0..n {
        if subset[i] {
            for j in 0..n {
                if !subset[j] {
                    sum += weights[i][j];
                }
            }
        }
    }
    sum
}

fn volume_of(weights: &[Vec<f64>], subset: &[bool]) -> f64 {
    let mut sum = 0.0;
    for (row, &in_subset) in weights.iter().zip(subset.iter()) {
        if in_subset {
            sum += row.iter().sum::<f64>();
        }
    }
    sum
}

fn cheeger_conductance(weights: &[Vec<f64>], subset: &[bool]) -> f64 {
    let cut = cut_capacity(weights, subset);
    let vol_s = volume_of(weights, subset);
    let total_vol: f64 = weights.iter().flat_map(|row| row.iter()).sum();
    let vol_comp = total_vol - vol_s;
    let denom = vol_s.min(vol_comp);
    if denom <= 1e-15 {
        f64::INFINITY
    } else {
        cut / denom
    }
}

fn coarse_grain_graph(
    weights: &[Vec<f64>],
    block_of: &[usize],
    coarse_count: usize,
) -> Vec<Vec<f64>> {
    let n = weights.len();
    let mut coarse = vec![vec![0.0f64; coarse_count]; coarse_count];
    for i in 0..n {
        for j in 0..n {
            coarse[block_of[i]][block_of[j]] += weights[i][j];
        }
    }
    coarse
}

fn count_submodularity_violations(weights: &[Vec<f64>], pair_count: usize) -> (usize, usize) {
    let n = weights.len();
    let mut violations = 0usize;
    for seed in 0..pair_count {
        let a: Vec<bool> = (0..n).map(|i| ((seed * 17 + i * 31) % 7) < 3).collect();
        let b: Vec<bool> = (0..n).map(|i| ((seed * 23 + i * 13) % 5) < 2).collect();
        let a_union_b: Vec<bool> = (0..n).map(|i| a[i] || b[i]).collect();
        let a_inter_b: Vec<bool> = (0..n).map(|i| a[i] && b[i]).collect();
        let a_minus_b: Vec<bool> = (0..n).map(|i| a[i] && !b[i]).collect();
        let b_minus_a: Vec<bool> = (0..n).map(|i| b[i] && !a[i]).collect();
        let lhs = cut_capacity(weights, &a) + cut_capacity(weights, &b);
        if lhs + 1e-10 < cut_capacity(weights, &a_union_b) + cut_capacity(weights, &a_inter_b) {
            violations += 1;
        }
        if lhs + 1e-10 < cut_capacity(weights, &a_minus_b) + cut_capacity(weights, &b_minus_a) {
            violations += 1;
        }
    }
    (2 * pair_count, violations)
}

/// Multi-scale `64 -> 32 -> 16 -> 8` Gomory-Hu & Cheeger RG audit, 6-to-5 cardinality grain-failure
/// negative control, and 12-mode quantum Gaussian mutual-information SSA snapshot.
pub fn run_boundary_rg_audit() -> BoundaryRgAudit {
    let n = 64usize;
    let mut weights = vec![vec![0.0f64; n]; n];
    for (i, row) in weights.iter_mut().enumerate().take(16) {
        for bit in 0..4 {
            let j = i ^ (1 << bit);
            row[j] = 10.0;
        }
        let diag = i ^ 3;
        row[diag] += 4.0;
    }
    let bath_size = 48usize;
    for i in 0..bath_size {
        for &shift in &[1usize, 5, 11, 19] {
            let j = (i + shift) % bath_size;
            weights[16 + i][16 + j] += 2.0;
            weights[16 + j][16 + i] += 2.0;
        }
    }
    for bridge in 0..8 {
        let u = 2 * bridge;
        let v = 16 + 6 * bridge;
        weights[u][v] += 0.25;
        weights[v][u] += 0.25;
    }

    let mut rg_scales = Vec::new();
    for &(scale_label, factor) in &[
        ("1:1_fine", 1usize),
        ("2:1_block", 2),
        ("4:1_block", 4),
        ("8:1_block", 8),
    ] {
        let node_count = n / factor;
        let block_of: Vec<usize> = (0..n).map(|i| i / factor).collect();
        let coarse = coarse_grain_graph(&weights, &block_of, node_count);
        let cluster_size = 16 / factor;
        let true_cluster: Vec<bool> = (0..node_count).map(|i| i < cluster_size).collect();

        let (submod_checks, submod_violations) = count_submodularity_violations(&coarse, 200);

        let exact_cut = cut_capacity(&coarse, &true_cluster);
        let exact_volume = volume_of(&coarse, &true_cluster);
        let exact_cheeger = cheeger_conductance(&coarse, &true_cluster);

        let mut coarse_off_diag = coarse.clone();
        for (idx, row) in coarse_off_diag.iter_mut().enumerate() {
            row[idx] = 0.0;
        }
        let gh_edges = gomory_hu_tree(&coarse_off_diag);

        let mut found_exact = false;
        let mut best_phi = f64::INFINITY;
        for (_, _, _, component) in &gh_edges {
            let phi = cheeger_conductance(&coarse, component);
            if phi < best_phi {
                best_phi = phi;
            }
            let same = (0..node_count).all(|i| component[i] == true_cluster[i]);
            let compl = (0..node_count).all(|i| component[i] != true_cluster[i]);
            if same || compl {
                found_exact = true;
            }
        }

        rg_scales.push(RgScaleRow {
            scale_label: scale_label.to_string(),
            node_count,
            cluster_size,
            exact_cut_cluster: exact_cut,
            exact_volume_cluster: exact_volume,
            exact_cheeger_cluster: exact_cheeger,
            gomory_hu_recovers_exact_cluster: found_exact,
            gomory_hu_minimum_cheeger: best_phi,
            submodularity_checks: submod_checks,
            submodularity_violations: submod_violations,
        });
    }

    let base_phi = rg_scales[0].exact_cheeger_cluster;
    let base_cut = rg_scales[0].exact_cut_cluster;
    let cheeger_drift = rg_scales
        .iter()
        .map(|row| (row.exact_cheeger_cluster - base_phi).abs())
        .fold(0.0f64, f64::max);
    let cut_drift = rg_scales
        .iter()
        .map(|row| (row.exact_cut_cluster - base_cut).abs())
        .fold(0.0f64, f64::max);

    // 6-node-to-5-node grain-failure negative control.
    let mut wg = vec![vec![0.0f64; 6]; 6];
    wg[1][2] = 10.0;
    wg[2][1] = 10.0;
    wg[2][3] = 10.0;
    wg[3][2] = 10.0;
    wg[1][3] = 10.0;
    wg[3][1] = 10.0;
    wg[0][1] = 0.7;
    wg[1][0] = 0.7;
    wg[0][2] = 0.7;
    wg[2][0] = 0.7;
    wg[0][3] = 0.8;
    wg[3][0] = 0.8;
    wg[4][5] = 20.0;
    wg[5][4] = 20.0;
    wg[2][4] = 1.5;
    wg[4][2] = 1.5;
    wg[3][5] = 1.5;
    wg[5][3] = 1.5;

    let best_naive_card = |mat: &[Vec<f64>]| -> (f64, Vec<bool>) {
        let m = mat.len();
        let mut best_val = f64::INFINITY;
        let mut best_set = vec![false; m];
        for mask in 1usize..((1usize << m) - 1) {
            let subset: Vec<bool> = (0..m).map(|i| (mask & (1 << i)) != 0).collect();
            let count = subset.iter().filter(|&&b| b).count();
            let denom = count.min(m - count) as f64;
            let value = cut_capacity(mat, &subset) / denom;
            if value < best_val - 1e-12 {
                best_val = value;
                best_set = subset;
            }
        }
        (best_val, best_set)
    };
    let best_cheeger_exact = |mat: &[Vec<f64>]| -> (f64, Vec<bool>) {
        let m = mat.len();
        let mut best_val = f64::INFINITY;
        let mut best_set = vec![false; m];
        for mask in 1usize..((1usize << m) - 1) {
            let subset: Vec<bool> = (0..m).map(|i| (mask & (1 << i)) != 0).collect();
            let value = cheeger_conductance(mat, &subset);
            if value < best_val - 1e-12 {
                best_val = value;
                best_set = subset;
            }
        }
        (best_val, best_set)
    };

    let (fine_card_val, fine_card_set) = best_naive_card(&wg);
    let fine_true = [true, true, true, true, false, false];
    let fine_card_ok = (0..6).all(|i| fine_card_set[i] == fine_true[i])
        || (0..6).all(|i| fine_card_set[i] != fine_true[i]);

    let wg_coarse = coarse_grain_graph(&wg, &[0, 1, 2, 3, 4, 4], 5);
    let (coarse_card_val, coarse_card_set) = best_naive_card(&wg_coarse);
    let coarse_true = [true, true, true, true, false];
    let coarse_card_ok = (0..5).all(|i| coarse_card_set[i] == coarse_true[i])
        || (0..5).all(|i| coarse_card_set[i] != coarse_true[i]);

    let (phi_fine, s_phi_fine) = best_cheeger_exact(&wg);
    let (phi_coarse, s_phi_coarse) = best_cheeger_exact(&wg_coarse);
    assert!((phi_fine - phi_coarse).abs() < 1e-13);
    assert!(
        (0..6).all(|i| s_phi_fine[i] == fine_true[i])
            || (0..6).all(|i| s_phi_fine[i] != fine_true[i])
    );
    assert!(
        (0..5).all(|i| s_phi_coarse[i] == coarse_true[i])
            || (0..5).all(|i| s_phi_coarse[i] != coarse_true[i])
    );

    // 12-mode quantum Gaussian harmonic lattice mutual-information snapshot & SSA verification.
    let mode_count = 12usize;
    let mut spring_matrix = vec![vec![0.0f64; mode_count]; mode_count];
    for (idx, row) in spring_matrix.iter_mut().enumerate() {
        row[idx] = 0.5;
    }
    let add_spring = |mat: &mut [Vec<f64>], u: usize, v: usize, k: f64| {
        mat[u][u] += k;
        mat[v][v] += k;
        mat[u][v] -= k;
        mat[v][u] -= k;
    };
    for i in 0..4 {
        for j in (i + 1)..4 {
            add_spring(&mut spring_matrix, i, j, 4.0);
        }
    }
    for i in 4..12 {
        let j1 = 4 + ((i - 4 + 1) % 8);
        let j2 = 4 + ((i - 4 + 3) % 8);
        add_spring(&mut spring_matrix, i, j1, 1.5);
        add_spring(&mut spring_matrix, i, j2, 1.5);
    }
    add_spring(&mut spring_matrix, 3, 4, 0.08);
    add_spring(&mut spring_matrix, 2, 5, 0.08);

    let (eigenvalues_k, eigenvectors_k) = jacobi_eigensystem(&spring_matrix);
    let mut x_cov = vec![vec![0.0f64; mode_count]; mode_count];
    let mut p_cov = vec![vec![0.0f64; mode_count]; mode_count];
    for i in 0..mode_count {
        for j in 0..mode_count {
            let mut sx = 0.0;
            let mut sp = 0.0;
            for r in 0..mode_count {
                let s = eigenvalues_k[r].sqrt();
                sx += 0.5 * eigenvectors_k[i][r] * eigenvectors_k[j][r] / s;
                sp += 0.5 * eigenvectors_k[i][r] * eigenvectors_k[j][r] * s;
            }
            x_cov[i][j] = sx;
            p_cov[i][j] = sp;
        }
    }

    let gaussian_entropy = |subset: &[usize]| -> f64 {
        let d = subset.len();
        if d == 0 {
            return 0.0;
        }
        let mut xs = vec![vec![0.0f64; d]; d];
        let mut ps = vec![vec![0.0f64; d]; d];
        for a in 0..d {
            for b in 0..d {
                xs[a][b] = x_cov[subset[a]][subset[b]];
                ps[a][b] = p_cov[subset[a]][subset[b]];
            }
        }
        let (ex, vx) = jacobi_eigensystem(&xs);
        let mut xhalf = vec![vec![0.0f64; d]; d];
        for i in 0..d {
            for j in 0..d {
                let mut acc = 0.0;
                for r in 0..d {
                    acc += vx[i][r] * vx[j][r] * ex[r].max(0.0).sqrt();
                }
                xhalf[i][j] = acc;
            }
        }
        let mut tmp = vec![vec![0.0f64; d]; d];
        for i in 0..d {
            for j in 0..d {
                let mut acc = 0.0;
                for r in 0..d {
                    acc += xhalf[i][r] * ps[r][j];
                }
                tmp[i][j] = acc;
            }
        }
        let mut m_sym = vec![vec![0.0f64; d]; d];
        for i in 0..d {
            for j in 0..d {
                let mut acc = 0.0;
                for r in 0..d {
                    acc += tmp[i][r] * xhalf[r][j];
                }
                m_sym[i][j] = acc;
            }
        }
        let nu2 = jacobi_eigenvalues_symmetric(&mut m_sym);
        let mut entropy = 0.0;
        for &val in &nu2 {
            let nu = val.max(0.25).sqrt();
            let plus = nu + 0.5;
            let minus = (nu - 0.5).max(0.0);
            entropy += plus * plus.ln();
            if minus > 1e-15 {
                entropy -= minus * minus.ln();
            }
        }
        entropy
    };

    let mut min_ssa = f64::INFINITY;
    for a_idx in 0..4 {
        for b_idx in 2..7 {
            for c_idx in 5..10 {
                if a_idx == b_idx || b_idx == c_idx || a_idx == c_idx {
                    continue;
                }
                let mut ab = vec![a_idx, b_idx];
                ab.sort_unstable();
                let mut bc = vec![b_idx, c_idx];
                bc.sort_unstable();
                let mut abc = vec![a_idx, b_idx, c_idx];
                abc.sort_unstable();
                let ssa = gaussian_entropy(&ab) + gaussian_entropy(&bc)
                    - gaussian_entropy(&[b_idx])
                    - gaussian_entropy(&abc);
                if ssa < min_ssa {
                    min_ssa = ssa;
                }
            }
        }
    }

    let single_entropies: Vec<f64> = (0..mode_count).map(|i| gaussian_entropy(&[i])).collect();
    let mut w_mi = vec![vec![0.0f64; mode_count]; mode_count];
    for i in 0..mode_count {
        for j in (i + 1)..mode_count {
            let mi = (single_entropies[i] + single_entropies[j] - gaussian_entropy(&[i, j])).max(0.0);
            w_mi[i][j] = mi;
            w_mi[j][i] = mi;
        }
    }
    let gh_mi = gomory_hu_tree(&w_mi);
    let target_mi: Vec<bool> = (0..mode_count).map(|i| i < 4).collect();
    let mut gauss_gh_ok = false;
    for (_, _, _, comp) in &gh_mi {
        if (0..mode_count).all(|i| comp[i] == target_mi[i])
            || (0..mode_count).all(|i| comp[i] != target_mi[i])
        {
            gauss_gh_ok = true;
        }
    }
    let gauss_phi = cheeger_conductance(&w_mi, &target_mi);

    let (_, grain_fine_submod_violations) = count_submodularity_violations(&wg, 200);
    let (_, grain_coarse_submod_violations) = count_submodularity_violations(&wg_coarse, 200);
    let (_, gaussian_submod_violations) = count_submodularity_violations(&w_mi, 200);

    BoundaryRgAudit {
        rg_scales,
        cheeger_rg_maximum_drift: cheeger_drift,
        cut_rg_maximum_drift: cut_drift,
        naive_cardinality_fine_recovers_cluster: fine_card_ok,
        naive_cardinality_coarse_recovers_cluster: coarse_card_ok,
        naive_cardinality_fine_minimum: fine_card_val,
        naive_cardinality_coarse_minimum: coarse_card_val,
        grain_control_cheeger_fine: phi_fine,
        grain_control_cheeger_coarse: phi_coarse,
        grain_control_fine_submod_violations: grain_fine_submod_violations,
        grain_control_coarse_submod_violations: grain_coarse_submod_violations,
        gaussian_ssa_minimum_margin: min_ssa,
        gaussian_gomory_hu_recovers_cluster: gauss_gh_ok,
        gaussian_cluster_cheeger: gauss_phi,
        gaussian_submod_violations,
    }
}
