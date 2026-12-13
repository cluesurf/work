//! Weighted and parabolic `O(1 / n^2)` frustration-free gap bootstrap verifier,
//! Nachtergaele martingale overlap auditor (AKLT and Majumdar-Ghosh), non-frustration-free
//! periodic spin-1 Heisenberg frustration defect analyzer, and Weyl perturbation window check.

use base::linalg::{symmetric_eigen_sorted, symmetric_eigenvalues};
use num_rational::Ratio;
use serde::Serialize;

/// Exact rational summary of parabolic versus uniform Knabe weights for block length `n`.
#[derive(Debug, Clone, Serialize)]
pub struct ParabolicWeightAudit {
    pub n: usize,
    pub sum_raw: i128,
    pub w0_raw: i128,
    pub w1_raw: i128,
    pub dirichlet_raw: i128,
    pub strict_autocorr_dominance: bool,
    pub peak_threshold_num: i128,
    pub peak_threshold_den: i128,
    pub peak_threshold: f64,
    pub mean_threshold_num: i128,
    pub mean_threshold_den: i128,
    pub mean_threshold: f64,
    pub uniform_threshold: f64,
}

/// Finite-size spectral gap and Knabe versus parabolic bootstrap verdict for a spin-1 projector chain.
#[derive(Debug, Clone, Serialize)]
pub struct Spin1BootstrapPoint {
    pub anisotropy: f64,
    pub n_bonds: usize,
    pub n_sites: usize,
    pub ground_degeneracy: usize,
    pub uniform_gap: f64,
    pub uniform_threshold: f64,
    pub uniform_gap_lower_bound: f64,
    pub uniform_certifies_gap: bool,
    pub parabolic_peak_gap: f64,
    pub parabolic_peak_threshold: f64,
    pub parabolic_peak_gap_lower_bound: f64,
    pub parabolic_peak_certifies_gap: bool,
    pub parabolic_mean_gap: f64,
    pub parabolic_mean_threshold: f64,
    pub parabolic_mean_gap_lower_bound: f64,
    pub parabolic_mean_certifies_gap: bool,
}

/// Nachtergaele coarse-grained `m`-site block martingale audit row on a `3m`-site window:
/// `G_0 = G_{[0, m-1]}`, `G_1 = G_{[0, 2m-1]}`, `G_2 = G_{[0, 3m-1]}`, and `g_1 = G_{[m, 3m-1]}`.
#[derive(Debug, Clone, Serialize)]
pub struct MartingaleRow {
    pub model: String,
    pub step_m: usize,
    pub block_sites: usize,
    pub total_sites: usize,
    pub cover_multiplicity: usize,
    pub block_gap: f64,
    pub prefix_gap: Option<f64>,
    pub epsilon: f64,
    pub inv_sqrt_2: f64,
    pub commutator_norm_g1_g0: f64,
    pub ground_proj_err_g1_g2: f64,
    pub martingale_gap_floor: f64,
    pub certifies_gap: bool,
}

/// Non-frustration-free periodic `D = 0` spin-1 Heisenberg frustration defect row.
#[derive(Debug, Clone, Serialize)]
pub struct FrustrationDefectRow {
    pub ring_length: usize,
    pub ring_ground_energy: f64,
    pub ring_energy_density: f64,
    pub ring_spectral_gap: f64,
    pub block_bonds: usize,
    pub block_ground_energy: f64,
    pub block_energy_density: f64,
    pub block_gap: f64,
    pub delta_frust: f64,
    pub anderson_holds: bool,
    pub shifted_bound_crossover_l: Option<f64>,
}

/// Weyl perturbation stability verification row on a finite AKLT chain.
#[derive(Debug, Clone, Serialize)]
pub struct WeylCheckRow {
    pub n_sites: usize,
    pub lambda: f64,
    pub perturbation_op_norm: f64,
    pub unperturbed_gap: f64,
    pub perturbed_gap: f64,
    pub weyl_lower_bound: f64,
    pub bound_holds: bool,
}

/// Complete report for the spectral-gap bootstrap and frustration-obstruction engine.
#[derive(Debug, Clone, Serialize)]
pub struct GapBootstrapReport {
    pub parabolic_identities: Vec<ParabolicWeightAudit>,
    pub aklt_scan: Vec<Spin1BootstrapPoint>,
    pub deformed_aklt_separation: Vec<Spin1BootstrapPoint>,
    pub separation_witness_found: bool,
    pub martingale_aklt: Vec<MartingaleRow>,
    pub martingale_majumdar_ghosh: Vec<MartingaleRow>,
    pub heisenberg_frustration_defect: Vec<FrustrationDefectRow>,
    pub weyl_stability: Vec<WeylCheckRow>,
}

/// Exact rational verification of the parabolic weight sums, discrete Dirichlet identity,
/// quintic autocorrelation `30 W_d`, and strict dominance `W_d < W_1` (`2 <= d <= n - 1`).
pub fn audit_parabolic_weights_exact(n: usize) -> ParabolicWeightAudit {
    assert!(n >= 2);
    let n_i = n as i128;
    let w: Vec<i128> = (1..=n_i).map(|k| k * (n_i + 1 - k)).collect();
    let sum_raw: i128 = w.iter().sum();
    assert_eq!(6 * sum_raw, n_i * (n_i + 1) * (n_i + 2));

    let auto = |d: usize| -> i128 {
        if d >= n {
            return 0;
        }
        (0..(n - d)).map(|k| w[k] * w[k + d]).sum()
    };

    let w0_raw = auto(0);
    let w1_raw = auto(1);
    assert_eq!(w0_raw - w1_raw, sum_raw);
    assert_eq!(30 * w1_raw, (n_i - 1) * n_i * (n_i + 1) * (n_i + 2) * (n_i + 3));

    // Verify discrete Dirichlet energy 2(W_0 - W_1) = sum_{k=0}^n (w_{k+1} - w_k)^2.
    let w_ext = |k: usize| -> i128 {
        if k >= 1 && k <= n {
            w[k - 1]
        } else {
            0
        }
    };
    let dirichlet_raw: i128 = (0..=n)
        .map(|k| {
            let d = w_ext(k + 1) - w_ext(k);
            d * d
        })
        .sum();
    assert_eq!(dirichlet_raw, 2 * (w0_raw - w1_raw));

    // Verify exact quintic polynomial 30 W_d and strict dominance W_d < W_1 for 2 <= d <= n - 1.
    let mut strict_dom = true;
    for d in 0..n {
        let wd = auto(d);
        let d_i = d as i128;
        let m_i = n_i + 1 - d_i;
        let n1 = n_i + 1;
        let poly = m_i * (m_i * m_i - 1) * (n1 * n1 + 3 * d_i * n1 + d_i * d_i + 1);
        assert_eq!(30 * wd, poly);
        if d >= 2 && !(wd < w1_raw) {
            strict_dom = false;
        }
    }

    let peak_thresh = Ratio::new(4, (n_i + 1) * (n_i + 1));
    let mean_thresh = Ratio::new(6, (n_i + 1) * (n_i + 2));

    ParabolicWeightAudit {
        n,
        sum_raw,
        w0_raw,
        w1_raw,
        dirichlet_raw,
        strict_autocorr_dominance: strict_dom,
        peak_threshold_num: *peak_thresh.numer(),
        peak_threshold_den: *peak_thresh.denom(),
        peak_threshold: (*peak_thresh.numer() as f64) / (*peak_thresh.denom() as f64),
        mean_threshold_num: *mean_thresh.numer(),
        mean_threshold_den: *mean_thresh.denom(),
        mean_threshold: (*mean_thresh.numer() as f64) / (*mean_thresh.denom() as f64),
        uniform_threshold: 1.0 / (n as f64),
    }
}

/// Exact two-site rank-5 orthogonal projector `h_a` (`9 x 9`, real symmetric) for the
/// `U(1)`-conserving anisotropic AKLT MPS family with parameter `a > 0`.
/// At `a = 1.0`, `h_a` equals the exact isotropic spin-1 AKLT `S = 2` projector `P^{(2)}`.
/// Local site basis: `0 -> |+1>`, `1 -> |0>`, `2 -> |-1>`.
pub fn spin1_anisotropic_aklt_projector(a: f64) -> [f64; 81] {
    assert!(a > 0.0);
    let mut h = [0.0f64; 81];
    let add_rank1 = |mat: &mut [f64; 81], v: &[f64; 9]| {
        for r in 0..9 {
            for c in 0..9 {
                mat[r * 9 + c] += v[r] * v[c];
            }
        }
    };

    // Index helper: state (s1, s2) -> 3 * s1 + s2.
    // Sz = +2: |+, +> -> index 0
    let mut v_p2 = [0.0; 9];
    v_p2[0] = 1.0;
    add_rank1(&mut h, &v_p2);

    // Sz = +1: (|+, 0> + |0, +>) / sqrt(2) -> indices 1, 3
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let mut v_p1 = [0.0; 9];
    v_p1[1] = inv_s2;
    v_p1[3] = inv_s2;
    add_rank1(&mut h, &v_p1);

    // Sz = 0: (2 |0, 0> + a^2 |+, -> + a^2 |-, +>) / sqrt(4 + 2 a^4) -> indices 4, 2, 6
    let a2 = a * a;
    let norm0 = (4.0 + 2.0 * a2 * a2).sqrt();
    let mut v_0 = [0.0; 9];
    v_0[4] = 2.0 / norm0;
    v_0[2] = a2 / norm0;
    v_0[6] = a2 / norm0;
    add_rank1(&mut h, &v_0);

    // Sz = -1: (|0, -> + |-, 0>) / sqrt(2) -> indices 5, 7
    let mut v_m1 = [0.0; 9];
    v_m1[5] = inv_s2;
    v_m1[7] = inv_s2;
    add_rank1(&mut h, &v_m1);

    // Sz = -2: |-, -> -> index 8
    let mut v_m2 = [0.0; 9];
    v_m2[8] = 1.0;
    add_rank1(&mut h, &v_m2);

    h
}

/// Exact two-site spin-1 Heisenberg bond interaction `S_1 . S_2 + 2 I` (`9 x 9`, PSD with spectrum `{0, 1, 3}`).
pub fn spin1_heisenberg_bond_shifted() -> [f64; 81] {
    let sz = [1.0, 0.0, -1.0];
    let mut h = [0.0f64; 81];
    for s1 in 0..3 {
        for s2 in 0..3 {
            let row = s1 * 3 + s2;
            h[row * 9 + row] = sz[s1] * sz[s2] + 2.0;
        }
    }
    // (1/2) (S+_1 S-_2 + S-_1 S+_2): S+|0> = sqrt(2)|+>, S+|-> = sqrt(2)|0>, so off-diag is 1.0
    // Pairs: (0,1) <-> (1,0), (0,2) <-> (1,1), (1,1) <-> (2,0), (1,2) <-> (2,1).
    let pairs = [(1usize, 3usize), (2, 4), (4, 6), (5, 7)];
    for (a, b) in pairs {
        h[a * 9 + b] += 1.0;
        h[b * 9 + a] += 1.0;
    }
    h
}

/// Enumerates basis states of `n_sites` spin-1 sites grouped by total `S^z = target_sz`.
fn spin1_sz_sector_basis(n_sites: usize, target_sz: i32) -> (Vec<usize>, Vec<i32>) {
    let dim = 3usize.pow(n_sites as u32);
    let mut states = Vec::new();
    let mut state_to_idx = vec![-1i32; dim];
    for st in 0..dim {
        let mut tmp = st;
        let mut sz = 0i32;
        for _ in 0..n_sites {
            let d = tmp % 3;
            sz += 1 - (d as i32);
            tmp /= 3;
        }
        if sz == target_sz {
            state_to_idx[st] = states.len() as i32;
            states.push(st);
        }
    }
    (states, state_to_idx)
}

/// Builds a dense real symmetric `S^z`-sector matrix for a weighted open/periodic spin-1 chain
/// with uniform two-site interaction `bond_op` (`9 x 9`, `S^z`-conserving).
fn build_spin1_sector_matrix(
    n_sites: usize,
    target_sz: i32,
    bonds: &[(usize, usize, f64)],
    bond_op: &[f64; 81],
) -> (usize, Vec<f64>) {
    let (states, state_to_idx) = spin1_sz_sector_basis(n_sites, target_sz);
    let m = states.len();
    let mut mat = vec![0.0f64; m * m];
    let mut pow3 = vec![1usize; n_sites];
    for i in 1..n_sites {
        pow3[i] = pow3[i - 1] * 3;
    }

    for (row_idx, &st) in states.iter().enumerate() {
        for &(i, j, weight) in bonds {
            let pi = pow3[i];
            let pj = pow3[j];
            let si = (st / pi) % 3;
            let sj = (st / pj) % 3;
            let local_in = si * 3 + sj;
            let base_st = st - si * pi - sj * pj;
            for ti in 0..3 {
                for tj in 0..3 {
                    let val = bond_op[(ti * 3 + tj) * 9 + local_in];
                    if val != 0.0 {
                        let out_st = base_st + ti * pi + tj * pj;
                        let col_idx = state_to_idx[out_st];
                        if col_idx >= 0 {
                            mat[row_idx * m + (col_idx as usize)] += weight * val;
                        }
                    }
                }
            }
        }
    }
    (m, mat)
}

/// Computes all lowest eigenvalues across every `S^z >= 0` sector (exact full spectrum by spin-flip
/// symmetry) of a weighted `S^z`-conserving spin-1 chain.
fn spin1_weighted_chain_spectrum(
    n_sites: usize,
    bonds: &[(usize, usize, f64)],
    bond_op: &[f64; 81],
) -> Vec<f64> {
    let mut all_eigs = Vec::new();
    for sz in 0..=(n_sites as i32) {
        let (m, mat) = build_spin1_sector_matrix(n_sites, sz, bonds, bond_op);
        if m == 0 {
            continue;
        }
        let eigs = symmetric_eigenvalues(m, &mat);
        for &e in &eigs {
            all_eigs.push(e);
            if sz > 0 {
                all_eigs.push(e);
            }
        }
    }
    all_eigs.sort_by(|a, b| a.total_cmp(b));
    all_eigs
}

/// Evaluates uniform Knabe, peak-normalized parabolic, and mean-normalized parabolic gap bootstrap
/// bounds for an open `n_bonds`-bond (`n_bonds + 1`-site) spin-1 anisotropic AKLT projector chain.
pub fn evaluate_spin1_projector_bootstrap(a: f64, n_bonds: usize) -> Spin1BootstrapPoint {
    assert!(n_bonds >= 2);
    let n_sites = n_bonds + 1;
    let bond_op = spin1_anisotropic_aklt_projector(a);

    let unif_bonds: Vec<(usize, usize, f64)> = (0..n_bonds).map(|k| (k, k + 1, 1.0)).collect();
    let eigs_unif = spin1_weighted_chain_spectrum(n_sites, &unif_bonds, &bond_op);
    let gs_deg = eigs_unif.iter().filter(|&&e| e.abs() < 1e-10).count();
    assert_eq!(gs_deg, 4, "frustration-free AKLT open chain must have 4-fold ground degeneracy");
    let uniform_gap = eigs_unif[gs_deg];

    let n_f = n_bonds as f64;
    let peak_bonds: Vec<(usize, usize, f64)> = (0..n_bonds)
        .map(|k| {
            let kf = (k + 1) as f64;
            let u = 4.0 * kf * (n_f + 1.0 - kf) / ((n_f + 1.0) * (n_f + 1.0));
            (k, k + 1, u)
        })
        .collect();
    let eigs_peak = spin1_weighted_chain_spectrum(n_sites, &peak_bonds, &bond_op);
    let gs_deg_peak = eigs_peak.iter().filter(|&&e| e.abs() < 1e-10).count();
    assert_eq!(gs_deg_peak, 4);
    let parabolic_peak_gap = eigs_peak[gs_deg_peak];

    // Mean-normalized weights v_k = (3(n+1) / (2(n+2))) u_k -> gap scales by the exact same constant.
    let mean_scale = 1.5 * (n_f + 1.0) / (n_f + 2.0);
    let parabolic_mean_gap = parabolic_peak_gap * mean_scale;

    let uniform_threshold = 1.0 / n_f;
    let uniform_gap_lower_bound = (n_f / (n_f - 1.0)) * (uniform_gap - uniform_threshold);

    let parabolic_peak_threshold = 4.0 / ((n_f + 1.0) * (n_f + 1.0));
    let peak_prefactor = 5.0 * (n_f + 1.0) * (n_f + 1.0) / (4.0 * (n_f - 1.0) * (n_f + 3.0));
    let parabolic_peak_gap_lower_bound =
        peak_prefactor * (parabolic_peak_gap - parabolic_peak_threshold);

    let parabolic_mean_threshold = 6.0 / ((n_f + 1.0) * (n_f + 2.0));
    let mean_prefactor = 5.0 * (n_f + 1.0) * (n_f + 2.0) / (6.0 * (n_f - 1.0) * (n_f + 3.0));
    let parabolic_mean_gap_lower_bound =
        mean_prefactor * (parabolic_mean_gap - parabolic_mean_threshold);

    // Scale invariance check: peak and mean lower bounds on Delta_inf must match to machine precision.
    assert!(
        (parabolic_peak_gap_lower_bound - parabolic_mean_gap_lower_bound).abs() < 1e-12,
        "scale invariance of parabolic bootstrap lower bound failed"
    );

    Spin1BootstrapPoint {
        anisotropy: a,
        n_bonds,
        n_sites,
        ground_degeneracy: gs_deg,
        uniform_gap,
        uniform_threshold,
        uniform_gap_lower_bound,
        uniform_certifies_gap: uniform_gap_lower_bound > 0.0,
        parabolic_peak_gap,
        parabolic_peak_threshold,
        parabolic_peak_gap_lower_bound,
        parabolic_peak_certifies_gap: parabolic_peak_gap_lower_bound > 0.0,
        parabolic_mean_gap,
        parabolic_mean_threshold,
        parabolic_mean_gap_lower_bound,
        parabolic_mean_certifies_gap: parabolic_mean_gap_lower_bound > 0.0,
    }
}

/// Computes the exact ground-space projector matrix `P` (`m x m`) from a dense symmetric matrix
/// `H` (`m x m`) whose ground energy is `0` (nullspace tolerance `1e-10`).
fn ground_space_projector(m: usize, h_mat: &[f64]) -> (Vec<f64>, f64) {
    let (vals, vecs) = symmetric_eigen_sorted(m, h_mat);
    let mut proj = vec![0.0f64; m * m];
    let mut gap = f64::INFINITY;
    for k in 0..m {
        if vals[k].abs() < 1e-10 {
            for r in 0..m {
                let vr = vecs[r * m + k];
                for c in 0..m {
                    proj[r * m + c] += vr * vecs[c * m + k];
                }
            }
        } else if gap.is_infinite() {
            gap = vals[k];
        }
    }
    (proj, gap)
}

/// Operator norm `||G_A G_B - G_AB||_op = sqrt(lambda_max(G_A G_B G_A - G_AB))` for commuting-inclusion
/// orthogonal projectors `G_AB <= G_A`, `G_AB <= G_B`.
fn projector_overlap_epsilon(m: usize, ga: &[f64], gb: &[f64], gab: &[f64]) -> f64 {
    let mut gba = vec![0.0f64; m * m];
    for r in 0..m {
        for c in 0..m {
            let mut s = 0.0;
            for k in 0..m {
                s += gb[r * m + k] * ga[k * m + c];
            }
            gba[r * m + c] = s;
        }
    }
    let mut diff = vec![0.0f64; m * m];
    for r in 0..m {
        for c in 0..m {
            let mut s = 0.0;
            for k in 0..m {
                s += ga[r * m + k] * gba[k * m + c];
            }
            diff[r * m + c] = s - gab[r * m + c];
        }
    }
    let eigs = symmetric_eigenvalues(m, &diff);
    let max_eig = eigs.into_iter().fold(0.0f64, f64::max).max(0.0);
    max_eig.sqrt()
}

/// Identity matrix `I_m` (`m x m` row-major).
fn identity_matrix(m: usize) -> Vec<f64> {
    let mut id = vec![0.0f64; m * m];
    for i in 0..m {
        id[i * m + i] = 1.0;
    }
    id
}

/// Computes squared Frobenius norms `(||g1 * g0 - g0 * g1||_F^2, ||g1 * g2 - g2||_F^2)`
/// inside a symmetry sector of dimension `m`.
fn projector_commutator_and_inclusion_sq(
    m: usize,
    g1: &[f64],
    g0: &[f64],
    g2: &[f64],
) -> (f64, f64) {
    let mut comm_sq = 0.0f64;
    let mut incl_sq = 0.0f64;
    for r in 0..m {
        for c in 0..m {
            let mut g1g0 = 0.0;
            let mut g0g1 = 0.0;
            let mut g1g2 = 0.0;
            for k in 0..m {
                g1g0 += g1[r * m + k] * g0[k * m + c];
                g0g1 += g0[r * m + k] * g1[k * m + c];
                g1g2 += g1[r * m + k] * g2[k * m + c];
            }
            let dc = g1g0 - g0g1;
            let di = g1g2 - g2[r * m + c];
            comm_sq += dc * dc;
            incl_sq += di * di;
        }
    }
    (comm_sq, incl_sq)
}

/// Exact Nachtergaele coarse-grained `m`-site block martingale audit on the isotropic spin-1 AKLT
/// chain (`step_m >= 1`, `2m`-site block `g_1 = G_{[m, 3m-1]}`, `3m`-site window `[0, 3m-1]`).
/// Because `supp(g_1) = [m, 3m-1]` and `supp(G_0) = [0, m-1]` are disjoint, `[g_1, G_0] = 0` holds
/// identically, and every nearest-neighbor bond is covered by at most `d = 2` consecutive `2m`-site
/// blocks.
pub fn audit_martingale_aklt(step_m: usize) -> MartingaleRow {
    assert!(step_m >= 1);
    let block_sites = 2 * step_m;
    let total_sites = 3 * step_m;
    let bond_op = spin1_anisotropic_aklt_projector(1.0);

    // Prefix [0, m-1] (0 bonds when m = 1, so G_0 = I), [0, 2m-1], [0, 3m-1], and block [m, 3m-1].
    let bonds_g0: Vec<(usize, usize, f64)> =
        (0..step_m.saturating_sub(1)).map(|k| (k, k + 1, 1.0)).collect();
    let bonds_g1_prefix: Vec<(usize, usize, f64)> =
        (0..(2 * step_m - 1)).map(|k| (k, k + 1, 1.0)).collect();
    let bonds_g2_prefix: Vec<(usize, usize, f64)> =
        (0..(3 * step_m - 1)).map(|k| (k, k + 1, 1.0)).collect();
    let bonds_g1_local: Vec<(usize, usize, f64)> =
        (step_m..(3 * step_m - 1)).map(|k| (k, k + 1, 1.0)).collect();

    let mut max_eps = 0.0f64;
    let mut min_block_gap = f64::INFINITY;
    let mut min_prefix_gap = f64::INFINITY;
    let mut total_comm_sq = 0.0f64;
    let mut total_incl_sq = 0.0f64;

    for sz in 0..=(total_sites as i32) {
        let (m, h_g1_prefix) = build_spin1_sector_matrix(total_sites, sz, &bonds_g1_prefix, &bond_op);
        if m == 0 {
            continue;
        }
        let (_, h_g2_prefix) = build_spin1_sector_matrix(total_sites, sz, &bonds_g2_prefix, &bond_op);
        let (_, h_g1_local) = build_spin1_sector_matrix(total_sites, sz, &bonds_g1_local, &bond_op);

        let (g0_proj, gap_p) = if bonds_g0.is_empty() {
            (identity_matrix(m), f64::INFINITY)
        } else {
            let (_, h_g0) = build_spin1_sector_matrix(total_sites, sz, &bonds_g0, &bond_op);
            ground_space_projector(m, &h_g0)
        };
        let (g1_prefix_proj, gap_b) = ground_space_projector(m, &h_g1_prefix);
        let (g2_prefix_proj, _) = ground_space_projector(m, &h_g2_prefix);
        let (g1_local_proj, _) = ground_space_projector(m, &h_g1_local);

        if gap_b < min_block_gap {
            min_block_gap = gap_b;
        }
        if gap_p < min_prefix_gap {
            min_prefix_gap = gap_p;
        }

        let eps = projector_overlap_epsilon(m, &g1_prefix_proj, &g1_local_proj, &g2_prefix_proj);
        if eps > max_eps {
            max_eps = eps;
        }

        let (comm_sq, incl_sq) =
            projector_commutator_and_inclusion_sq(m, &g1_local_proj, &g0_proj, &g2_prefix_proj);
        let mult = if sz == 0 { 1.0 } else { 2.0 };
        total_comm_sq += mult * comm_sq;
        total_incl_sq += mult * incl_sq;
    }

    let commutator_norm_g1_g0 = total_comm_sq.sqrt();
    let ground_proj_err_g1_g2 = total_incl_sq.sqrt();
    assert!(
        commutator_norm_g1_g0 < 1e-12 && ground_proj_err_g1_g2 < 1e-12,
        "AKLT m={} failed martingale projector identities: comm={:e}, incl={:e}",
        step_m,
        commutator_norm_g1_g0,
        ground_proj_err_g1_g2
    );

    let prefix_gap = if min_prefix_gap.is_finite() {
        assert!(
            min_prefix_gap + 1e-12 >= min_block_gap,
            "AKLT m={}: prefix gap {} < 2m-site block gap {}",
            step_m,
            min_prefix_gap,
            min_block_gap
        );
        Some(min_prefix_gap)
    } else {
        None
    };

    let cover_multiplicity = 2usize;
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let factor = 1.0 - std::f64::consts::SQRT_2 * max_eps;
    let floor = if factor > 0.0 {
        (min_block_gap / (cover_multiplicity as f64)) * factor * factor
    } else {
        0.0
    };

    MartingaleRow {
        model: "AKLT".to_string(),
        step_m,
        block_sites,
        total_sites,
        cover_multiplicity,
        block_gap: min_block_gap,
        prefix_gap,
        epsilon: max_eps,
        inv_sqrt_2: inv_s2,
        commutator_norm_g1_g0,
        ground_proj_err_g1_g2,
        martingale_gap_floor: floor,
        certifies_gap: max_eps < inv_s2 && floor > 0.0,
    }
}

/// Three-site spin-1/2 Majumdar-Ghosh `S = 3/2` orthogonal projector (`8 x 8`, real symmetric).
/// Local spin-1/2 basis: `0 -> |up>`, `1 -> |down>`.
pub fn majumdar_ghosh_projector() -> [f64; 64] {
    // P^{(3/2)} = (2/3) (S_1.S_2 + S_2.S_3 + S_1.S_3) + (1/2) I.
    let sz = [0.5, -0.5];
    let mut h = [0.0f64; 64];
    let pairs = [(0usize, 1usize), (1, 2), (0, 2)];
    for st in 0..8 {
        let bits = [(st >> 2) & 1, (st >> 1) & 1, st & 1];
        let mut diag = 0.5;
        for &(i, j) in &pairs {
            diag += (2.0 / 3.0) * sz[bits[i]] * sz[bits[j]];
        }
        h[st * 8 + st] = diag;
        for &(i, j) in &pairs {
            if bits[i] != bits[j] {
                let mut out_bits = bits;
                out_bits.swap(i, j);
                let out_st = (out_bits[0] << 2) | (out_bits[1] << 1) | out_bits[2];
                // (1/2) (S+_i S-_j + S-_i S+_j) has matrix element 1/2 -> times 2/3 gives 1/3.
                h[out_st * 8 + st] += 1.0 / 3.0;
            }
        }
    }
    h
}

/// Builds a dense real symmetric matrix for the spin-1/2 Majumdar-Ghosh Hamiltonian on `n_sites`
/// restricted to a fixed `n_down` (`S^z`) sector, summing `P^{(3/2)}_{i, i+1, i+2}` for `i` in `starts`.
fn build_mg_sector_matrix(n_sites: usize, n_down: usize, starts: &[usize]) -> (usize, Vec<f64>) {
    let dim = 1usize << n_sites;
    let mut states = Vec::new();
    let mut state_to_idx = vec![-1i32; dim];
    for st in 0..dim {
        if st.count_ones() as usize == n_down {
            state_to_idx[st] = states.len() as i32;
            states.push(st);
        }
    }
    let m = states.len();
    let mut mat = vec![0.0f64; m * m];
    let p32 = majumdar_ghosh_projector();

    for (row_idx, &st) in states.iter().enumerate() {
        for &i in starts {
            let b0 = (st >> i) & 1;
            let b1 = (st >> (i + 1)) & 1;
            let b2 = (st >> (i + 2)) & 1;
            let local_in = (b0 << 2) | (b1 << 1) | b2;
            let mask = !((1usize << i) | (1usize << (i + 1)) | (1usize << (i + 2)));
            let base = st & mask;
            for local_out in 0..8 {
                let val = p32[local_out * 8 + local_in];
                if val != 0.0 {
                    let o0 = (local_out >> 2) & 1;
                    let o1 = (local_out >> 1) & 1;
                    let o2 = local_out & 1;
                    let out_st = base | (o0 << i) | (o1 << (i + 1)) | (o2 << (i + 2));
                    let col_idx = state_to_idx[out_st];
                    if col_idx >= 0 {
                        mat[row_idx * m + (col_idx as usize)] += val;
                    }
                }
            }
        }
    }
    (m, mat)
}

/// Exact Nachtergaele coarse-grained `m`-site block martingale audit on the three-site spin-1/2
/// Majumdar-Ghosh chain (`step_m >= 2`, `2m`-site block `g_1 = G_{[m, 3m-1]}`, `3m`-site window
/// `[0, 3m-1]`). Every three-site projector `P^{(3/2)}_{i, i+1, i+2}` is covered by at most `d = 2`
/// consecutive `2m`-site blocks, and `supp(g_1) = [m, 3m-1]` is disjoint from `supp(G_0) = [0, m-1]`.
pub fn audit_martingale_majumdar_ghosh(step_m: usize) -> MartingaleRow {
    assert!(step_m >= 2);
    let block_sites = 2 * step_m;
    let total_sites = 3 * step_m;

    let starts_g0: Vec<usize> = if step_m >= 3 {
        (0..=(step_m - 3)).collect()
    } else {
        Vec::new()
    };
    let starts_g1_prefix: Vec<usize> = (0..=(2 * step_m - 3)).collect();
    let starts_g2_prefix: Vec<usize> = (0..=(3 * step_m - 3)).collect();
    let starts_g1_local: Vec<usize> = (step_m..=(3 * step_m - 3)).collect();

    let mut max_eps = 0.0f64;
    let mut min_block_gap = f64::INFINITY;
    let mut min_prefix_gap = f64::INFINITY;
    let mut total_comm_sq = 0.0f64;
    let mut total_incl_sq = 0.0f64;

    for n_down in 0..=(total_sites / 2) {
        let (m, h_g1_prefix) = build_mg_sector_matrix(total_sites, n_down, &starts_g1_prefix);
        if m == 0 {
            continue;
        }
        let (_, h_g2_prefix) = build_mg_sector_matrix(total_sites, n_down, &starts_g2_prefix);
        let (_, h_g1_local) = build_mg_sector_matrix(total_sites, n_down, &starts_g1_local);

        let (g0_proj, gap_p) = if starts_g0.is_empty() {
            (identity_matrix(m), f64::INFINITY)
        } else {
            let (_, h_g0) = build_mg_sector_matrix(total_sites, n_down, &starts_g0);
            ground_space_projector(m, &h_g0)
        };
        let (g1_prefix_proj, gap_b) = ground_space_projector(m, &h_g1_prefix);
        let (g2_prefix_proj, _) = ground_space_projector(m, &h_g2_prefix);
        let (g1_local_proj, _) = ground_space_projector(m, &h_g1_local);

        if gap_b < min_block_gap {
            min_block_gap = gap_b;
        }
        if gap_p < min_prefix_gap {
            min_prefix_gap = gap_p;
        }

        let eps = projector_overlap_epsilon(m, &g1_prefix_proj, &g1_local_proj, &g2_prefix_proj);
        if eps > max_eps {
            max_eps = eps;
        }

        let (comm_sq, incl_sq) =
            projector_commutator_and_inclusion_sq(m, &g1_local_proj, &g0_proj, &g2_prefix_proj);
        let mult = if 2 * n_down == total_sites { 1.0 } else { 2.0 };
        total_comm_sq += mult * comm_sq;
        total_incl_sq += mult * incl_sq;
    }

    let commutator_norm_g1_g0 = total_comm_sq.sqrt();
    let ground_proj_err_g1_g2 = total_incl_sq.sqrt();
    assert!(
        commutator_norm_g1_g0 < 1e-12 && ground_proj_err_g1_g2 < 1e-12,
        "MG m={} failed martingale projector identities: comm={:e}, incl={:e}",
        step_m,
        commutator_norm_g1_g0,
        ground_proj_err_g1_g2
    );

    let prefix_gap = if min_prefix_gap.is_finite() {
        assert!(
            min_prefix_gap + 1e-12 >= min_block_gap,
            "MG m={}: prefix gap {} < 2m-site block gap {}",
            step_m,
            min_prefix_gap,
            min_block_gap
        );
        Some(min_prefix_gap)
    } else {
        None
    };

    let cover_multiplicity = 2usize;
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
    let factor = 1.0 - std::f64::consts::SQRT_2 * max_eps;
    let floor = if factor > 0.0 {
        (min_block_gap / (cover_multiplicity as f64)) * factor * factor
    } else {
        0.0
    };

    MartingaleRow {
        model: "Majumdar-Ghosh".to_string(),
        step_m,
        block_sites,
        total_sites,
        cover_multiplicity,
        block_gap: min_block_gap,
        prefix_gap,
        epsilon: max_eps,
        inv_sqrt_2: inv_s2,
        commutator_norm_g1_g0,
        ground_proj_err_g1_g2,
        martingale_gap_floor: floor,
        certifies_gap: max_eps < inv_s2 && floor > 0.0,
    }
}

/// Matrix-free Lanczos with full reorthogonalization for the lowest `k_eigs` eigenvalues
/// of an `S^z`-sector periodic spin-1 Heisenberg ring (`L = 8` takes ~5 ms).
fn lanczos_spin1_sector_lowest(
    n_sites: usize,
    target_sz: i32,
    bonds: &[(usize, usize, f64)],
    bond_op: &[f64; 81],
    steps: usize,
    k_eigs: usize,
) -> Vec<f64> {
    let (states, state_to_idx) = spin1_sz_sector_basis(n_sites, target_sz);
    let m = states.len();
    if m <= 160 {
        let (_, mat) = build_spin1_sector_matrix(n_sites, target_sz, bonds, bond_op);
        let mut vals = symmetric_eigenvalues(m, &mat);
        vals.truncate(k_eigs);
        return vals;
    }

    let mut pow3 = vec![1usize; n_sites];
    for i in 1..n_sites {
        pow3[i] = pow3[i - 1] * 3;
    }

    let matvec = |x: &[f64], y: &mut [f64]| {
        for v in y.iter_mut() {
            *v = 0.0;
        }
        for (row_idx, &st) in states.iter().enumerate() {
            let xr = x[row_idx];
            if xr == 0.0 {
                continue;
            }
            for &(i, j, weight) in bonds {
                let pi = pow3[i];
                let pj = pow3[j];
                let si = (st / pi) % 3;
                let sj = (st / pj) % 3;
                let local_in = si * 3 + sj;
                let base_st = st - si * pi - sj * pj;
                for ti in 0..3 {
                    for tj in 0..3 {
                        let val = bond_op[(ti * 3 + tj) * 9 + local_in];
                        if val != 0.0 {
                            let out_st = base_st + ti * pi + tj * pj;
                            let col_idx = state_to_idx[out_st];
                            if col_idx >= 0 {
                                y[col_idx as usize] += weight * val * xr;
                            }
                        }
                    }
                }
            }
        }
    };

    let n_steps = steps.min(m);
    let mut q_basis: Vec<Vec<f64>> = Vec::with_capacity(n_steps);
    let mut alphas = Vec::with_capacity(n_steps);
    let mut betas = Vec::with_capacity(n_steps);

    // Deterministic non-symmetric seed vector covering all symmetry sectors.
    let mut q0: Vec<f64> = (0..m)
        .map(|idx| ((idx as f64 * 1.618033988749895).sin()) + 0.37 * ((idx as f64 * 0.73).cos()))
        .collect();
    let n0: f64 = q0.iter().map(|v| v * v).sum::<f64>().sqrt();
    for v in &mut q0 {
        *v /= n0;
    }
    q_basis.push(q0);

    let mut w = vec![0.0f64; m];
    for j in 0..n_steps {
        matvec(&q_basis[j], &mut w);
        let alpha: f64 = q_basis[j].iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        alphas.push(alpha);

        // Two-pass Modified Gram-Schmidt full reorthogonalization for machine precision.
        for _ in 0..2 {
            for q in &q_basis {
                let dot: f64 = q.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
                for (wi, qi) in w.iter_mut().zip(q.iter()) {
                    *wi -= dot * qi;
                }
            }
        }
        let beta: f64 = w.iter().map(|v| v * v).sum::<f64>().sqrt();
        if j + 1 < n_steps {
            if beta < 1e-13 {
                break;
            }
            betas.push(beta);
            let q_next: Vec<f64> = w.iter().map(|v| v / beta).collect();
            q_basis.push(q_next);
        }
    }

    let t_dim = alphas.len();
    let mut t_mat = vec![0.0f64; t_dim * t_dim];
    for i in 0..t_dim {
        t_mat[i * t_dim + i] = alphas[i];
        if i + 1 < t_dim {
            t_mat[i * t_dim + (i + 1)] = betas[i];
            t_mat[(i + 1) * t_dim + i] = betas[i];
        }
    }
    let mut vals = symmetric_eigenvalues(t_dim, &t_mat);
    vals.truncate(k_eigs);
    vals
}

/// Audits the exact non-frustration-free frustration defect `delta_frust = E_0(H_L)/L - E_0(n)/n >= 0`
/// on periodic `D = 0` spin-1 Heisenberg rings (`L = 4, 6, 8`) against open blocks (`n = 1, 2, 3, 4`).
/// Notes the exact bipartite `K_{2,2}` saturation `delta_frust = 0` at `(L = 4, n = 2)` and strictly
/// positive frustration defect `delta_frust > 0` for all `L >= 6` and all `(L = 4, n != 2)`.
pub fn audit_heisenberg_frustration_defect() -> Vec<FrustrationDefectRow> {
    let bond_op = spin1_heisenberg_bond_shifted();
    // Precompute open-block ground energies E_0(n) and gaps Delta_n for n = 1, 2, 3, 4 bonds.
    let mut block_info: Vec<(usize, f64, f64)> = Vec::new();
    for n_bonds in [1usize, 2, 3, 4] {
        let bonds: Vec<(usize, usize, f64)> = (0..n_bonds).map(|k| (k, k + 1, 1.0)).collect();
        let eigs = spin1_weighted_chain_spectrum(n_bonds + 1, &bonds, &bond_op);
        let e0 = eigs[0];
        let e1 = eigs
            .iter()
            .copied()
            .find(|&e| e > e0 + 1e-9)
            .expect("excited state must exist");
        block_info.push((n_bonds, e0, e1 - e0));
    }

    let mut rows = Vec::new();
    for ring_l in [4usize, 6, 8] {
        let ring_bonds: Vec<(usize, usize, f64)> =
            (0..ring_l).map(|k| (k, (k + 1) % ring_l, 1.0)).collect();
        // Spin-1 periodic even chain has singlet (Sz = 0) ground state and triplet (Sz = 0, +-1) first excited state.
        let e0_s0 = lanczos_spin1_sector_lowest(ring_l, 0, &ring_bonds, &bond_op, 70, 4);
        let e0_s1 = lanczos_spin1_sector_lowest(ring_l, 1, &ring_bonds, &bond_op, 70, 4);
        let ring_e0 = e0_s0[0];
        let ring_e1 = e0_s0[1].min(e0_s1[0]);
        let ring_gap = ring_e1 - ring_e0;
        let ring_dens = ring_e0 / (ring_l as f64);

        for &(n_bonds, blk_e0, blk_gap) in &block_info {
            // An open n-bond subblock has n + 1 sites and embeds cleanly inside an L-site ring iff n < L.
            if n_bonds >= ring_l {
                continue;
            }
            let blk_dens = blk_e0 / (n_bonds as f64);
            let delta_frust = ring_dens - blk_dens;
            // Naive shifted-Knabe positive constant c_n = (n / (n - 1)) * max(blk_gap - M / n, 0) with M = 3.
            // Even for optimistic c_n = blk_gap, crossover L = c_n / delta_frust is finite!
            let crossover = if delta_frust > 1e-12 {
                Some(blk_gap / delta_frust)
            } else {
                None
            };
            rows.push(FrustrationDefectRow {
                ring_length: ring_l,
                ring_ground_energy: ring_e0,
                ring_energy_density: ring_dens,
                ring_spectral_gap: ring_gap,
                block_bonds: n_bonds,
                block_ground_energy: blk_e0,
                block_energy_density: blk_dens,
                block_gap: blk_gap,
                delta_frust,
                anderson_holds: blk_dens <= ring_dens + 1e-12,
                shifted_bound_crossover_l: crossover,
            });
        }
    }
    rows
}

/// Verifies the exact Weyl perturbation stability window `Delta(H_AKLT + lam V) >= gamma_AKLT - 2 |lam| ||V||`
/// on a 4-site open AKLT chain with single-ion anisotropy perturbation `V = sum_i (S^z_i)^2` (bounded operator norm).
pub fn audit_weyl_stability() -> Vec<WeylCheckRow> {
    let n_sites = 4usize;
    let dim = 3usize.pow(n_sites as u32);
    let bond_op = spin1_anisotropic_aklt_projector(1.0);
    let mut pow3 = vec![1usize; n_sites];
    for i in 1..n_sites {
        pow3[i] = pow3[i - 1] * 3;
    }

    // Build full 81x81 open AKLT Hamiltonian H0 + diagonal perturbation V = sum_i (S^z_i)^2 - 2 I (norm 2.0).
    let mut h0 = vec![0.0f64; dim * dim];
    for b in 0..(n_sites - 1) {
        let pi = pow3[b];
        let pj = pow3[b + 1];
        for st in 0..dim {
            let si = (st / pi) % 3;
            let sj = (st / pj) % 3;
            let local_in = si * 3 + sj;
            let base_st = st - si * pi - sj * pj;
            for ti in 0..3 {
                for tj in 0..3 {
                    let val = bond_op[(ti * 3 + tj) * 9 + local_in];
                    if val != 0.0 {
                        let out_st = base_st + ti * pi + tj * pj;
                        h0[out_st * dim + st] += val;
                    }
                }
            }
        }
    }

    let mut v_diag = vec![0.0f64; dim];
    let mut v_norm = 0.0f64;
    for st in 0..dim {
        let mut tmp = st;
        let mut s = -2.0;
        for _ in 0..n_sites {
            let sz = 1.0 - ((tmp % 3) as f64);
            s += sz * sz;
            tmp /= 3;
        }
        v_diag[st] = s;
        v_norm = v_norm.max(s.abs());
    }

    let e0 = symmetric_eigenvalues(dim, &h0);
    // 4-fold open-chain AKLT ground manifold (indices 0..4), first excited at index 4.
    let unperturbed_gap = e0[4] - e0[3];

    let mut rows = Vec::new();
    for &lam in &[0.01, 0.03, 0.05, 0.08] {
        let mut h_lam = h0.clone();
        for st in 0..dim {
            h_lam[st * dim + st] += lam * v_diag[st];
        }
        let e_lam = symmetric_eigenvalues(dim, &h_lam);
        // Gap between the 4-state low-energy manifold (max index 3) and the 5th eigenvalue (index 4).
        let perturbed_gap = e_lam[4] - e_lam[3];
        let weyl_lower = unperturbed_gap - 2.0 * lam.abs() * v_norm;
        rows.push(WeylCheckRow {
            n_sites,
            lambda: lam,
            perturbation_op_norm: v_norm,
            unperturbed_gap,
            perturbed_gap,
            weyl_lower_bound: weyl_lower,
            bound_holds: perturbed_gap + 1e-12 >= weyl_lower,
        });
    }
    rows
}

/// Runs the complete spectral-gap bootstrap, martingale, frustration-defect, and Weyl audit.
pub fn run_gap_bootstrap_audit() -> GapBootstrapReport {
    let parabolic_identities: Vec<ParabolicWeightAudit> =
        (2..=8).map(audit_parabolic_weights_exact).collect();

    let aklt_scan: Vec<Spin1BootstrapPoint> = (2..=6)
        .map(|n| evaluate_spin1_projector_bootstrap(1.0, n))
        .collect();

    // Scan deformed frustration-free spin-1 projector chains to exhibit concrete separation where
    // uniform Knabe fails (gamma_n < 1/n) while parabolic O(1/n^2) succeeds and certifies Delta_inf > 0.
    let mut deformed_aklt_separation = Vec::new();
    for &a in &[1.6, 1.8, 2.0, 2.2] {
        for n in [4usize, 5, 6] {
            deformed_aklt_separation.push(evaluate_spin1_projector_bootstrap(a, n));
        }
    }
    let separation_witness_found = deformed_aklt_separation
        .iter()
        .any(|p| !p.uniform_certifies_gap && p.parabolic_peak_certifies_gap);

    let martingale_aklt: Vec<MartingaleRow> = [1usize, 2].into_iter().map(audit_martingale_aklt).collect();
    let martingale_majumdar_ghosh: Vec<MartingaleRow> =
        [2usize, 3].into_iter().map(audit_martingale_majumdar_ghosh).collect();
    let heisenberg_frustration_defect = audit_heisenberg_frustration_defect();
    let weyl_stability = audit_weyl_stability();

    GapBootstrapReport {
        parabolic_identities,
        aklt_scan,
        deformed_aklt_separation,
        separation_witness_found,
        martingale_aklt,
        martingale_majumdar_ghosh,
        heisenberg_frustration_defect,
        weyl_stability,
    }
}
