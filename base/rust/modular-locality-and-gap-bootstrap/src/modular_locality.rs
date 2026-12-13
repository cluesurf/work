//! Non-commuting Klein/Umegaki modular first law verifier, joint `(body weight k, boundary distance r)`
//! modular Hamiltonian decomposition across 1D chains (`L = 6, 8`), `D_4` clusters (`K_4, O_6`), and
//! 6-qutrit scrambled circuits (`dim = 729`), plus tripartite CMI `I(A:C|B)` and modular additivity
//! defect `Delta_M` auditor across buffer widths `|B| = 1, 2, 3`.

use crate::lieb_robinson::{build_qubit_graph_hamiltonian, d4_k4_edges, d4_o6_edges};
use base::linalg::symmetric_eigen_sorted;
use base::rng::DetRng;
use faer::{Mat, Side};
use num_complex::Complex64;
use num_rational::Ratio;
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};

/// Non-commuting Klein / Umegaki modular first-law verification row.
#[derive(Debug, Clone, Serialize)]
pub struct NonCommutingFirstLawRow {
    pub dim: usize,
    pub epsilon: f64,
    pub commutator_frob_norm: f64,
    pub lambda_min_sigma: f64,
    pub relative_entropy: f64,
    pub delta_k_minus_delta_s: f64,
    pub first_law_abs_error: f64,
    pub frob_sq_direct: f64,
    pub frob_sq_overlap_formula: f64,
    pub frob_overlap_abs_error: f64,
    pub quadratic_upper_bound: f64,
    pub quadratic_bound_holds: bool,
}

/// Joint `(body weight k, boundary distance r)` weight summary for an operator (`K_A` or `Delta K_A`).
#[derive(Debug, Clone, Serialize)]
pub struct ModularDecompRow {
    pub system: String,
    pub regime: String,
    pub operator: String,
    pub n_total_sites: usize,
    pub n_sub_sites: usize,
    pub depolarizing_eta: Option<f64>,
    pub min_eigenvalue_rho_a: f64,
    pub traceless_frob_norm: f64,
    pub weight_by_k: BTreeMap<usize, f64>,
    pub weight_by_r: BTreeMap<usize, f64>,
    pub joint_k_r: BTreeMap<String, f64>,
    pub k_ge_3_weight: f64,
    pub boundary_r0_weight: f64,
    pub interior_r_ge_1_weight: f64,
}

/// Six-qutrit scrambled circuit verification comparing empirical `w_3` wall vs exact `512 / 728`.
#[derive(Debug, Clone, Serialize)]
pub struct QutritScramblingRow {
    pub total_qutrits: usize,
    pub sub_qutrits: usize,
    pub dim_total: usize,
    pub dim_sub: usize,
    pub circuit_layers: usize,
    pub min_eigenvalue_rho_a: f64,
    pub w1_squared_fraction: f64,
    pub w2_squared_fraction: f64,
    pub w3_squared_fraction: f64,
    pub w3_amplitude_fraction: f64,
    pub haar_combinatorial_num: i128,
    pub haar_combinatorial_den: i128,
    pub haar_combinatorial_w3: f64,
    pub exceeds_scrambling_floor: bool,
}

/// Tripartite conditional mutual information `I(A:C|B)` and modular additivity defect `Delta_M` row.
#[derive(Debug, Clone, Serialize)]
pub struct TripartiteCmiRow {
    pub regime: String,
    pub buffer_width: usize,
    pub depolarizing_eta: Option<f64>,
    pub min_eig_all_marginals: f64,
    pub s_ab: f64,
    pub s_bc: f64,
    pub s_b: f64,
    pub s_abc: f64,
    pub cmi_i_acb: f64,
    pub trace_rho_delta_m: f64,
    pub identity_abs_error: f64,
    pub delta_m_op_norm: f64,
    pub op_norm_bound_holds: bool,
}

/// Complete report for the non-commuting modular locality and tripartite CMI verifier.
#[derive(Debug, Clone, Serialize)]
pub struct ModularLocalityReport {
    pub noncommuting_first_law: Vec<NonCommutingFirstLawRow>,
    pub first_law_all_verified: bool,
    pub modular_decompositions: Vec<ModularDecompRow>,
    pub qutrit_scrambling_wall: QutritScramblingRow,
    pub tripartite_cmi: Vec<TripartiteCmiRow>,
    pub cmi_identities_all_verified: bool,
    pub thermal_cmi_decay_verified: bool,
    pub gapped_cmi_decay_verified: bool,
    pub scrambled_cmi_wall_verified: bool,
}

/// Hermitian complex eigendecomposition `(eigenvalues_ascending, eigenvectors_row_major)` via `faer`.
/// Column `k` of `vecs` is the normalized eigenvector corresponding to `vals[k]`.
pub fn hermitian_eigen_sorted(n: usize, row_major: &[Complex64]) -> (Vec<f64>, Vec<Complex64>) {
    assert_eq!(row_major.len(), n * n);
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    let a = Mat::from_fn(n, n, |r, c| {
        let v = 0.5 * (row_major[r * n + c] + row_major[c * n + r].conj());
        faer::complex_native::c64::new(v.re, v.im)
    });
    let eig = a.selfadjoint_eigendecomposition(Side::Lower);
    let s = eig.s().column_vector();
    let u = eig.u();

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| s[i].re.total_cmp(&s[j].re));

    let mut vals = Vec::with_capacity(n);
    let mut vecs = vec![Complex64::ZERO; n * n];
    for (col_out, &col_in) in order.iter().enumerate() {
        vals.push(s[col_in].re);
        for r in 0..n {
            let entry = u[(r, col_in)];
            vecs[r * n + col_out] = Complex64::new(entry.re, entry.im);
        }
    }
    (vals, vecs)
}

/// Complex matrix multiplication `C = A * B` (`n x n` row-major).
fn mat_mul_c(n: usize, a: &[Complex64], b: &[Complex64]) -> Vec<Complex64> {
    let mut out = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        for k in 0..n {
            let ark = a[r * n + k];
            if ark == Complex64::ZERO {
                continue;
            }
            for c in 0..n {
                out[r * n + c] += ark * b[k * n + c];
            }
        }
    }
    out
}

/// Builds `U diag(d) U^\dagger` from column-eigenvector matrix `U` (`n x n` row-major) and real spectrum `d`.
fn reconstruct_hermitian(n: usize, vecs: &[Complex64], diag: &[f64]) -> Vec<Complex64> {
    let mut out = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        for c in 0..n {
            let mut acc = Complex64::ZERO;
            for k in 0..n {
                acc += vecs[r * n + k] * diag[k] * vecs[c * n + k].conj();
            }
            out[r * n + c] = acc;
        }
    }
    out
}

/// Computes `Tr(A * B)` for `n x n` complex matrices.
fn trace_mul_c(n: usize, a: &[Complex64], b: &[Complex64]) -> Complex64 {
    let mut acc = Complex64::ZERO;
    for r in 0..n {
        for k in 0..n {
            acc += a[r * n + k] * b[k * n + r];
        }
    }
    acc
}

/// Squared Frobenius norm `||A||_F^2 = sum |A_{ij}|^2`.
fn frob_sq_c(a: &[Complex64]) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum()
}

/// Generates a deterministic complex unitary `U = exp(-i G)` from a seeded Hermitian generator `G`.
fn random_unitary(n: usize, rng: &mut DetRng) -> Vec<Complex64> {
    let mut g = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        g[r * n + r] = Complex64::new(rng.next_f64() * 2.0 - 1.0, 0.0);
        for c in (r + 1)..n {
            let re = rng.next_f64() * 2.0 - 1.0;
            let im = rng.next_f64() * 2.0 - 1.0;
            g[r * n + c] = Complex64::new(re, im);
            g[c * n + r] = Complex64::new(re, -im);
        }
    }
    let (vals, vecs) = hermitian_eigen_sorted(n, &g);
    let phases: Vec<Complex64> = vals.iter().map(|&v| Complex64::from_polar(1.0, -v)).collect();
    let mut u = vec![Complex64::ZERO; n * n];
    for r in 0..n {
        for c in 0..n {
            let mut acc = Complex64::ZERO;
            for k in 0..n {
                acc += vecs[r * n + k] * phases[k] * vecs[c * n + k].conj();
            }
            u[r * n + c] = acc;
        }
    }
    u
}

/// Verifies non-commuting Klein/Umegaki relative entropy, modular first law, exact Frobenius overlap
/// identity, and global `<= (1 / lambda_min) ||rho - sigma||_F^2` bound across dimensions `n = 4, 8`.
pub fn audit_noncommuting_first_law() -> Vec<NonCommutingFirstLawRow> {
    let mut rng = DetRng::from_seed_u64(0x5EED_10CA_117E_0001);
    let mut rows = Vec::new();

    for &dim in &[4usize, 8usize] {
        // Construct base state sigma = V diag(q) V^\dagger with sharp thermal-like positive spectrum.
        let v_mat = random_unitary(dim, &mut rng);
        let mut raw_q: Vec<f64> = (0..dim)
            .map(|k| 0.55f64.powi((dim - 1 - k) as i32))
            .collect();
        let q_sum: f64 = raw_q.iter().sum();
        for x in &mut raw_q {
            *x /= q_sum;
        }
        let sigma = reconstruct_hermitian(dim, &v_mat, &raw_q);
        let k_sigma_vals: Vec<f64> = raw_q.iter().map(|&x| -x.ln()).collect();
        let k_sigma = reconstruct_hermitian(dim, &v_mat, &k_sigma_vals);
        let s_sigma: f64 = -raw_q.iter().map(|&x| x * x.ln()).sum::<f64>();
        let lambda_min_sigma = raw_q[0];

        // Construct a genuinely non-commuting traceless Hermitian direction delta.
        let w_mat = random_unitary(dim, &mut rng);
        let mut raw_d: Vec<f64> = (0..dim)
            .map(|k| if k % 2 == 0 { 1.0 } else { -1.0 })
            .collect();
        let d_mean: f64 = raw_d.iter().sum::<f64>() / (dim as f64);
        for x in &mut raw_d {
            *x -= d_mean;
        }
        let mut delta = reconstruct_hermitian(dim, &w_mat, &raw_d);
        let d_norm = frob_sq_c(&delta).sqrt();
        // Scale delta safely inside the positive-definite ball around sigma.
        let scale = (0.4 * lambda_min_sigma).min(0.15);
        for z in &mut delta {
            *z *= scale / d_norm;
        }

        // Cases 1..4: epsilon perturbations verifying O(eps^2) scaling and global quadratic bound.
        let epsilons = [0.01, 0.05, 0.15, 0.50];
        for &eps in &epsilons {
            let rho: Vec<Complex64> = sigma
                .iter()
                .zip(delta.iter())
                .map(|(&s, &d)| s + d * eps)
                .collect();
            let (p_vals, u_mat) = hermitian_eigen_sorted(dim, &rho);
            assert!(p_vals[0] > 0.0, "perturbed density matrix must remain positive definite");

            // Commutator ||[rho, sigma]||_F.
            let rs = mat_mul_c(dim, &rho, &sigma);
            let sr = mat_mul_c(dim, &sigma, &rho);
            let comm: Vec<Complex64> = rs.iter().zip(sr.iter()).map(|(a, b)| a - b).collect();
            let comm_frob = frob_sq_c(&comm).sqrt();

            // Overlap matrix T_{ij} = |(U^\dagger V)_{ij}|^2.
            let mut u_dag = vec![Complex64::ZERO; dim * dim];
            for r in 0..dim {
                for c in 0..dim {
                    u_dag[r * dim + c] = u_mat[c * dim + r].conj();
                }
            }
            let overlap_u = mat_mul_c(dim, &u_dag, &v_mat);

            let mut rel_ent = 0.0;
            let mut frob_overlap = 0.0;
            for i in 0..dim {
                for j in 0..dim {
                    let tij = overlap_u[i * dim + j].norm_sqr();
                    rel_ent += tij * p_vals[i] * (p_vals[i].ln() - raw_q[j].ln());
                    frob_overlap += tij * (p_vals[i] - raw_q[j]).powi(2);
                }
            }

            let diff: Vec<Complex64> = rho.iter().zip(sigma.iter()).map(|(a, b)| a - b).collect();
            let frob_direct = frob_sq_c(&diff);
            let delta_k = trace_mul_c(dim, &diff, &k_sigma).re;
            let s_rho: f64 = -p_vals.iter().map(|&x| x * x.ln()).sum::<f64>();
            let delta_s = s_rho - s_sigma;
            let first_law_rhs = delta_k - delta_s;

            let quad_upper = frob_direct / lambda_min_sigma;
            rows.push(NonCommutingFirstLawRow {
                dim,
                epsilon: eps,
                commutator_frob_norm: comm_frob,
                lambda_min_sigma,
                relative_entropy: rel_ent,
                delta_k_minus_delta_s: first_law_rhs,
                first_law_abs_error: (rel_ent - first_law_rhs).abs(),
                frob_sq_direct: frob_direct,
                frob_sq_overlap_formula: frob_overlap,
                frob_overlap_abs_error: (frob_direct - frob_overlap).abs(),
                quadratic_upper_bound: quad_upper,
                quadratic_bound_holds: rel_ent <= quad_upper + 1e-14 && rel_ent >= -1e-14,
            });
        }

        // Also add a large-angle genuinely non-commuting pair with ||[rho, sigma]||_F > 0.05 guaranteed.
        let mut raw_p: Vec<f64> = (0..dim).map(|k| 0.45f64.powi(k as i32)).collect();
        let p_sum: f64 = raw_p.iter().sum();
        for x in &mut raw_p {
            *x /= p_sum;
        }
        let u_big = random_unitary(dim, &mut rng);
        let rho_big = reconstruct_hermitian(dim, &u_big, &raw_p);
        let rs = mat_mul_c(dim, &rho_big, &sigma);
        let sr = mat_mul_c(dim, &sigma, &rho_big);
        let comm: Vec<Complex64> = rs.iter().zip(sr.iter()).map(|(a, b)| a - b).collect();
        let comm_frob = frob_sq_c(&comm).sqrt();
        assert!(comm_frob > 0.05, "macro witness must be strongly non-commuting");

        let mut u_dag = vec![Complex64::ZERO; dim * dim];
        for r in 0..dim {
            for c in 0..dim {
                u_dag[r * dim + c] = u_big[c * dim + r].conj();
            }
        }
        let overlap_u = mat_mul_c(dim, &u_dag, &v_mat);
        let mut rel_ent = 0.0;
        let mut frob_overlap = 0.0;
        for i in 0..dim {
            for j in 0..dim {
                let tij = overlap_u[i * dim + j].norm_sqr();
                rel_ent += tij * raw_p[i] * (raw_p[i].ln() - raw_q[j].ln());
                frob_overlap += tij * (raw_p[i] - raw_q[j]).powi(2);
            }
        }
        let diff: Vec<Complex64> = rho_big.iter().zip(sigma.iter()).map(|(a, b)| a - b).collect();
        let frob_direct = frob_sq_c(&diff);
        let delta_k = trace_mul_c(dim, &diff, &k_sigma).re;
        let s_rho: f64 = -raw_p.iter().map(|&x| x * x.ln()).sum::<f64>();
        let first_law_rhs = delta_k - (s_rho - s_sigma);
        let quad_upper = frob_direct / lambda_min_sigma;
        rows.push(NonCommutingFirstLawRow {
            dim,
            epsilon: 1.0,
            commutator_frob_norm: comm_frob,
            lambda_min_sigma,
            relative_entropy: rel_ent,
            delta_k_minus_delta_s: first_law_rhs,
            first_law_abs_error: (rel_ent - first_law_rhs).abs(),
            frob_sq_direct: frob_direct,
            frob_sq_overlap_formula: frob_overlap,
            frob_overlap_abs_error: (frob_direct - frob_overlap).abs(),
            quadratic_upper_bound: quad_upper,
            quadratic_bound_holds: rel_ent <= quad_upper + 1e-14 && rel_ent > 0.0,
        });
    }
    rows
}

/// Computes the exact reduced density matrix `rho_sub` on qubit subset `keep_sites` from a full
/// real symmetric density matrix `rho_full` on `n_sites` qubits.
fn partial_trace_qubits_real(
    n_sites: usize,
    keep_sites: &[usize],
    rho_full: &[f64],
) -> Vec<Complex64> {
    let dim_full = 1usize << n_sites;
    let mut is_keep = vec![false; n_sites];
    for &s in keep_sites {
        is_keep[s] = true;
    }
    let trace_sites: Vec<usize> = (0..n_sites).filter(|&s| !is_keep[s]).collect();
    let keep_dim = 1usize << keep_sites.len();
    let trace_dim = 1usize << trace_sites.len();

    let mut out = vec![Complex64::ZERO; keep_dim * keep_dim];
    let mut keep_masks = vec![0usize; keep_dim];
    for a in 0..keep_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in keep_sites.iter().enumerate() {
            if (a >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        keep_masks[a] = mask;
    }
    let mut trace_masks = vec![0usize; trace_dim];
    for e in 0..trace_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in trace_sites.iter().enumerate() {
            if (e >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        trace_masks[e] = mask;
    }

    for a in 0..keep_dim {
        let ma = keep_masks[a];
        for b in 0..keep_dim {
            let mb = keep_masks[b];
            let mut acc = 0.0;
            for &me in &trace_masks {
                let r = ma | me;
                let c = mb | me;
                acc += rho_full[r * dim_full + c];
            }
            out[a * keep_dim + b] = Complex64::new(acc, 0.0);
        }
    }
    out
}

/// Computes the exact reduced density matrix `rho_sub` on qubit subset `keep_sites` from a pure
/// complex state vector `psi` of length `2^n_sites`.
fn partial_trace_qubits_pure(
    n_sites: usize,
    keep_sites: &[usize],
    psi: &[Complex64],
) -> Vec<Complex64> {
    let mut is_keep = vec![false; n_sites];
    for &s in keep_sites {
        is_keep[s] = true;
    }
    let trace_sites: Vec<usize> = (0..n_sites).filter(|&s| !is_keep[s]).collect();
    let keep_dim = 1usize << keep_sites.len();
    let trace_dim = 1usize << trace_sites.len();

    let mut keep_masks = vec![0usize; keep_dim];
    for a in 0..keep_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in keep_sites.iter().enumerate() {
            if (a >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        keep_masks[a] = mask;
    }
    let mut trace_masks = vec![0usize; trace_dim];
    for e in 0..trace_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in trace_sites.iter().enumerate() {
            if (e >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        trace_masks[e] = mask;
    }

    let mut out = vec![Complex64::ZERO; keep_dim * keep_dim];
    for a in 0..keep_dim {
        let ma = keep_masks[a];
        for b in 0..keep_dim {
            let mb = keep_masks[b];
            let mut acc = Complex64::ZERO;
            for &me in &trace_masks {
                acc += psi[ma | me] * psi[mb | me].conj();
            }
            out[a * keep_dim + b] = acc;
        }
    }
    out
}

/// Computes the exact reduced density matrix on `keep_sites` of the strictly full-rank depolarized
/// global state `(1 - eta) |psi><psi| + eta * I / 2^n`, which equals
/// `(1 - eta) Tr_{comp}(|psi><psi|) + eta * I_{|keep|} / 2^{|keep|}` by partial-trace linearity.
fn partial_trace_qubits_depolarized_pure(
    n_sites: usize,
    keep_sites: &[usize],
    psi: &[Complex64],
    eta: f64,
) -> Vec<Complex64> {
    assert!(eta > 0.0 && eta < 1.0);
    let mut rho = partial_trace_qubits_pure(n_sites, keep_sites, psi);
    let keep_dim = 1usize << keep_sites.len();
    let mix = eta / (keep_dim as f64);
    for v in &mut rho {
        *v *= 1.0 - eta;
    }
    for i in 0..keep_dim {
        rho[i * keep_dim + i] += Complex64::new(mix, 0.0);
    }
    rho
}

/// Computes the exact reduced density matrix `rho_sub` on qubit subset `keep_sites` from a full
/// complex Hermitian density matrix `rho_full` on `n_sites` qubits.
fn partial_trace_qubits_complex(
    n_sites: usize,
    keep_sites: &[usize],
    rho_full: &[Complex64],
) -> Vec<Complex64> {
    let dim_full = 1usize << n_sites;
    let mut is_keep = vec![false; n_sites];
    for &s in keep_sites {
        is_keep[s] = true;
    }
    let trace_sites: Vec<usize> = (0..n_sites).filter(|&s| !is_keep[s]).collect();
    let keep_dim = 1usize << keep_sites.len();
    let trace_dim = 1usize << trace_sites.len();

    let mut keep_masks = vec![0usize; keep_dim];
    for a in 0..keep_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in keep_sites.iter().enumerate() {
            if (a >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        keep_masks[a] = mask;
    }
    let mut trace_masks = vec![0usize; trace_dim];
    for e in 0..trace_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in trace_sites.iter().enumerate() {
            if (e >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        trace_masks[e] = mask;
    }

    let mut out = vec![Complex64::ZERO; keep_dim * keep_dim];
    for a in 0..keep_dim {
        let ma = keep_masks[a];
        for b in 0..keep_dim {
            let mb = keep_masks[b];
            let mut acc = Complex64::ZERO;
            for &me in &trace_masks {
                let r = ma | me;
                let c = mb | me;
                acc += rho_full[r * dim_full + c];
            }
            out[a * keep_dim + b] = acc;
        }
    }
    out
}

/// Evolves a diagonal computational-basis density matrix `diag(probs)` under real symmetric
/// Hamiltonian eigendecomposition `(vals, vecs)` to `rho(t) = e^{-i H t} diag(probs) e^{i H t}`.
fn evolve_diag_density_matrix(
    dim: usize,
    vals: &[f64],
    vecs: &[f64],
    probs: &[f64],
    time: f64,
) -> Vec<Complex64> {
    // M_eig[a, b] = sum_s vecs[s, a] * probs[s] * vecs[s, b]
    let mut m_eig = vec![0.0f64; dim * dim];
    for s in 0..dim {
        let ps = probs[s];
        let row = &vecs[s * dim..(s + 1) * dim];
        for a in 0..dim {
            let pa = ps * row[a];
            let m_row = &mut m_eig[a * dim..(a + 1) * dim];
            for b in 0..dim {
                m_row[b] += pa * row[b];
            }
        }
    }
    // rho(t) = (V_phase * M_eig) * V_phase^\dagger with V_phase[s, a] = vecs[s, a] * exp(-i E_a t).
    let phases: Vec<Complex64> = vals
        .iter()
        .map(|&e| Complex64::from_polar(1.0, -e * time))
        .collect();
    let mut v_phase = vec![Complex64::ZERO; dim * dim];
    for s in 0..dim {
        for a in 0..dim {
            v_phase[s * dim + a] = phases[a] * vecs[s * dim + a];
        }
    }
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

/// Computes the exact graph distance inside `sub_sites` from each site in `sub_sites` to the
/// boundary `dA` (sites in `sub_sites` adjacent to at least one site outside `sub_sites`).
fn boundary_distances_in_sub(
    n_sites: usize,
    edges: &[(usize, usize)],
    sub_sites: &[usize],
) -> Vec<usize> {
    let m = sub_sites.len();
    let mut sub_pos = vec![None; n_sites];
    for (idx, &s) in sub_sites.iter().enumerate() {
        sub_pos[s] = Some(idx);
    }
    let mut adj_sub: Vec<Vec<usize>> = vec![Vec::new(); m];
    let mut is_boundary = vec![false; m];
    for &(u, v) in edges {
        match (sub_pos[u], sub_pos[v]) {
            (Some(iu), Some(iv)) => {
                adj_sub[iu].push(iv);
                adj_sub[iv].push(iu);
            }
            (Some(iu), None) => is_boundary[iu] = true,
            (None, Some(iv)) => is_boundary[iv] = true,
            (None, None) => {}
        }
    }
    let mut dist = vec![usize::MAX; m];
    let mut queue = VecDeque::new();
    for i in 0..m {
        if is_boundary[i] {
            dist[i] = 0;
            queue.push_back(i);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &v in &adj_sub[u] {
            if dist[v] == usize::MAX {
                dist[v] = dist[u] + 1;
                queue.push_back(v);
            }
        }
    }
    dist
}

/// Exact joint `(body weight k, boundary distance r)` Pauli decomposition of an `m`-qubit Hermitian
/// matrix `op` (`2^m x 2^m`), excluding the identity `k = 0` component.
fn decompose_pauli_joint_k_r(
    m: usize,
    op: &[Complex64],
    boundary_dists: &[usize],
) -> (f64, BTreeMap<usize, f64>, BTreeMap<usize, f64>, BTreeMap<String, f64>) {
    let dim = 1usize << m;
    // Remove trace (identity component).
    let tr_mean = (0..dim).map(|i| op[i * dim + i].re).sum::<f64>() / (dim as f64);
    let mut traceless = op.to_vec();
    for i in 0..dim {
        traceless[i * dim + i] -= Complex64::new(tr_mean, 0.0);
    }
    let total_sq = frob_sq_c(&traceless) / (dim as f64);
    if total_sq < 1e-28 {
        return (0.0, BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    }

    let n_strings = 1usize << (2 * m);
    let mut by_k: BTreeMap<usize, f64> = BTreeMap::new();
    let mut by_r: BTreeMap<usize, f64> = BTreeMap::new();
    let mut joint: BTreeMap<String, f64> = BTreeMap::new();

    for code in 1..n_strings {
        // Decode Pauli string: 2 bits per site (0=I, 1=X, 2=Y, 3=Z).
        let mut x_mask = 0usize;
        let mut z_mask = 0usize;
        let mut y_count = 0usize;
        let mut weight_k = 0usize;
        let mut min_r = usize::MAX;
        for site in 0..m {
            let p = (code >> (2 * site)) & 3;
            if p != 0 {
                weight_k += 1;
                if boundary_dists[site] < min_r {
                    min_r = boundary_dists[site];
                }
            }
            if p == 1 || p == 2 {
                x_mask |= 1usize << site;
            }
            if p == 2 || p == 3 {
                z_mask |= 1usize << site;
            }
            if p == 2 {
                y_count += 1;
            }
        }
        // Compute Tr(traceless * P) directly in O(dim):
        // P |col> = i^{y_count} (-1)^{popcount(col & z_mask)} |col ^ x_mask>
        // Wait: Y|0> = i|1>, Y|1> = -i|0>, which is (i * X * Z) |col> = i * (-1)^{col_bit} |col ^ 1>.
        // Check: for col=0, i * (+1) |1> = i|1>, and for col=1, i * (-1) |0> = -i|0>. EXACT.
        let phase = match y_count & 3 {
            0 => Complex64::new(1.0, 0.0),
            1 => Complex64::new(0.0, 1.0),
            2 => Complex64::new(-1.0, 0.0),
            _ => Complex64::new(0.0, -1.0),
        };
        let mut tr = Complex64::ZERO;
        for col in 0..dim {
            let row = col ^ x_mask;
            let sign = if (col & z_mask).count_ones() % 2 == 0 {
                1.0
            } else {
                -1.0
            };
            // Tr(A P) = sum_col <col|A P|col> = sum_col A[col, row] * <row|P|col>
            // Wait: P|col> = phase * sign |row>, so <col|A P|col> = phase * sign * A[col, row]!
            tr += traceless[col * dim + row] * (phase * sign);
        }
        let coeff = tr.re / (dim as f64);
        let w = coeff * coeff / total_sq;
        *by_k.entry(weight_k).or_insert(0.0) += w;
        *by_r.entry(min_r).or_insert(0.0) += w;
        let key = format!("k{}_r{}", weight_k, min_r);
        *joint.entry(key).or_insert(0.0) += w;
    }

    (frob_sq_c(&traceless).sqrt(), by_k, by_r, joint)
}

/// Computes `K_A = -ln(rho_A)` from a strictly positive-definite Hermitian matrix `rho_A`
/// (`dim x dim`), enforcing `lambda_min > 1e-10` with zero eigenvalue clamping, and returning
/// `(K_A, lambda_min, von_neumann_entropy)`.
fn modular_hamiltonian_and_entropy(dim: usize, rho: &[Complex64]) -> (Vec<Complex64>, f64, f64) {
    let (vals, vecs) = hermitian_eigen_sorted(dim, rho);
    let min_eig = vals[0];
    assert!(
        min_eig > 1e-10,
        "reduced density matrix must be strictly positive definite (min_eig = {:e} <= 1e-10)",
        min_eig
    );
    let k_eigs: Vec<f64> = vals.iter().map(|&v| -v.ln()).collect();
    let entropy: f64 = -vals.iter().map(|&v| v * v.ln()).sum::<f64>();
    let k_mat = reconstruct_hermitian(dim, &vecs, &k_eigs);
    (k_mat, min_eig, entropy)
}

/// Helper to build a `ModularDecompRow` from an operator `op` on subsystem `sub_sites`.
#[allow(clippy::too_many_arguments)]
fn make_decomp_row(
    system: &str,
    regime: &str,
    operator: &str,
    n_total: usize,
    sub_sites: &[usize],
    boundary_dists: &[usize],
    depolarizing_eta: Option<f64>,
    min_eig: f64,
    op: &[Complex64],
) -> ModularDecompRow {
    let (frob, by_k, by_r, joint) = decompose_pauli_joint_k_r(sub_sites.len(), op, boundary_dists);
    let k_ge_3: f64 = by_k
        .iter()
        .filter(|(&k, _)| k >= 3)
        .map(|(_, &w)| w)
        .sum();
    let r0 = *by_r.get(&0).unwrap_or(&0.0);
    let r_ge_1: f64 = by_r
        .iter()
        .filter(|(&r, _)| r >= 1)
        .map(|(_, &w)| w)
        .sum();
    ModularDecompRow {
        system: system.to_string(),
        regime: regime.to_string(),
        operator: operator.to_string(),
        n_total_sites: n_total,
        n_sub_sites: sub_sites.len(),
        depolarizing_eta,
        min_eigenvalue_rho_a: min_eig,
        traceless_frob_norm: frob,
        weight_by_k: by_k,
        weight_by_r: by_r,
        joint_k_r: joint,
        k_ge_3_weight: k_ge_3,
        boundary_r0_weight: r0,
        interior_r_ge_1_weight: r_ge_1,
    }
}

/// Builds a global Gibbs density matrix `exp(-beta H) / Z` from real symmetric eigendecomposition.
fn gibbs_density_matrix_real(dim: usize, vals: &[f64], vecs: &[f64], beta: f64) -> Vec<f64> {
    let e0 = vals[0];
    let weights: Vec<f64> = vals.iter().map(|&e| (-beta * (e - e0)).exp()).collect();
    let z: f64 = weights.iter().sum();
    let probs: Vec<f64> = weights.iter().map(|&w| w / z).collect();

    let mut rho = vec![0.0f64; dim * dim];
    for r in 0..dim {
        for c in 0..dim {
            let mut acc = 0.0;
            for k in 0..dim {
                acc += vecs[r * dim + k] * probs[k] * vecs[c * dim + k];
            }
            rho[r * dim + c] = acc;
        }
    }
    rho
}

/// Builds the local subsystem Hamiltonian `H_A` (retaining only edges strictly inside `sub_sites`).
fn build_sub_hamiltonian_c(
    sub_sites: &[usize],
    all_edges: &[(usize, usize)],
    j_z: f64,
    j_x: f64,
    field_g: f64,
) -> Vec<Complex64> {
    let m = sub_sites.len();
    let mut sub_edges = Vec::new();
    for &(u, v) in all_edges {
        if let (Some(iu), Some(iv)) = (
            sub_sites.iter().position(|&s| s == u),
            sub_sites.iter().position(|&s| s == v),
        ) {
            sub_edges.push((iu, iv));
        }
    }
    let h_real = build_qubit_graph_hamiltonian(m, &sub_edges, j_z, j_x, field_g);
    h_real.into_iter().map(|x| Complex64::new(x, 0.0)).collect()
}

/// Runs the joint `(k, r)` modular decomposition across 1D chains (`L = 6, 8`), `D_4` clusters
/// (`K_4, O_6`), gapped Gibbs states, and strictly full-rank dynamical quenches.
/// Every evaluated reduced state is strictly full-rank positive definite (`lambda_min > 1e-10`).
pub fn audit_modular_decompositions() -> Vec<ModularDecompRow> {
    let mut rows = Vec::new();

    // 1. 1D chains L = 6 (|A| = 3) and L = 8 (|A| = 4): Gibbs across beta in {0.2, 0.5, 1.0, 2.0}.
    for &(n_sites, sub_len) in &[(6usize, 3usize), (8usize, 4usize)] {
        let dim = 1usize << n_sites;
        let edges: Vec<(usize, usize)> = (0..(n_sites - 1)).map(|i| (i, i + 1)).collect();
        let sub_sites: Vec<usize> = (0..sub_len).collect();
        let b_dists = boundary_distances_in_sub(n_sites, &edges, &sub_sites);
        let sys_name = format!("chain_L{}_A{}", n_sites, sub_len);

        let h_full = build_qubit_graph_hamiltonian(n_sites, &edges, 1.0, 0.4, 1.2);
        let (vals, vecs) = symmetric_eigen_sorted(dim, &h_full);
        let h_sub = build_sub_hamiltonian_c(&sub_sites, &edges, 1.0, 0.4, 1.2);

        for &beta in &[0.2f64, 0.5, 1.0, 2.0] {
            let rho_full = gibbs_density_matrix_real(dim, &vals, &vecs, beta);
            let rho_a = partial_trace_qubits_real(n_sites, &sub_sites, &rho_full);
            let (k_a, min_eig, _) = modular_hamiltonian_and_entropy(1usize << sub_len, &rho_a);
            let delta_k: Vec<Complex64> = k_a
                .iter()
                .zip(h_sub.iter())
                .map(|(&ka, &ha)| ka - ha * beta)
                .collect();
            let reg = format!("gibbs_beta_{:.1}", beta);
            rows.push(make_decomp_row(
                &sys_name, &reg, "K_A", n_sites, &sub_sites, &b_dists, None, min_eig, &k_a,
            ));
            rows.push(make_decomp_row(
                &sys_name, &reg, "DeltaK_A", n_sites, &sub_sites, &b_dists, None, min_eig, &delta_k,
            ));
        }

        // Gapped TFIM Gibbs state (g = 2.5, beta = 0.6, matching the gapped tripartite CMI state),
        // naturally strictly full-rank positive definite with zero artificial regulator.
        let h_gap = build_qubit_graph_hamiltonian(n_sites, &edges, 1.0, 0.0, 2.5);
        let (vals_g, vecs_g) = symmetric_eigen_sorted(dim, &h_gap);
        let rho_gap = gibbs_density_matrix_real(dim, &vals_g, &vecs_g, 0.6);
        let rho_a_gap = partial_trace_qubits_real(n_sites, &sub_sites, &rho_gap);
        let (k_a_gap, min_eig_gap, _) = modular_hamiltonian_and_entropy(1usize << sub_len, &rho_a_gap);
        rows.push(make_decomp_row(
            &sys_name,
            "gapped_g2.5_beta_0.6",
            "K_A",
            n_sites,
            &sub_sites,
            &b_dists,
            None,
            min_eig_gap,
            &k_a_gap,
        ));
    }

    // 2. Dynamical quench on L = 8 non-integrable tilted-field Ising chain from a strictly full-rank
    // local product Neel thermal state rho(0) = \otimes_i exp(+h_0 (-1)^i Z_i) / (2 cosh h_0)
    // with h_0 = 1.0 (purely 1-body K_A(0) at t = 0 and strictly positive definite for all t >= 0).
    {
        let n_sites = 8usize;
        let dim = 1usize << n_sites;
        let edges: Vec<(usize, usize)> = (0..(n_sites - 1)).map(|i| (i, i + 1)).collect();
        let sub_sites: Vec<usize> = vec![0, 1, 2, 3];
        let b_dists = boundary_distances_in_sub(n_sites, &edges, &sub_sites);
        let mut h_q = build_qubit_graph_hamiltonian(n_sites, &edges, 1.0, 0.0, 0.9);
        // Add longitudinal field +0.45 sum_i Z_i for non-integrable thermalization.
        for st in 0..dim {
            let mut z_sum = 0.0;
            for i in 0..n_sites {
                z_sum += if (st >> i) & 1 == 0 { 1.0 } else { -1.0 };
            }
            h_q[st * dim + st] += 0.45 * z_sum;
        }
        let (vals, vecs) = symmetric_eigen_sorted(dim, &h_q);

        // Product Neel thermal initial state with local polarization field h_0 = 1.0.
        let h0 = 1.0f64;
        let p_align = h0.exp() / (h0.exp() + (-h0).exp());
        let p_anti = 1.0 - p_align;
        let mut probs = vec![1.0f64; dim];
        for st in 0..dim {
            let mut p = 1.0;
            for i in 0..n_sites {
                let target_bit = i % 2;
                let bit = (st >> i) & 1;
                p *= if bit == target_bit { p_align } else { p_anti };
            }
            probs[st] = p;
        }

        for &t in &[0.3f64, 1.2, 4.0] {
            let rho_t = evolve_diag_density_matrix(dim, &vals, &vecs, &probs, t);
            let rho_a = partial_trace_qubits_complex(n_sites, &sub_sites, &rho_t);
            let (k_a, min_eig, _) = modular_hamiltonian_and_entropy(16, &rho_a);
            rows.push(make_decomp_row(
                "chain_L8_A4",
                &format!("quench_t_{:.1}", t),
                "K_A",
                n_sites,
                &sub_sites,
                &b_dists,
                None,
                min_eig,
                &k_a,
            ));
        }
    }

    // 3. D_4 clusters: K_4 (|A| = 2) and O_6 (|A| = 3 and |A| = 5 with interior r = 1 vertex!).
    let (k4_n, k4_edges, _) = d4_k4_edges();
    let (o6_n, o6_edges, o6_dists_from_0) = d4_o6_edges();
    // On O_6, vertex 0 has antipode where o6_dists_from_0[v] == 2, so putting antipode in A^c gives vertex 0 distance r = 1.
    let o6_antipode = o6_dists_from_0
        .iter()
        .position(|&d| d == 2)
        .expect("O_6 has an antipodal vertex");
    let o6_sub5: Vec<usize> = (0..6).filter(|&v| v != o6_antipode).collect();

    let d4_configs: Vec<(&str, usize, &[(usize, usize)], Vec<usize>, &[f64])> = vec![
        ("D4_K4_A2", k4_n, &k4_edges, vec![0, 1], &[0.2, 0.5, 1.0, 2.0]),
        ("D4_O6_A3", o6_n, &o6_edges, vec![0, 2, 3], &[0.2, 0.5, 1.0, 2.0]),
        ("D4_O6_A5", o6_n, &o6_edges, o6_sub5, &[0.2, 0.5, 1.0]),
    ];

    for (name, n_sites, edges, sub_sites, betas) in d4_configs {
        let dim = 1usize << n_sites;
        let b_dists = boundary_distances_in_sub(n_sites, edges, &sub_sites);
        let h_full = build_qubit_graph_hamiltonian(n_sites, edges, 0.7, 0.3, 1.0);
        let (vals, vecs) = symmetric_eigen_sorted(dim, &h_full);
        let h_sub = build_sub_hamiltonian_c(&sub_sites, edges, 0.7, 0.3, 1.0);

        for &beta in betas {
            let rho_full = gibbs_density_matrix_real(dim, &vals, &vecs, beta);
            let rho_a = partial_trace_qubits_real(n_sites, &sub_sites, &rho_full);
            let (k_a, min_eig, _) =
                modular_hamiltonian_and_entropy(1usize << sub_sites.len(), &rho_a);
            let delta_k: Vec<Complex64> = k_a
                .iter()
                .zip(h_sub.iter())
                .map(|(&ka, &ha)| ka - ha * beta)
                .collect();
            let reg = format!("gibbs_beta_{:.1}", beta);
            rows.push(make_decomp_row(
                name, &reg, "DeltaK_A", n_sites, &sub_sites, &b_dists, None, min_eig, &delta_k,
            ));
        }
    }

    rows
}

/// Applies a 2-qutrit `9 x 9` unitary gate `u9` to sites `(i, j)` of a `3^n`-dimensional state vector.
fn apply_2qutrit_gate(n_sites: usize, state: &mut [Complex64], i: usize, j: usize, u9: &[Complex64]) {
    let mut pow3 = vec![1usize; n_sites];
    for k in 1..n_sites {
        pow3[k] = pow3[k - 1] * 3;
    }
    let pi = pow3[i];
    let pj = pow3[j];
    let dim = state.len();

    for base in 0..dim {
        if (base / pi) % 3 != 0 || (base / pj) % 3 != 0 {
            continue;
        }
        let mut inp = [Complex64::ZERO; 9];
        for si in 0..3 {
            for sj in 0..3 {
                inp[si * 3 + sj] = state[base + si * pi + sj * pj];
            }
        }
        for ti in 0..3 {
            for tj in 0..3 {
                let row = ti * 3 + tj;
                let mut acc = Complex64::ZERO;
                for col in 0..9 {
                    acc += u9[row * 9 + col] * inp[col];
                }
                state[base + ti * pi + tj * pj] = acc;
            }
        }
    }
}

/// Nine `3 x 3` orthonormal Gell-Mann basis matrices `G_0 = I, G_1..G_8` satisfying
/// `(1/3) Tr(G_a^\dagger G_b) = delta_{ab}`.
fn gell_mann_orthonormal_9() -> [[Complex64; 9]; 9] {
    let c = |re: f64, im: f64| Complex64::new(re, im);
    let s3_2 = (1.5f64).sqrt();
    let s1_2 = (0.5f64).sqrt();
    let mut out = [[Complex64::ZERO; 9]; 9];
    // G_0 = I
    out[0][0] = c(1.0, 0.0);
    out[0][4] = c(1.0, 0.0);
    out[0][8] = c(1.0, 0.0);
    // Standard Gell-Mann lambda_1..lambda_8 have Tr(lambda_a^2) = 2, so multiply by sqrt(3/2).
    // lambda_1: (0,1)+(1,0)
    out[1][1] = c(s3_2, 0.0);
    out[1][3] = c(s3_2, 0.0);
    // lambda_2: -i(0,1)+i(1,0)
    out[2][1] = c(0.0, -s3_2);
    out[2][3] = c(0.0, s3_2);
    // lambda_3: diag(1, -1, 0) * sqrt(3/2)
    out[3][0] = c(s3_2, 0.0);
    out[3][4] = c(-s3_2, 0.0);
    // lambda_4: (0,2)+(2,0)
    out[4][2] = c(s3_2, 0.0);
    out[4][6] = c(s3_2, 0.0);
    // lambda_5: -i(0,2)+i(2,0)
    out[5][2] = c(0.0, -s3_2);
    out[5][6] = c(0.0, s3_2);
    // lambda_6: (1,2)+(2,1)
    out[6][5] = c(s3_2, 0.0);
    out[6][7] = c(s3_2, 0.0);
    // lambda_7: -i(1,2)+i(2,1)
    out[7][5] = c(0.0, -s3_2);
    out[7][7] = c(0.0, s3_2);
    // lambda_8: diag(1, 1, -2) / sqrt(3) * sqrt(3/2) = diag(1, 1, -2) / sqrt(2)
    out[8][0] = c(s1_2, 0.0);
    out[8][4] = c(s1_2, 0.0);
    out[8][8] = c(-2.0 * s1_2, 0.0);
    out
}

/// Audits the 6-qutrit scrambled circuit (`dim = 729`, `dim_A = 27`), verifying the 3-body modular
/// scrambling wall against the exact combinatorial Haar prediction `512 / 728`.
pub fn audit_qutrit_scrambling_wall() -> QutritScramblingRow {
    let n_sites = 6usize;
    let sub_sites = 3usize;
    let dim_total = 3usize.pow(n_sites as u32);
    let dim_sub = 3usize.pow(sub_sites as u32);
    let dim_env = dim_total / dim_sub;
    let layers = 10usize;

    let mut rng = DetRng::from_seed_u64(0x6372_616D_626C_6506);
    let mut psi = vec![Complex64::ZERO; dim_total];
    // Product initial state |0, 1, 2, 0, 1, 2>
    let init_idx = 0 + 1 * 3 + 2 * 9 + 0 * 27 + 1 * 81 + 2 * 243;
    psi[init_idx] = Complex64::new(1.0, 0.0);

    for layer in 0..layers {
        let start = layer % 2;
        let mut i = start;
        while i + 1 < n_sites {
            let u9 = random_unitary(9, &mut rng);
            apply_2qutrit_gate(n_sites, &mut psi, i, i + 1, &u9);
            i += 2;
        }
        // Periodic wrap bond on odd layers for fast isotropic scrambling.
        if layer % 2 == 1 {
            let u9 = random_unitary(9, &mut rng);
            apply_2qutrit_gate(n_sites, &mut psi, n_sites - 1, 0, &u9);
        }
    }

    // Partial trace over sites {3, 4, 5}: index = a + e * 27 for a in 0..27, e in 0..27.
    let mut rho_a = vec![Complex64::ZERO; dim_sub * dim_sub];
    for a in 0..dim_sub {
        for b in 0..dim_sub {
            let mut acc = Complex64::ZERO;
            for e in 0..dim_env {
                acc += psi[a + e * dim_sub] * psi[b + e * dim_sub].conj();
            }
            rho_a[a * dim_sub + b] = acc;
        }
    }
    let (mut k_a, min_eig, _) = modular_hamiltonian_and_entropy(dim_sub, &rho_a);
    let tr_mean = (0..dim_sub).map(|i| k_a[i * dim_sub + i].re).sum::<f64>() / (dim_sub as f64);
    for i in 0..dim_sub {
        k_a[i * dim_sub + i] -= Complex64::new(tr_mean, 0.0);
    }
    let total_sq = frob_sq_c(&k_a) / (dim_sub as f64);

    // Exact 728-element 3-qutrit Gell-Mann expansion.
    let gm = gell_mann_orthonormal_9();
    let mut w_by_k = [0.0f64; 4];
    for a0 in 0..9 {
        for a1 in 0..9 {
            for a2 in 0..9 {
                let k = (if a0 != 0 { 1 } else { 0 })
                    + (if a1 != 0 { 1 } else { 0 })
                    + (if a2 != 0 { 1 } else { 0 });
                if k == 0 {
                    continue;
                }
                let mut tr = Complex64::ZERO;
                for r0 in 0..3 {
                    for c0 in 0..3 {
                        let g0 = gm[a0][r0 * 3 + c0];
                        if g0 == Complex64::ZERO {
                            continue;
                        }
                        for r1 in 0..3 {
                            for c1 in 0..3 {
                                let g01 = g0 * gm[a1][r1 * 3 + c1];
                                if g01 == Complex64::ZERO {
                                    continue;
                                }
                                for r2 in 0..3 {
                                    for c2 in 0..3 {
                                        let g012 = g01 * gm[a2][r2 * 3 + c2];
                                        if g012 == Complex64::ZERO {
                                            continue;
                                        }
                                        let row = r0 + 3 * r1 + 9 * r2;
                                        let col = c0 + 3 * c1 + 9 * c2;
                                        // Tr(K_A * G) = sum_{row, col} K_A[col, row] * G[row, col]
                                        tr += k_a[col * dim_sub + row] * g012;
                                    }
                                }
                            }
                        }
                    }
                }
                let coeff = tr.re / (dim_sub as f64);
                w_by_k[k] += coeff * coeff / total_sq;
            }
        }
    }

    let haar_ratio = Ratio::new(512i128, 728i128);
    let haar_w3 = (*haar_ratio.numer() as f64) / (*haar_ratio.denom() as f64);

    QutritScramblingRow {
        total_qutrits: n_sites,
        sub_qutrits: sub_sites,
        dim_total,
        dim_sub,
        circuit_layers: layers,
        min_eigenvalue_rho_a: min_eig,
        w1_squared_fraction: w_by_k[1],
        w2_squared_fraction: w_by_k[2],
        w3_squared_fraction: w_by_k[3],
        w3_amplitude_fraction: w_by_k[3].sqrt(),
        haar_combinatorial_num: *haar_ratio.numer(),
        haar_combinatorial_den: *haar_ratio.denom(),
        haar_combinatorial_w3: haar_w3,
        exceeds_scrambling_floor: w_by_k[3] > 0.60,
    }
}

/// Embeds an operator `op_sub` acting on local qubit subset `sub_local` (indices in `0..n_abc`)
/// into `2^n_abc x 2^n_abc` as `op_sub tensor I_{complement}`.
fn embed_sub_operator_c(n_abc: usize, sub_local: &[usize], op_sub: &[Complex64]) -> Vec<Complex64> {
    let dim = 1usize << n_abc;
    let sub_dim = 1usize << sub_local.len();
    let mut is_sub = vec![false; n_abc];
    for &s in sub_local {
        is_sub[s] = true;
    }
    let comp_local: Vec<usize> = (0..n_abc).filter(|&s| !is_sub[s]).collect();
    let comp_dim = 1usize << comp_local.len();

    let mut sub_masks = vec![0usize; sub_dim];
    for a in 0..sub_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in sub_local.iter().enumerate() {
            if (a >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        sub_masks[a] = mask;
    }
    let mut comp_masks = vec![0usize; comp_dim];
    for e in 0..comp_dim {
        let mut mask = 0usize;
        for (bit_idx, &site) in comp_local.iter().enumerate() {
            if (e >> bit_idx) & 1 == 1 {
                mask |= 1usize << site;
            }
        }
        comp_masks[e] = mask;
    }

    let mut out = vec![Complex64::ZERO; dim * dim];
    for a in 0..sub_dim {
        let ma = sub_masks[a];
        for b in 0..sub_dim {
            let val = op_sub[a * sub_dim + b];
            if val == Complex64::ZERO {
                continue;
            }
            let mb = sub_masks[b];
            for &me in &comp_masks {
                out[(ma | me) * dim + (mb | me)] = val;
            }
        }
    }
    out
}

/// Applies a 2-qubit `4 x 4` unitary gate to sites `(i, j)` of a `2^n`-dimensional state vector.
fn apply_2qubit_gate(state: &mut [Complex64], i: usize, j: usize, u4: &[Complex64]) {
    let dim = state.len();
    let bi = 1usize << i;
    let bj = 1usize << j;
    for base in 0..dim {
        if (base & bi) != 0 || (base & bj) != 0 {
            continue;
        }
        let idx = [base, base | bj, base | bi, base | bi | bj];
        let inp = [state[idx[0]], state[idx[1]], state[idx[2]], state[idx[3]]];
        for r in 0..4 {
            let mut acc = Complex64::ZERO;
            for c in 0..4 {
                acc += u4[r * 4 + c] * inp[c];
            }
            state[idx[r]] = acc;
        }
    }
}

/// Audits tripartite CMI `I(A:C|B)` and modular additivity defect `Delta_M` across buffer widths
/// `|B| = 1, 2, 3` (`|A| = 2, |C| = 2`) for thermal, gapped, critical, and scrambled `L = 8` chains.
pub fn audit_tripartite_cmi() -> Vec<TripartiteCmiRow> {
    let n_total = 8usize;
    let dim_total = 1usize << n_total;
    let edges: Vec<(usize, usize)> = (0..(n_total - 1)).map(|i| (i, i + 1)).collect();

    // Prepare 4 full-chain states: 3 mixed real density matrices + 1 pure scrambled complex state.
    let h_therm = build_qubit_graph_hamiltonian(n_total, &edges, 1.0, 0.0, 1.5);
    let (v_t, u_t) = symmetric_eigen_sorted(dim_total, &h_therm);
    let rho_thermal = gibbs_density_matrix_real(dim_total, &v_t, &u_t, 0.5);

    let h_gap = build_qubit_graph_hamiltonian(n_total, &edges, 1.0, 0.0, 2.5);
    let (v_g, u_g) = symmetric_eigen_sorted(dim_total, &h_gap);
    let rho_gapped = gibbs_density_matrix_real(dim_total, &v_g, &u_g, 0.6);

    let h_crit = build_qubit_graph_hamiltonian(n_total, &edges, 1.0, 0.0, 1.0);
    let (v_c, u_c) = symmetric_eigen_sorted(dim_total, &h_crit);
    let rho_critical = gibbs_density_matrix_real(dim_total, &v_c, &u_c, 1.2);

    // 8-qubit deeply scrambled brickwork circuit (10 layers).
    let mut rng = DetRng::from_seed_u64(0xC0DE_8B17_5C7A_0008);
    let mut psi_scram = vec![Complex64::ZERO; dim_total];
    psi_scram[0b1010_0101] = Complex64::new(1.0, 0.0);
    for layer in 0..10 {
        let start = layer % 2;
        let mut i = start;
        while i + 1 < n_total {
            let u4 = random_unitary(4, &mut rng);
            apply_2qubit_gate(&mut psi_scram, i, i + 1, &u4);
            i += 2;
        }
        if layer % 2 == 1 {
            let u4 = random_unitary(4, &mut rng);
            apply_2qubit_gate(&mut psi_scram, n_total - 1, 0, &u4);
        }
    }

    const SCRAM_DEPOL_ETA: f64 = 1e-2;
    enum FullState<'a> {
        MixedReal(&'a [f64]),
        DepolarizedPure { psi: &'a [Complex64], eta: f64 },
    }

    let regimes = [
        ("thermal_beta_0.5", FullState::MixedReal(&rho_thermal)),
        ("gapped_g2.5_beta_0.6", FullState::MixedReal(&rho_gapped)),
        ("critical_g1.0_beta_1.2", FullState::MixedReal(&rho_critical)),
        (
            "scrambled_circuit_L8",
            FullState::DepolarizedPure {
                psi: &psi_scram,
                eta: SCRAM_DEPOL_ETA,
            },
        ),
    ];

    let mut rows = Vec::new();
    for (name, state) in &regimes {
        let eta_opt = match state {
            FullState::MixedReal(_) => None,
            FullState::DepolarizedPure { eta, .. } => Some(*eta),
        };
        for b_width in [1usize, 2, 3] {
            let n_abc = 4 + b_width;
            let dim_abc = 1usize << n_abc;
            let sites_abc: Vec<usize> = (0..n_abc).collect();
            let sites_ab: Vec<usize> = (0..(2 + b_width)).collect();
            let sites_bc: Vec<usize> = (2..n_abc).collect();
            let sites_b: Vec<usize> = (2..(2 + b_width)).collect();

            let get_red = |subset: &[usize]| -> Vec<Complex64> {
                match state {
                    FullState::MixedReal(rho) => partial_trace_qubits_real(n_total, subset, rho),
                    FullState::DepolarizedPure { psi, eta } => {
                        partial_trace_qubits_depolarized_pure(n_total, subset, psi, *eta)
                    }
                }
            };

            let rho_abc = get_red(&sites_abc);
            let rho_ab = get_red(&sites_ab);
            let rho_bc = get_red(&sites_bc);
            let rho_b = get_red(&sites_b);

            let (k_abc, min_abc, s_abc) = modular_hamiltonian_and_entropy(dim_abc, &rho_abc);
            let (k_ab_s, min_ab, s_ab) =
                modular_hamiltonian_and_entropy(1usize << sites_ab.len(), &rho_ab);
            let (k_bc_s, min_bc, s_bc) =
                modular_hamiltonian_and_entropy(1usize << sites_bc.len(), &rho_bc);
            let (k_b_s, min_b, s_b) =
                modular_hamiltonian_and_entropy(1usize << sites_b.len(), &rho_b);

            let min_eig_all = min_abc.min(min_ab).min(min_bc).min(min_b);
            assert!(
                min_eig_all > 1e-10,
                "tripartite CMI {} |B|={} has non-positive marginal min_eig={:e}",
                name,
                b_width,
                min_eig_all
            );

            let k_ab_emb = embed_sub_operator_c(n_abc, &sites_ab, &k_ab_s);
            let k_bc_emb = embed_sub_operator_c(n_abc, &sites_bc, &k_bc_s);
            let k_b_emb = embed_sub_operator_c(n_abc, &sites_b, &k_b_s);

            let mut delta_m = vec![Complex64::ZERO; dim_abc * dim_abc];
            for idx in 0..(dim_abc * dim_abc) {
                delta_m[idx] = k_ab_emb[idx] + k_bc_emb[idx] - k_b_emb[idx] - k_abc[idx];
            }

            let cmi = s_ab + s_bc - s_b - s_abc;
            let tr_val = trace_mul_c(dim_abc, &rho_abc, &delta_m).re;
            let (dm_eigs, _) = hermitian_eigen_sorted(dim_abc, &delta_m);
            let op_norm = dm_eigs.into_iter().map(f64::abs).fold(0.0f64, f64::max);

            rows.push(TripartiteCmiRow {
                regime: (*name).to_string(),
                buffer_width: b_width,
                depolarizing_eta: eta_opt,
                min_eig_all_marginals: min_eig_all,
                s_ab,
                s_bc,
                s_b,
                s_abc,
                cmi_i_acb: cmi,
                trace_rho_delta_m: tr_val,
                identity_abs_error: (tr_val - cmi).abs(),
                delta_m_op_norm: op_norm,
                op_norm_bound_holds: op_norm + 1e-12 >= cmi.abs(),
            });
        }
    }
    rows
}

/// Runs the complete non-commuting modular locality, scrambling wall, and tripartite CMI audit.
pub fn run_modular_locality_audit() -> ModularLocalityReport {
    let noncommuting_first_law = audit_noncommuting_first_law();
    let first_law_all_verified = noncommuting_first_law.iter().all(|r| {
        r.first_law_abs_error < 1e-13
            && r.frob_overlap_abs_error < 1e-13
            && r.quadratic_bound_holds
    }) && noncommuting_first_law
        .iter()
        .any(|r| r.commutator_frob_norm > 0.05);

    let modular_decompositions = audit_modular_decompositions();
    let qutrit_scrambling_wall = audit_qutrit_scrambling_wall();
    let tripartite_cmi = audit_tripartite_cmi();

    let cmi_identities_all_verified = tripartite_cmi
        .iter()
        .all(|r| r.identity_abs_error < 1e-13 && r.op_norm_bound_holds);

    let cmi_of = |reg: &str, bw: usize| -> f64 {
        tripartite_cmi
            .iter()
            .find(|r| r.regime == reg && r.buffer_width == bw)
            .map(|r| r.cmi_i_acb)
            .unwrap_or(0.0)
    };

    let thermal_cmi_decay_verified =
        cmi_of("thermal_beta_0.5", 3) < 0.1 * cmi_of("thermal_beta_0.5", 1)
            && cmi_of("thermal_beta_0.5", 2) < cmi_of("thermal_beta_0.5", 1);
    let gapped_cmi_decay_verified =
        cmi_of("gapped_g2.5_beta_0.6", 3) < 0.25 * cmi_of("gapped_g2.5_beta_0.6", 1)
            && cmi_of("gapped_g2.5_beta_0.6", 2) < cmi_of("gapped_g2.5_beta_0.6", 1);
    let scrambled_cmi_wall_verified = cmi_of("scrambled_circuit_L8", 1) > 0.5
        && cmi_of("scrambled_circuit_L8", 2) > 0.5
        && cmi_of("scrambled_circuit_L8", 3) > 0.5;

    ModularLocalityReport {
        noncommuting_first_law,
        first_law_all_verified,
        modular_decompositions,
        qutrit_scrambling_wall,
        tripartite_cmi,
        cmi_identities_all_verified,
        thermal_cmi_decay_verified,
        gapped_cmi_decay_verified,
        scrambled_cmi_wall_verified,
    }
}
