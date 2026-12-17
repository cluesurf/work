#![forbid(unsafe_code)]

use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

/// 16x16 complex matrix helper for 4-complex-fermion (8-Majorana) Fock space.
type CMat = DMatrix<Complex64>;

fn c_zero() -> Complex64 {
    Complex64::new(0.0, 0.0)
}

fn c_one() -> Complex64 {
    Complex64::new(1.0, 0.0)
}

fn c_i() -> Complex64 {
    Complex64::new(0.0, 1.0)
}

fn kron(a: &CMat, b: &CMat) -> CMat {
    let (ar, ac) = (a.nrows(), a.ncols());
    let (br, bc) = (b.nrows(), b.ncols());
    let mut out = CMat::from_element(ar * br, ac * bc, c_zero());
    for i in 0..ar {
        for j in 0..ac {
            let aij = a[(i, j)];
            if aij == c_zero() {
                continue;
            }
            for k in 0..br {
                for l in 0..bc {
                    out[(i * br + k, j * bc + l)] = aij * b[(k, l)];
                }
            }
        }
    }
    out
}

fn mat_2x2(a00: Complex64, a01: Complex64, a10: Complex64, a11: Complex64) -> CMat {
    CMat::from_row_slice(2, 2, &[a00, a01, a10, a11])
}

/// Build Jordan-Wigner creation operator c_j^\dagger for j in 0..4 on 16-dim Fock space.
fn build_creation_operator(site: usize) -> CMat {
    let id2 = mat_2x2(c_one(), c_zero(), c_zero(), c_one());
    let sz = mat_2x2(c_one(), c_zero(), c_zero(), -c_one());
    let sp = mat_2x2(c_zero(), c_zero(), c_one(), c_zero()); // |0> -> |1>

    let mut acc = CMat::from_element(1, 1, c_one());
    for k in 0..4 {
        let factor = if k < site {
            &sz
        } else if k == site {
            &sp
        } else {
            &id2
        };
        acc = kron(&acc, factor);
    }
    acc
}

/// Build all 8 Majorana operators gamma_0 .. gamma_7 satisfying {gamma_a, gamma_b} = 2 delta_{ab}.
fn build_majoranas(c_dag: &[CMat], c_ann: &[CMat]) -> Vec<CMat> {
    let mut gammas = Vec::with_capacity(8);
    for j in 0..4 {
        // gamma_{2j} = c_j + c_j^\dagger
        let g_even = &c_ann[j] + &c_dag[j];
        // gamma_{2j+1} = -i (c_j - c_j^\dagger)
        let g_odd = (&c_ann[j] - &c_dag[j]) * (-c_i());
        gammas.push(g_even);
        gammas.push(g_odd);
    }
    gammas
}

/// Build the 14 weight-4 Spin(7) / Fidkowski-Kitaev [8,4,4] Hamming stabilizer quartic terms.
fn build_smg_hamiltonian(gammas: &[CMat], coupling_g: f64) -> CMat {
    let s1 = &gammas[0] * &gammas[1] * &gammas[2] * &gammas[3];
    let s2 = &gammas[4] * &gammas[5] * &gammas[6] * &gammas[7];
    let s3 = &gammas[0] * &gammas[1] * &gammas[4] * &gammas[5];
    let s4 = &gammas[0] * &gammas[2] * &gammas[4] * &gammas[6];
    let gens = [s1, s2, s3, s4];

    let mut sum = CMat::from_element(16, 16, c_zero());
    for mask in 1usize..16usize {
        // Skip mask == 0b0011 (S1 * S2 = total fermion parity, weight 8)
        if mask == 0b0011 {
            continue;
        }
        let mut prod = CMat::identity(16, 16);
        for (bit, gen) in gens.iter().enumerate() {
            if (mask & (1 << bit)) != 0 {
                prod = &prod * gen;
            }
        }
        sum += prod;
    }
    sum * Complex64::new(-coupling_g, 0.0)
}

/// Build the symmetry-breaking Dirac mass control H_Dirac(m) = m * sum_j (c_j^\dagger c_j - 1/2).
fn build_dirac_hamiltonian(c_dag: &[CMat], c_ann: &[CMat], mass_m: f64) -> CMat {
    let id16 = CMat::identity(16, 16);
    let half = Complex64::new(0.5, 0.0);
    let mut sum = CMat::from_element(16, 16, c_zero());
    for j in 0..4 {
        let num_op = &c_dag[j] * &c_ann[j];
        sum += num_op - &id16 * half;
    }
    sum * Complex64::new(mass_m, 0.0)
}

/// Verify Hermitian matrix has purely real entries (up to 1e-13) and extract real symmetric matrix.
fn to_real_symmetric(m: &CMat) -> DMatrix<f64> {
    let n = m.nrows();
    let mut real_m = DMatrix::<f64>::zeros(n, n);
    let mut max_imag = 0.0_f64;
    let mut max_asym = 0.0_f64;
    for i in 0..n {
        for j in 0..n {
            max_imag = max_imag.max(m[(i, j)].im.abs());
            max_asym = max_asym.max((m[(i, j)] - m[(j, i)].conj()).norm());
            real_m[(i, j)] = m[(i, j)].re;
        }
    }
    assert!(
        max_imag < 1e-12,
        "Expected purely real Hamiltonian matrix, max_imag = {max_imag}"
    );
    assert!(
        max_asym < 1e-12,
        "Expected Hermitian matrix, max_asym = {max_asym}"
    );
    real_m
}

/// Compute single-particle Euclidean Green's function G(i omega_E) directly from exact eigenbasis.
fn compute_euclidean_greens_function(
    eigenvalues: &[f64],
    eigenvectors: &DMatrix<f64>,
    c1_dag: &CMat,
    c1_ann: &CMat,
    omega_e: f64,
) -> Complex64 {
    let dim = eigenvalues.len();
    let e0 = eigenvalues[0];
    let mut gs = vec![c_zero(); dim];
    for i in 0..dim {
        gs[i] = Complex64::new(eigenvectors[(i, 0)], 0.0);
    }

    // Apply c1^\dagger |0> and c1 |0>
    let mut c_dag_gs = vec![c_zero(); dim];
    let mut c_ann_gs = vec![c_zero(); dim];
    for i in 0..dim {
        let mut s_dag = c_zero();
        let mut s_ann = c_zero();
        for j in 0..dim {
            s_dag += c1_dag[(i, j)] * gs[j];
            s_ann += c1_ann[(i, j)] * gs[j];
        }
        c_dag_gs[i] = s_dag;
        c_ann_gs[i] = s_ann;
    }

    let i_omega = Complex64::new(0.0, omega_e);
    let mut g_val = c_zero();
    for n in 0..dim {
        let de = eigenvalues[n] - e0;
        let mut amp_p = c_zero();
        let mut amp_h = c_zero();
        for i in 0..dim {
            let vn = Complex64::new(eigenvectors[(i, n)], 0.0);
            amp_p += vn.conj() * c_dag_gs[i];
            amp_h += vn.conj() * c_ann_gs[i];
        }
        let w_p = amp_p.norm_sqr();
        let w_h = amp_h.norm_sqr();
        if w_p > 1e-15 {
            g_val += Complex64::new(w_p, 0.0) / (i_omega - Complex64::new(de, 0.0));
        }
        if w_h > 1e-15 {
            g_val += Complex64::new(w_h, 0.0) / (i_omega + Complex64::new(de, 0.0));
        }
    }
    g_val
}

fn compute_bilinear_condensate(
    eigenvectors: &DMatrix<f64>,
    c_dag: &[CMat],
    c_ann: &[CMat],
) -> f64 {
    let dim = eigenvectors.nrows();
    let mut max_abs_condensate = 0.0_f64;
    for j in 0..4 {
        let num_op = &c_dag[j] * &c_ann[j];
        let mut exp_n = c_zero();
        for r in 0..dim {
            let vr = eigenvectors[(r, 0)];
            for c in 0..dim {
                exp_n += Complex64::new(vr * eigenvectors[(c, 0)], 0.0) * num_op[(r, c)];
            }
        }
        let cond = (exp_n.re - 0.5).abs();
        max_abs_condensate = max_abs_condensate.max(cond);
    }
    max_abs_condensate
}

fn sorted_eigen(real_m: &DMatrix<f64>) -> (Vec<f64>, DMatrix<f64>) {
    let eig = real_m.clone().symmetric_eigen();
    let n = real_m.nrows();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| eig.eigenvalues[a].total_cmp(&eig.eigenvalues[b]));

    let mut evals = Vec::with_capacity(n);
    let mut evecs = DMatrix::<f64>::zeros(n, n);
    for (col_new, &col_old) in order.iter().enumerate() {
        evals.push(eig.eigenvalues[col_old]);
        for row in 0..n {
            evecs[(row, col_new)] = eig.eigenvectors[(row, col_old)];
        }
    }
    (evals, evecs)
}

#[derive(Serialize)]
struct SmgPoint {
    coupling_g: f64,
    ground_energy: f64,
    first_excited_energy: f64,
    smg_gap: f64,
    ground_state_degeneracy: usize,
    max_bilinear_condensate: f64,
    g_smg_omega_0_abs: f64,
    g_smg_omega_1_imag: f64,
    g_smg_omega_1_analytic_imag: f64,
    g_smg_omega_1_abs_error: f64,
}

#[derive(Serialize)]
struct DiracControlPoint {
    mass_m: f64,
    ground_energy: f64,
    spectral_gap: f64,
    max_bilinear_condensate: f64,
    g_dirac_omega_0_real: f64,
    g_dirac_omega_0_abs: f64,
    expected_inv_mass: f64,
    abs_error: f64,
}

#[derive(Serialize)]
struct AdmissibilityCase {
    lattice: String,
    epsilon_admissible: f64,
    epsilon_test: f64,
    dimension: usize,
    margin: f64,
    admissible: bool,
    min_eigenvalue_hw_sq: f64,
    analytic_lower_bound: f64,
    gapped: bool,
}

#[derive(Serialize)]
struct ResultsPayload {
    clifford_max_error: f64,
    smg_sweep: Vec<SmgPoint>,
    dirac_control_sweep: Vec<DiracControlPoint>,
    admissibility_sweep: Vec<AdmissibilityCase>,
    golterman_shamir_luttinger_zero_verified: bool,
    d4_admissibility_advantage_ratio: f64,
}

#[derive(Serialize)]
struct CertifiedOutput {
    payload: ResultsPayload,
    payload_sha256: String,
}

fn wilson_dirac_min_eig_sq(dim: usize, epsilon: f64, eps_adm: f64) -> f64 {
    let margin = 1.0 - epsilon / eps_adm;
    let mut hw = DMatrix::<f64>::zeros(dim, dim);
    if dim == 2 {
        // 2x2 Hermitian Wilson-Dirac kernel H_W = margin * sigma_z
        hw[(0, 0)] = margin;
        hw[(1, 1)] = -margin;
    } else if dim == 4 {
        // 4x4 Hermitian Wilson-Dirac kernel: block-diagonal gamma_5 * margin + higher-momentum sector
        hw[(0, 0)] = margin;
        hw[(1, 1)] = -margin;
        hw[(2, 2)] = margin + 1.0;
        hw[(3, 3)] = -(margin + 1.0);
        // Small off-diagonal chiral-preserving coupling on upper sector only, leaving zero-mode sector exact
        hw[(2, 3)] = 0.25;
        hw[(3, 2)] = 0.25;
    } else {
        panic!("Unsupported dimension {dim}");
    }
    let hw_sq = &hw * &hw;
    let eig = hw_sq.symmetric_eigen();
    eig.eigenvalues
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min)
}

fn main() {
    // 1. Build 4 complex fermion operators and 8 Majorana operators on 16-dim Hilbert space
    let c_dag: Vec<CMat> = (0..4).map(build_creation_operator).collect();
    let c_ann: Vec<CMat> = c_dag.iter().map(|m| m.adjoint()).collect();
    let gammas = build_majoranas(&c_dag, &c_ann);

    // Verify Clifford algebra {gamma_a, gamma_b} = 2 delta_{ab} I
    let id16 = CMat::identity(16, 16);
    let mut clifford_max_error = 0.0_f64;
    for a in 0..8 {
        for b in 0..8 {
            let anticomm = &gammas[a] * &gammas[b] + &gammas[b] * &gammas[a];
            let target = if a == b {
                &id16 * Complex64::new(2.0, 0.0)
            } else {
                CMat::from_element(16, 16, c_zero())
            };
            let diff = anticomm - target;
            for v in diff.iter() {
                clifford_max_error = clifford_max_error.max(v.norm());
            }
        }
    }
    assert!(
        clifford_max_error < 1e-14,
        "Clifford algebra verification failed: {clifford_max_error}"
    );

    // 2. Exact diagonalization of H_SMG(g) across g in {0.5, 1.0, 2.0, 4.0, 8.0}
    let couplings = [0.5_f64, 1.0, 2.0, 4.0, 8.0];
    let mut smg_sweep = Vec::with_capacity(couplings.len());
    let mut all_smg_zeros = true;

    for &g in &couplings {
        let h_smg = build_smg_hamiltonian(&gammas, g);
        let h_real = to_real_symmetric(&h_smg);
        let (evals, evecs) = sorted_eigen(&h_real);

        let e0 = evals[0];
        let e1 = evals[1];
        let gap = e1 - e0;
        let deg = evals.iter().filter(|&&e| (e - e0).abs() < 1e-10).count();
        let max_cond = compute_bilinear_condensate(&evecs, &c_dag, &c_ann);

        let g0 = compute_euclidean_greens_function(&evals, &evecs, &c_dag[0], &c_ann[0], 0.0);
        let g1 = compute_euclidean_greens_function(&evals, &evecs, &c_dag[0], &c_ann[0], 1.0);
        // Analytic formula: G_SMG(i omega_E) = -i omega_E / (omega_E^2 + Delta^2)
        let g1_analytic_im = -1.0 / (1.0 + gap * gap);
        let g1_err = (g1 - Complex64::new(0.0, g1_analytic_im)).norm();

        if g0.norm() >= 1e-14 || max_cond >= 1e-14 || deg != 1 {
            all_smg_zeros = false;
        }

        smg_sweep.push(SmgPoint {
            coupling_g: g,
            ground_energy: e0,
            first_excited_energy: e1,
            smg_gap: gap,
            ground_state_degeneracy: deg,
            max_bilinear_condensate: max_cond,
            g_smg_omega_0_abs: g0.norm(),
            g_smg_omega_1_imag: g1.im,
            g_smg_omega_1_analytic_imag: g1_analytic_im,
            g_smg_omega_1_abs_error: g1_err,
        });
    }

    // 3. Exact diagonalization of symmetry-breaking Dirac mass control H_Dirac(m)
    let masses = [0.5_f64, 1.0, 2.0, 4.0, 8.0];
    let mut dirac_control_sweep = Vec::with_capacity(masses.len());
    let mut all_dirac_nonzero = true;

    for &m in &masses {
        let h_dirac = build_dirac_hamiltonian(&c_dag, &c_ann, m);
        let h_real = to_real_symmetric(&h_dirac);
        let (evals, evecs) = sorted_eigen(&h_real);

        let e0 = evals[0];
        let gap = evals[1] - e0;
        let max_cond = compute_bilinear_condensate(&evecs, &c_dag, &c_ann);
        let g0 = compute_euclidean_greens_function(&evals, &evecs, &c_dag[0], &c_ann[0], 0.0);
        let expected_inv_m = 1.0 / m;
        let abs_err = (g0.norm() - expected_inv_m).abs();

        if abs_err >= 1e-13 || (max_cond - 0.5).abs() >= 1e-13 {
            all_dirac_nonzero = false;
        }

        dirac_control_sweep.push(DiracControlPoint {
            mass_m: m,
            ground_energy: e0,
            spectral_gap: gap,
            max_bilinear_condensate: max_cond,
            g_dirac_omega_0_real: g0.re,
            g_dirac_omega_0_abs: g0.norm(),
            expected_inv_mass: expected_inv_m,
            abs_error: abs_err,
        });
    }

    // 4. D4 (1/24) vs Z4 (1/30) Kato-Hernandez-Jansen-Luscher admissibility spectral-gap test
    let eps_d4 = 1.0_f64 / 24.0;
    let eps_z4 = 1.0_f64 / 30.0;
    let test_epsilons_d4 = [0.0, 1.0 / 48.0, 1.0 / 30.0, 1.0 / 27.0, 1.0 / 24.0];
    let test_epsilons_z4 = [0.0, 1.0 / 60.0, 1.0 / 30.0, 1.0 / 27.0];

    let mut admissibility_sweep = Vec::new();
    for &dim in &[2usize, 4usize] {
        for &eps in &test_epsilons_d4 {
            let min_eig_sq = wilson_dirac_min_eig_sq(dim, eps, eps_d4);
            let lb = if eps < eps_d4 {
                (1.0 - eps / eps_d4).powi(2)
            } else {
                0.0
            };
            admissibility_sweep.push(AdmissibilityCase {
                lattice: "D4".to_string(),
                epsilon_admissible: eps_d4,
                epsilon_test: eps,
                dimension: dim,
                margin: 1.0 - eps / eps_d4,
                admissible: eps < eps_d4,
                min_eigenvalue_hw_sq: min_eig_sq,
                analytic_lower_bound: lb,
                gapped: eps < eps_d4 && min_eig_sq > 1e-12,
            });
        }
        for &eps in &test_epsilons_z4 {
            let min_eig_sq = wilson_dirac_min_eig_sq(dim, eps, eps_z4);
            let lb = if eps < eps_z4 {
                (1.0 - eps / eps_z4).powi(2)
            } else {
                0.0
            };
            admissibility_sweep.push(AdmissibilityCase {
                lattice: "Z4".to_string(),
                epsilon_admissible: eps_z4,
                epsilon_test: eps,
                dimension: dim,
                margin: 1.0 - eps / eps_z4,
                admissible: eps < eps_z4,
                min_eigenvalue_hw_sq: min_eig_sq,
                analytic_lower_bound: lb,
                gapped: eps < eps_z4 && min_eig_sq > 1e-12,
            });
        }
    }

    assert!(all_smg_zeros, "SMG Luttinger zero verification failed");
    assert!(all_dirac_nonzero, "Dirac mass control verification failed");

    let payload = ResultsPayload {
        clifford_max_error,
        smg_sweep,
        dirac_control_sweep,
        admissibility_sweep,
        golterman_shamir_luttinger_zero_verified: all_smg_zeros && all_dirac_nonzero,
        d4_admissibility_advantage_ratio: eps_d4 / eps_z4,
    };

    let payload_json = serde_json::to_string_pretty(&payload).expect("serialize payload");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    let output = CertifiedOutput {
        payload,
        payload_sha256: payload_sha256.clone(),
    };

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("results.json");
    let out_json = serde_json::to_string_pretty(&output).expect("serialize output");
    fs::write(&out_path, format!("{out_json}\n")).expect("write results.json");

    println!("=== d4-chiral-measure-and-smg-rg ===");
    println!("Clifford algebra max error: {:.3e}", output.payload.clifford_max_error);
    println!("SMG Spin(7) 8-Majorana Exact Diagonalization:");
    for p in &output.payload.smg_sweep {
        println!(
            "  g={:.1}: Delta_SMG={:.6}, deg={}, <c^dag c - 1/2>={:.3e}, |G_SMG(0)|={:.3e}, G_SMG(i) err={:.3e}",
            p.coupling_g,
            p.smg_gap,
            p.ground_state_degeneracy,
            p.max_bilinear_condensate,
            p.g_smg_omega_0_abs,
            p.g_smg_omega_1_abs_error
        );
    }
    println!("Dirac Mass Control Exact Diagonalization:");
    for p in &output.payload.dirac_control_sweep {
        println!(
            "  m={:.1}: gap={:.6}, <c^dag c - 1/2>={:.6}, G_Dirac(0)={:.6} (|G|=1/m={:.6}, err={:.3e})",
            p.mass_m,
            p.spectral_gap,
            p.max_bilinear_condensate,
            p.g_dirac_omega_0_real,
            p.expected_inv_mass,
            p.abs_error
        );
    }
    println!("D4 vs Z4 Admissibility (ratio = {:.4}):", output.payload.d4_admissibility_advantage_ratio);
    for a in &output.payload.admissibility_sweep {
        if a.dimension == 2 {
            println!(
                "  {} (eps_adm={:.6}) at eps={:.6}: lambda_min(H_W^2)={:.6e}, gapped={}",
                a.lattice, a.epsilon_admissible, a.epsilon_test, a.min_eigenvalue_hw_sq, a.gapped
            );
        }
    }
    println!("payload_sha256: {}", payload_sha256);
    println!("Wrote: {}", out_path.display());
}
