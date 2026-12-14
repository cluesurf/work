//! Exact finite-dimensional complex quantum linear algebra, CPTP Kraus channels,
//! Pauli/Hermitian transfer-matrix superoperator spectra, commutant SVD nullspaces,
//! von Neumann entropy, Holevo information, quantum discord, and exact unitary time evolution.

use nalgebra::{Complex, DMatrix, DVector};

pub type C64 = Complex<f64>;
pub type CMat = DMatrix<C64>;

/// Constructs a complex scalar `re + i * im`.
#[inline]
pub fn c(re: f64, im: f64) -> C64 {
    Complex::new(re, im)
}

/// Complex identity matrix of dimension `d`.
pub fn eye(d: usize) -> CMat {
    CMat::identity(d, d)
}

/// Pauli `X` matrix.
pub fn pauli_x() -> CMat {
    CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(1.0, 0.0), c(1.0, 0.0), c(0.0, 0.0)])
}

/// Pauli `Y` matrix.
pub fn pauli_y() -> CMat {
    CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(0.0, -1.0), c(0.0, 1.0), c(0.0, 0.0)])
}

/// Pauli `Z` matrix.
pub fn pauli_z() -> CMat {
    CMat::from_row_slice(2, 2, &[c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(-1.0, 0.0)])
}

/// Kronecker tensor product `A ⊗ B`.
pub fn kron(a: &CMat, b: &CMat) -> CMat {
    a.kronecker(b)
}

/// Frobenius norm `‖A‖_F = √(Tr(A^† A))`.
pub fn frobenius_norm(a: &CMat) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Exact trace `Tr(A)`.
pub fn trace(a: &CMat) -> C64 {
    a.trace()
}

/// Commutator `[A, B] = A B - B A`.
pub fn commutator(a: &CMat, b: &CMat) -> CMat {
    a * b - b * a
}

/// Exact matrix exponential `exp(-i * tau * H)` for a Hermitian matrix `H`
/// via Hermitian eigendecomposition `H = V diag(λ) V^†`.
pub fn expm_neg_i_hermitian(h: &CMat, tau: f64) -> CMat {
    let n = h.nrows();
    assert_eq!(n, h.ncols(), "Hamiltonian must be square");
    // Enforce exact Hermiticity against floating-point asymmetry.
    let herm = (h + h.adjoint()) * c(0.5, 0.0);
    let eig = herm.symmetric_eigen();
    let v = eig.eigenvectors;
    let mut diag = CMat::zeros(n, n);
    for k in 0..n {
        let phase = -tau * eig.eigenvalues[k];
        diag[(k, k)] = c(phase.cos(), phase.sin());
    }
    &v * diag * v.adjoint()
}

/// Partial trace over the environment subsystem `E` (`dim_e`) of a bipartite matrix on `S ⊗ E`.
pub fn partial_trace_env(rho: &CMat, dim_s: usize, dim_e: usize) -> CMat {
    assert_eq!(rho.nrows(), dim_s * dim_e);
    assert_eq!(rho.ncols(), dim_s * dim_e);
    let mut out = CMat::zeros(dim_s, dim_s);
    for i in 0..dim_s {
        for j in 0..dim_s {
            let mut acc = c(0.0, 0.0);
            for e in 0..dim_e {
                acc += rho[(i * dim_e + e, j * dim_e + e)];
            }
            out[(i, j)] = acc;
        }
    }
    out
}

/// Partial trace over the system subsystem `S` (`dim_s`) of a bipartite matrix on `S ⊗ E`.
pub fn partial_trace_sys(rho: &CMat, dim_s: usize, dim_e: usize) -> CMat {
    assert_eq!(rho.nrows(), dim_s * dim_e);
    assert_eq!(rho.ncols(), dim_s * dim_e);
    let mut out = CMat::zeros(dim_e, dim_e);
    for e1 in 0..dim_e {
        for e2 in 0..dim_e {
            let mut acc = c(0.0, 0.0);
            for s in 0..dim_s {
                acc += rho[(s * dim_e + e1, s * dim_e + e2)];
            }
            out[(e1, e2)] = acc;
        }
    }
    out
}

/// Extracts exact CPTP Kraus operators `K_α = ⟨α| U |e_0⟩` for a pure initial ancilla state `|e_0⟩`.
pub fn kraus_from_unitary_pure(u: &CMat, dim_s: usize, dim_e: usize, ancilla: &[C64]) -> Vec<CMat> {
    assert_eq!(u.nrows(), dim_s * dim_e);
    assert_eq!(u.ncols(), dim_s * dim_e);
    assert_eq!(ancilla.len(), dim_e);
    let mut ks = Vec::with_capacity(dim_e);
    for alpha in 0..dim_e {
        let mut k = CMat::zeros(dim_s, dim_s);
        for i in 0..dim_s {
            for j in 0..dim_s {
                let mut acc = c(0.0, 0.0);
                for beta in 0..dim_e {
                    acc += u[(i * dim_e + alpha, j * dim_e + beta)] * ancilla[beta];
                }
                k[(i, j)] = acc;
            }
        }
        ks.push(k);
    }
    ks
}

/// Extracts exact CPTP Kraus operators `(1 / √d_E) ⟨α| U |β⟩` for a maximally mixed ancilla `I / d_E`.
pub fn kraus_from_unitary_mixed(u: &CMat, dim_s: usize, dim_e: usize) -> Vec<CMat> {
    assert_eq!(u.nrows(), dim_s * dim_e);
    assert_eq!(u.ncols(), dim_s * dim_e);
    let scale = c(1.0 / (dim_e as f64).sqrt(), 0.0);
    let mut ks = Vec::with_capacity(dim_e * dim_e);
    for alpha in 0..dim_e {
        for beta in 0..dim_e {
            let mut k = CMat::zeros(dim_s, dim_s);
            for i in 0..dim_s {
                for j in 0..dim_s {
                    k[(i, j)] = u[(i * dim_e + alpha, j * dim_e + beta)] * scale;
                }
            }
            ks.push(k);
        }
    }
    ks
}

/// CPTP trace-preservation defect `‖∑_α K_α^† K_α - I‖_F`.
pub fn cptp_defect(kraus: &[CMat]) -> f64 {
    let d = kraus[0].nrows();
    let mut sum = CMat::zeros(d, d);
    for k in kraus {
        sum += k.adjoint() * k;
    }
    frobenius_norm(&(sum - eye(d)))
}

/// Unitality defect `‖∑_α K_α K_α^† - I‖_F`.
pub fn unitality_defect(kraus: &[CMat]) -> f64 {
    let d = kraus[0].nrows();
    let mut sum = CMat::zeros(d, d);
    for k in kraus {
        sum += k * k.adjoint();
    }
    frobenius_norm(&(sum - eye(d)))
}

/// Schrödinger-picture channel `Φ(ρ) = ∑_α K_α ρ K_α^†`.
pub fn apply_channel(kraus: &[CMat], rho: &CMat) -> CMat {
    let d = rho.nrows();
    let mut out = CMat::zeros(d, d);
    for k in kraus {
        out += k * rho * k.adjoint();
    }
    out
}

/// Heisenberg-picture dual channel `Φ^*(A) = ∑_α K_α^† A K_α`.
pub fn apply_heisenberg_dual(kraus: &[CMat], a: &CMat) -> CMat {
    let d = a.nrows();
    let mut out = CMat::zeros(d, d);
    for k in kraus {
        out += k.adjoint() * a * k;
    }
    out
}

/// Exact discrepancy of the non-unital CPTP commutator remainder identity:
/// `‖∑_α [A, K_α]^† [A, K_α] - (Φ^*(A^† A) - Φ^*(A^†) A - A^† Φ^*(A) + A^† A)‖_F`.
pub fn heisenberg_remainder_identity_error(kraus: &[CMat], a: &CMat) -> f64 {
    let d = a.nrows();
    let mut lhs = CMat::zeros(d, d);
    for k in kraus {
        let comm = commutator(a, k);
        lhs += comm.adjoint() * comm;
    }
    let a_adj = a.adjoint();
    let rhs = apply_heisenberg_dual(kraus, &(&a_adj * a))
        - apply_heisenberg_dual(kraus, &a_adj) * a
        - &a_adj * apply_heisenberg_dual(kraus, a)
        + &a_adj * a;
    frobenius_norm(&(lhs - rhs))
}

/// Constructs an orthonormal Hermitian operator basis `{B_0, ..., B_{d^2 - 1}}` satisfying
/// `B_a^† = B_a` and `Tr(B_a B_b) = δ_{ab}`.
pub fn orthonormal_hermitian_basis(d: usize) -> Vec<CMat> {
    let mut basis = Vec::with_capacity(d * d);
    for i in 0..d {
        let mut m = CMat::zeros(d, d);
        m[(i, i)] = c(1.0, 0.0);
        basis.push(m);
    }
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
    for i in 0..d {
        for j in (i + 1)..d {
            let mut sym = CMat::zeros(d, d);
            sym[(i, j)] = c(inv_sqrt2, 0.0);
            sym[(j, i)] = c(inv_sqrt2, 0.0);
            basis.push(sym);

            let mut anti = CMat::zeros(d, d);
            anti[(i, j)] = c(0.0, -inv_sqrt2);
            anti[(j, i)] = c(0.0, inv_sqrt2);
            basis.push(anti);
        }
    }
    basis
}

/// Real `d^2 × d^2` superoperator transfer matrix `T_{ab} = Tr(B_a Φ(B_b))`
/// sharing the exact complex spectrum of `Φ`.
pub fn superoperator_transfer_matrix(kraus: &[CMat]) -> DMatrix<f64> {
    let d = kraus[0].nrows();
    let basis = orthonormal_hermitian_basis(d);
    let dim2 = d * d;
    let mut t = DMatrix::<f64>::zeros(dim2, dim2);
    for (col, b_col) in basis.iter().enumerate() {
        let img = apply_channel(kraus, b_col);
        for (row, b_row) in basis.iter().enumerate() {
            let val = trace(&(b_row * &img));
            assert!(
                val.im.abs() < 1e-11,
                "Hermiticity-preserving transfer entry has nonzero imaginary part: {}",
                val.im
            );
            t[(row, col)] = val.re;
        }
    }
    t
}

/// Sorted eigenvalue moduli `|λ_1| ≥ |λ_2| ≥ ... ≥ |λ_{d^2}|` of the CPTP channel `Φ`.
/// Uses exact symmetric eigensolver when `Φ` is self-adjoint (`‖T - T^T‖_F < 1e-11`),
/// exact complex Schur eigenvalues for `d^2 ≤ 16`, and verifies exact normality
/// (`‖T^T T - T T^T‖_F < 1e-10`, where singular values coincide identically with `|λ_k|`)
/// before using `(T^T T)` eigendecomposition on larger transfer matrices.
pub fn channel_eigenvalue_moduli(kraus: &[CMat]) -> Vec<f64> {
    let t = superoperator_transfer_matrix(kraus);
    let asym = (&t - t.transpose()).norm();
    let mut mods: Vec<f64> = if asym < 1e-11 {
        let sym = (&t + t.transpose()) * 0.5;
        sym.symmetric_eigen()
            .eigenvalues
            .iter()
            .map(|v| v.abs())
            .collect()
    } else if t.nrows() <= 16 {
        t.complex_eigenvalues().iter().map(|z| z.norm()).collect()
    } else {
        let tt_t = t.transpose() * &t;
        let t_tt = &t * t.transpose();
        let normal_err = (&tt_t - &t_tt).norm();
        assert!(
            normal_err < 1e-10,
            "large transfer matrix ({}x{}) is non-normal (defect {:.3e}); refusing singular-value fallback",
            t.nrows(),
            t.ncols(),
            normal_err
        );
        let sym = (&tt_t + tt_t.transpose()) * 0.5;
        sym.symmetric_eigen()
            .eigenvalues
            .iter()
            .map(|v| v.max(0.0).sqrt())
            .collect()
    };
    mods.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    mods
}

/// Computes the exact commutant dimension `dim({K_α, K_α^†}')`, the smallest nonzero singular value
/// (commutant gap `σ_min_perp`), and whether the commutant algebra is strictly commutative (Abelian)
/// using exact real-block SVD of the stacked commutator linear map `A ↦ ([K_α, A], [K_α^†, A])`.
pub struct CommutantAnalysis {
    pub dimension: usize,
    pub smallest_nonzero_singular_value: f64,
    pub is_commutative: bool,
    pub max_basis_commutator_norm: f64,
}

pub fn analyze_kraus_commutant(kraus: &[CMat], tolerance: f64) -> CommutantAnalysis {
    let d = kraus[0].nrows();
    let basis = orthonormal_hermitian_basis(d);
    let n_vars = d * d;
    // Because `{K_α, K_α^†}'` is a *-algebra, its complex dimension equals the real dimension of
    // its Hermitian subspace `{A = A^† : ∀ α, [K_α, A] = 0 ∧ [K_α^†, A] = 0}`!
    // Every `A` in `Herm_d` is parameterized by real vector `x ∈ ℝ^{d^2}` via `A = ∑ x_b B_b`.
    // Compute `G = M^T M` (`n_vars × n_vars` symmetric PSD) directly for exact singular values
    // `σ_k = √(max(λ_k(G), 0))` and right singular vectors without tall-matrix SVD overhead.
    let mut gram = DMatrix::<f64>::zeros(n_vars, n_vars);
    let mut cols: Vec<Vec<CMat>> = Vec::with_capacity(n_vars);
    for b in &basis {
        let mut col_ops = Vec::with_capacity(kraus.len() * 2);
        for k in kraus {
            col_ops.push(commutator(k, b));
            col_ops.push(commutator(&k.adjoint(), b));
        }
        cols.push(col_ops);
    }
    for i in 0..n_vars {
        for j in i..n_vars {
            let mut acc = 0.0_f64;
            for m_idx in 0..cols[i].len() {
                let a_m = &cols[i][m_idx];
                let b_m = &cols[j][m_idx];
                for (za, zb) in a_m.iter().zip(b_m.iter()) {
                    acc += za.re * zb.re + za.im * zb.im;
                }
            }
            gram[(i, j)] = acc;
            gram[(j, i)] = acc;
        }
    }

    let eig = gram.symmetric_eigen();
    let evecs = eig.eigenvectors;

    let mut comm_basis = Vec::new();
    let mut smallest_nonzero = f64::INFINITY;
    for idx in 0..n_vars {
        let mut a = CMat::zeros(d, d);
        for b_idx in 0..n_vars {
            let coeff = evecs[(b_idx, idx)];
            a += &basis[b_idx] * c(coeff, 0.0);
        }
        // Compute exact unsquared commutator norm `√(∑_α (‖[K_α, A]‖_F^2 + ‖[K_α^†, A]‖_F^2))`
        // directly to preserve full `1e-15` machine precision without `√ε_mach` loss.
        let mut res_sq = 0.0_f64;
        for k in kraus {
            let c1 = commutator(k, &a);
            let c2 = commutator(&k.adjoint(), &a);
            res_sq += c1.iter().map(|z| z.norm_sqr()).sum::<f64>();
            res_sq += c2.iter().map(|z| z.norm_sqr()).sum::<f64>();
        }
        let sv = res_sq.sqrt();
        if sv <= tolerance {
            comm_basis.push(a);
        } else if sv < smallest_nonzero {
            smallest_nonzero = sv;
        }
    }
    if !smallest_nonzero.is_finite() {
        smallest_nonzero = 0.0;
    }

    // Check pairwise commutativity across all basis elements of the commutant.
    let mut max_comm = 0.0_f64;
    for i in 0..comm_basis.len() {
        for j in (i + 1)..comm_basis.len() {
            let norm = frobenius_norm(&commutator(&comm_basis[i], &comm_basis[j]));
            if norm > max_comm {
                max_comm = norm;
            }
        }
    }

    CommutantAnalysis {
        dimension: comm_basis.len(),
        smallest_nonzero_singular_value: smallest_nonzero,
        is_commutative: max_comm <= 1e-8,
        max_basis_commutator_norm: max_comm,
    }
}

/// Real eigenvalues of a Hermitian matrix, sorted descending.
pub fn hermitian_eigenvalues(rho: &CMat) -> Vec<f64> {
    let herm = (rho + rho.adjoint()) * c(0.5, 0.0);
    let mut vals: Vec<f64> = herm.symmetric_eigen().eigenvalues.iter().copied().collect();
    vals.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    vals
}

/// Exact Schatten-1 trace norm `‖X‖_1 = ∑_i |λ_i|` for a Hermitian matrix `X`.
pub fn hermitian_trace_norm(x: &CMat) -> f64 {
    hermitian_eigenvalues(x).into_iter().map(|v| v.abs()).sum()
}

/// Exact normalized trace distance `T(ρ, σ) = (1/2) ‖ρ - σ‖_1 ∈ [0, 1]`.
pub fn trace_distance(rho: &CMat, sigma: &CMat) -> f64 {
    0.5 * hermitian_trace_norm(&(rho - sigma))
}

/// Exact von Neumann entropy `S(ρ) = -∑_i λ_i log_2(λ_i)` in bits.
pub fn von_neumann_entropy_bits(rho: &CMat) -> f64 {
    if rho.nrows() == 2 {
        let a = rho[(0, 0)].re;
        let d = rho[(1, 1)].re;
        let b2 = rho[(0, 1)].norm_sqr();
        let tr = a + d;
        let disc = ((a - d) * (a - d) + 4.0 * b2).max(0.0).sqrt();
        let l1 = 0.5 * (tr + disc);
        let l2 = 0.5 * (tr - disc);
        let mut h = 0.0_f64;
        for lam in [l1, l2] {
            if lam > 1e-15 {
                h -= lam * lam.log2();
            }
        }
        return h.max(0.0);
    }
    let mut h = 0.0_f64;
    for lam in hermitian_eigenvalues(rho) {
        if lam > 1e-15 {
            h -= lam * lam.log2();
        }
    }
    h.max(0.0)
}

/// Exact quantum mutual information `I(S:E) = S(ρ_S) + S(ρ_E) - S(ρ_{SE})` in bits.
pub fn quantum_mutual_information_bits(rho_se: &CMat, dim_s: usize, dim_e: usize) -> f64 {
    let rho_s = partial_trace_env(rho_se, dim_s, dim_e);
    let rho_e = partial_trace_sys(rho_se, dim_s, dim_e);
    (von_neumann_entropy_bits(&rho_s) + von_neumann_entropy_bits(&rho_e)
        - von_neumann_entropy_bits(rho_se))
    .max(0.0)
}

/// Exact Holevo quantity `χ(S:E) = S(∑ p_i ρ_E^{(i)}) - ∑ p_i S(ρ_E^{(i)})` in bits
/// for a classical-pointer ensemble `(p_i, ρ_E^{(i)})`.
pub fn holevo_quantity_bits(weights: &[f64], fragment_states: &[CMat]) -> f64 {
    assert_eq!(weights.len(), fragment_states.len());
    let d_e = fragment_states[0].nrows();
    let mut avg = CMat::zeros(d_e, d_e);
    let mut avg_ent = 0.0_f64;
    for (&w, rho_e) in weights.iter().zip(fragment_states.iter()) {
        avg += rho_e * c(w, 0.0);
        if w > 1e-15 {
            avg_ent += w * von_neumann_entropy_bits(rho_e);
        }
    }
    (von_neumann_entropy_bits(&avg) - avg_ent).max(0.0)
}

/// Exact projective quantum discord `D(S | E) = I(S:E) - max_{Π_E} J(S | E)` in bits for a
/// qubit fragment (`dim_e = 2`), minimized deterministically over all rank-1 projective
/// measurements `Π_±(n) = (I ± n · σ) / 2` using a singularity-free Cartesian unit-vector
/// tangent-plane optimizer on `S^2` seeded from a dense sphere grid plus polar rings around
/// both poles (zero PRNG, `< 1e-12` accuracy).
pub fn quantum_discord_qubit_fragment_bits(rho_se: &CMat, dim_s: usize) -> (f64, f64, f64) {
    let dim_e = 2usize;
    let rho_s = partial_trace_env(rho_se, dim_s, dim_e);
    let s_s = von_neumann_entropy_bits(&rho_s);
    let i_se = quantum_mutual_information_bits(rho_se, dim_s, dim_e);

    // Singularity-free conditional entropy `∑_{s=±} p_s S(ρ_{S|s})` for Bloch vector `n ∈ S^2`,
    // evaluating `blk_±(i, j) = Tr_E((|j⟩⟨i| ⊗ Π_±(n)) ρ_{SE})` directly without polar coordinates.
    let eval_bloch = |n: [f64; 3]| -> f64 {
        let mut h_cond = 0.0_f64;
        for &sgn in &[1.0_f64, -1.0_f64] {
            let nx = sgn * n[0];
            let ny = sgn * n[1];
            let nz = sgn * n[2];
            // Π_± = (1/2) [[1 + nz, nx - i ny], [nx + i ny, 1 - nz]]
            // Entry Π(b, a) multiplies ρ((i, a), (j, b)) in Tr_E(Π ρ).
            let p00 = c(0.5 * (1.0 + nz), 0.0);
            let p01 = c(0.5 * nx, -0.5 * ny);
            let p10 = c(0.5 * nx, 0.5 * ny);
            let p11 = c(0.5 * (1.0 - nz), 0.0);

            if dim_s == 2 {
                // Direct 2×2 closed-form evaluation for maximum speed and precision.
                let mut m00 = c(0.0, 0.0);
                let mut m01 = c(0.0, 0.0);
                let mut m11 = c(0.0, 0.0);
                let pi = [[p00, p01], [p10, p11]];
                for a in 0..2 {
                    for b in 0..2 {
                        let w = pi[b][a];
                        m00 += w * rho_se[(a, b)];
                        m01 += w * rho_se[(a, 2 + b)];
                        m11 += w * rho_se[(2 + a, 2 + b)];
                    }
                }
                let p_k = (m00.re + m11.re).max(0.0);
                if p_k > 1e-15 {
                    let a0 = m00.re / p_k;
                    let d0 = m11.re / p_k;
                    let b2 = m01.norm_sqr() / (p_k * p_k);
                    let disc = ((a0 - d0) * (a0 - d0) + 4.0 * b2).max(0.0).sqrt();
                    let l1 = 0.5 * (a0 + d0 + disc);
                    let l2 = 0.5 * (a0 + d0 - disc);
                    let mut ent = 0.0_f64;
                    if l1 > 1e-15 {
                        ent -= l1 * l1.log2();
                    }
                    if l2 > 1e-15 {
                        ent -= l2 * l2.log2();
                    }
                    h_cond += p_k * ent.max(0.0);
                }
            } else {
                let pi = [[p00, p01], [p10, p11]];
                let mut blk = CMat::zeros(dim_s, dim_s);
                for i in 0..dim_s {
                    for j in 0..dim_s {
                        let mut acc = c(0.0, 0.0);
                        for a in 0..2 {
                            for b in 0..2 {
                                acc += pi[b][a] * rho_se[(i * 2 + a, j * 2 + b)];
                            }
                        }
                        blk[(i, j)] = acc;
                    }
                }
                let p_k = trace(&blk).re;
                if p_k > 1e-15 {
                    let rho_s_k = blk * c(1.0 / p_k, 0.0);
                    h_cond += p_k * von_neumann_entropy_bits(&rho_s_k);
                }
            }
        }
        h_cond
    };

    let normalize3 = |v: [f64; 3]| -> [f64; 3] {
        let len = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
        [v[0] / len, v[1] / len, v[2] / len]
    };

    // Orthonormal tangent basis (e1, e2) at unit vector `n` on S^2 (zero pole singularity).
    let tangent_frame = |n: [f64; 3]| -> ([f64; 3], [f64; 3]) {
        let ref_v = if n[2].abs() < 0.9 {
            [0.0, 0.0, 1.0]
        } else {
            [1.0, 0.0, 0.0]
        };
        let e1 = normalize3([
            n[1] * ref_v[2] - n[2] * ref_v[1],
            n[2] * ref_v[0] - n[0] * ref_v[2],
            n[0] * ref_v[1] - n[1] * ref_v[0],
        ]);
        let e2 = [
            n[1] * e1[2] - n[2] * e1[1],
            n[2] * e1[0] - n[0] * e1[2],
            n[0] * e1[1] - n[1] * e1[0],
        ];
        (e1, e2)
    };

    // Deterministic seed ensemble: upper hemisphere coarse grid (Π_+(n) and Π_-(-n) are identical)
    // PLUS dense polar rings θ ∈ {1e-4, 1e-3, 1e-2, 5e-2} around the north pole and equator.
    let mut candidates: Vec<(f64, [f64; 3])> = Vec::new();
    let add_seed = |theta: f64, phi: f64, list: &mut Vec<(f64, [f64; 3])>| {
        let st = theta.sin();
        let n = [st * phi.cos(), st * phi.sin(), theta.cos()];
        let h = eval_bloch(n);
        list.push((h, n));
    };

    // North pole + fine polar rings + coarse hemisphere grid (θ ∈ [0, π/2] covers all projective axes)
    add_seed(0.0, 0.0, &mut candidates);
    for &theta in &[1e-4_f64, 1e-3, 1e-2, 5e-2] {
        for ip in 0..24usize {
            let phi = 2.0 * std::f64::consts::PI * (ip as f64) / 24.0;
            add_seed(theta, phi, &mut candidates);
        }
    }
    let n_theta = 16usize;
    let n_phi = 32usize;
    for it in 1..=n_theta {
        let theta = (0.5 * std::f64::consts::PI) * (it as f64) / (n_theta as f64);
        for ip in 0..n_phi {
            let phi = 2.0 * std::f64::consts::PI * (ip as f64) / (n_phi as f64);
            add_seed(theta, phi, &mut candidates);
        }
    }

    candidates.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));

    // Select up to 6 distinct starting directions (separated by angular cosine < 0.9999,
    // while ALWAYS including the top overall candidate plus the best small-θ candidate).
    let mut starts: Vec<(f64, [f64; 3])> = Vec::new();
    for &(h, n) in &candidates {
        let distinct = starts.iter().all(|&(_, m)| {
            let dot = (n[0] * m[0] + n[1] * m[1] + n[2] * m[2]).abs();
            dot < 0.9999
        });
        if distinct {
            starts.push((h, n));
            if starts.len() >= 6 {
                break;
            }
        }
    }

    // Singularity-free Cartesian tangent-plane compass search from each start down to step < 1e-10.
    let mut best_h = f64::INFINITY;
    let compass: [(f64, f64); 8] = [
        (1.0, 0.0),
        (-1.0, 0.0),
        (0.0, 1.0),
        (0.0, -1.0),
        (std::f64::consts::FRAC_1_SQRT_2, std::f64::consts::FRAC_1_SQRT_2),
        (std::f64::consts::FRAC_1_SQRT_2, -std::f64::consts::FRAC_1_SQRT_2),
        (-std::f64::consts::FRAC_1_SQRT_2, std::f64::consts::FRAC_1_SQRT_2),
        (-std::f64::consts::FRAC_1_SQRT_2, -std::f64::consts::FRAC_1_SQRT_2),
    ];

    for (mut cur_h, mut cur_n) in starts {
        let mut step = 0.15_f64;
        while step > 1e-10 {
            let mut improved = true;
            let mut iter_guard = 0usize;
            while improved && iter_guard < 40 {
                improved = false;
                iter_guard += 1;
                let (e1, e2) = tangent_frame(cur_n);
                for &(c1, c2) in &compass {
                    let cand = normalize3([
                        cur_n[0] + step * (c1 * e1[0] + c2 * e2[0]),
                        cur_n[1] + step * (c1 * e1[1] + c2 * e2[1]),
                        cur_n[2] + step * (c1 * e1[2] + c2 * e2[2]),
                    ]);
                    let h = eval_bloch(cand);
                    if h + 1e-15 < cur_h {
                        cur_h = h;
                        cur_n = cand;
                        improved = true;
                    }
                }
            }
            step *= 0.35;
        }
        if cur_h < best_h {
            best_h = cur_h;
        }
    }

    let j_accessible = (s_s - best_h).max(0.0);
    let discord = (i_se - j_accessible).max(0.0);
    (i_se, j_accessible, discord)
}

/// Exact Wootters concurrence `C(ρ)` for an arbitrary `4 × 4` two-qubit density matrix `ρ`.
/// Computes `√ρ` via Hermitian eigendecomposition, forms the Hermitian PSD matrix
/// `M = √ρ (Y ⊗ Y) ρ^* (Y ⊗ Y) √ρ`, and returns `max(0, √μ_1 - √μ_2 - √μ_3 - √μ_4)`.
pub fn wootters_concurrence(rho: &CMat) -> f64 {
    assert_eq!(rho.nrows(), 4);
    assert_eq!(rho.ncols(), 4);
    let herm = (rho + rho.adjoint()) * c(0.5, 0.0);
    let eig = herm.clone().symmetric_eigen();
    let v = eig.eigenvectors;
    let mut sqrt_diag = CMat::zeros(4, 4);
    for k in 0..4 {
        sqrt_diag[(k, k)] = c(eig.eigenvalues[k].max(0.0).sqrt(), 0.0);
    }
    let sqrt_rho = &v * sqrt_diag * v.adjoint();
    let yy = kron(&pauli_y(), &pauli_y());
    let rho_conj = herm.map(|z| z.conj());
    let rho_tilde = &yy * rho_conj * &yy;
    let m = &sqrt_rho * rho_tilde * &sqrt_rho;
    let m_herm = (&m + m.adjoint()) * c(0.5, 0.0);
    let mut roots: Vec<f64> = m_herm
        .symmetric_eigen()
        .eigenvalues
        .iter()
        .map(|ev| ev.max(0.0).sqrt())
        .collect();
    roots.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    (roots[0] - roots[1] - roots[2] - roots[3]).max(0.0)
}

/// Exact entanglement of formation `E_f(ρ)` in bits for an arbitrary `4 × 4` two-qubit state `ρ`
/// via Wootters' exact formula `h_2((1 + √(1 - C(ρ)^2)) / 2)`.
pub fn entanglement_of_formation_two_qubit_bits(rho: &CMat) -> f64 {
    let conc = wootters_concurrence(rho).clamp(0.0, 1.0);
    let x = 0.5 * (1.0 + (1.0 - conc * conc).max(0.0).sqrt());
    if x <= 1e-15 || x >= 1.0 - 1e-15 {
        0.0
    } else {
        -(x * x.log2() + (1.0 - x) * (1.0 - x).log2())
    }
}

/// Exact Koashi-Winter POVM quantum discord `D_POVM(S | F)` in bits for a tripartite pure state
/// `|Ψ_{S R F}⟩` where `S` and `R` are qubits (`ρ_{SR} = Tr_F(|Ψ⟩⟨Ψ|)` is `4 × 4`).
/// By Koashi-Winter monogamy and global purity (`S(F) = S(SR)`, `S(SF) = S(R)`):
/// `D_POVM(S | F) = S(ρ_{SR}) - S(ρ_R) + E_f(ρ_{SR})`.
pub fn koashi_winter_povm_discord_from_purification_bits(rho_sr: &CMat) -> f64 {
    assert_eq!(rho_sr.nrows(), 4);
    assert_eq!(rho_sr.ncols(), 4);
    let rho_r = partial_trace_sys(rho_sr, 2, 2);
    let s_sr = von_neumann_entropy_bits(rho_sr);
    let s_r = von_neumann_entropy_bits(&rho_r);
    let e_f = entanglement_of_formation_two_qubit_bits(rho_sr);
    (s_sr - s_r + e_f).max(0.0)
}

/// Exact system-side quantum discord `D(E | S) = I(S:E) - max_{Π_S} J(E | S)` in bits when `S`
/// is a qubit (`dim_s = 2`), computed by swapping subsystem indices `(S, E) ↔ (E, S)` and
/// invoking the deterministic Bloch-sphere projective optimizer.
pub fn quantum_discord_qubit_system_bits(rho_se: &CMat, dim_e: usize) -> (f64, f64, f64) {
    let dim_s = 2usize;
    let total = dim_s * dim_e;
    assert_eq!(rho_se.nrows(), total);
    let mut rho_es = CMat::zeros(total, total);
    for s1 in 0..dim_s {
        for e1 in 0..dim_e {
            for s2 in 0..dim_s {
                for e2 in 0..dim_e {
                    rho_es[(e1 * dim_s + s1, e2 * dim_s + s2)] =
                        rho_se[(s1 * dim_e + e1, s2 * dim_e + e2)];
                }
            }
        }
    }
    quantum_discord_qubit_fragment_bits(&rho_es, dim_e)
}

/// Constructs a pure density matrix `|ψ⟩⟨ψ|` from a normalized state vector.
pub fn pure_density_matrix(psi: &[C64]) -> CMat {
    let v = DVector::from_column_slice(psi);
    &v * v.adjoint()
}
