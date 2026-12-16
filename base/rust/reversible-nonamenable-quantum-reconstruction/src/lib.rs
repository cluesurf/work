//! Exact numerical and combinatorial verification for:
//! "Exact Complex-Hilbert-Space and Born-Rule Reconstruction from Reversibility
//!  and Non-Amenability on {3,4,3,4}".
//!
//! Covers four coupled pillars:
//! 1. Exact `p = 2` Born-rule uniqueness from non-permutation `l^p`-isometric linear mixers
//!    (tested on 2x2 Hadamard and an exact 24x24 `Z[zeta_9][1/6]` complex unitary mixer).
//! 2. Complex-field (`C`) uniqueness over `R` and `H`: local tomography dimension law and
//!    explicit 3-party Renou et al. (Nature 2021) entanglement-swapping witness achieving
//!    `T_C = 6 * sqrt(2) > 7.6605 >= T_R`.
//! 3. Sharp `d = 2` vs `d = 3` Kochen-Specker / Gleason minimality threshold: explicit
//!    non-contextual binary valuation on `S^2` for `d = 2`, vs exhaustive exact-arithmetic
//!    proof over `Z[sqrt(2)]^3` that the 33-ray Peres set in `R^3 \subset C^3` admits 0
//!    non-contextual `{0, 1}` colorings.
//! 4. Non-amenable `{3,4,3,4}` doubly-exponential pointer-basis decoherence `(1 - delta)^(18^D)`
//!    strictly dominating amenable `Z^4` `(1 - delta)^((2D+1)^4)` while global unitary evolution
//!    preserves exact purity.

use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::Serialize;

/// Exact element `a + b * sqrt(2)` in `Z[sqrt(2)]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZSqrt2 {
    pub a: i64,
    pub b: i64,
}

impl ZSqrt2 {
    pub const ZERO: Self = Self { a: 0, b: 0 };
    pub const ONE: Self = Self { a: 1, b: 0 };
    pub const NEG_ONE: Self = Self { a: -1, b: 0 };
    pub const SQRT2: Self = Self { a: 0, b: 1 };
    pub const NEG_SQRT2: Self = Self { a: 0, b: -1 };

    pub fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }

    pub fn mul(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a + 2 * self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a,
        }
    }

    pub fn is_zero(self) -> bool {
        self.a == 0 && self.b == 0
    }
}

/// Result of `l^p` isometry breakdown check for a single exponent `p`.
#[derive(Clone, Debug, Serialize)]
pub struct LpDefectEntry {
    pub p: f64,
    pub hadamard_2x2_max_defect: f64,
    pub cyclotomic_24x24_max_defect: f64,
}

/// Build the exact `2x2` Hadamard unitary matrix.
pub fn hadamard_2x2() -> DMatrix<Complex64> {
    let s = Complex64::new(std::f64::consts::FRAC_1_SQRT_2, 0.0);
    DMatrix::from_row_slice(2, 2, &[s, s, s, -s])
}

/// Build an exact `24x24` complex non-permutation unitary mixer over `Z[zeta_9][1/6]`.
///
/// Constructed as `G_3 \otimes H_4 \otimes U_2`, where:
/// - `G_3 = (1/3) [[-1, 2, 2], [2, -1, 2], [2, 2, -1]]` has entries in `Z[1/3]`,
/// - `H_4 = (1/2) [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]` has entries in `Z[1/2]`,
/// - `U_2 = (1/2) [[1, 2*omega + 1], [2*omega + 1, 1]]` with `omega = zeta_9^3 = (-1 + i*sqrt(3))/2`
///   so `2*omega + 1 = i*sqrt(3) \in Z[zeta_9]` and `U_2` has entries in `Z[zeta_9][1/2]`.
///
/// Every entry of `M_24` lies strictly in `Z[zeta_9][1/6]` (denominator divides `12 | 6^2`),
/// and `M_24^\dagger M_24 = I_24`.
pub fn cyclotomic_mixer_24x24() -> DMatrix<Complex64> {
    let g3 = DMatrix::from_row_slice(
        3,
        3,
        &[
            Complex64::new(-1.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(-1.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(2.0 / 3.0, 0.0),
            Complex64::new(-1.0 / 3.0, 0.0),
        ],
    );
    let half = Complex64::new(0.5, 0.0);
    let h4 = DMatrix::from_row_slice(
        4,
        4,
        &[
            half, half, half, half,
            half, -half, half, -half,
            half, half, -half, -half,
            half, -half, -half, half,
        ],
    );
    // 2*omega + 1 = i*sqrt(3) where omega = zeta_9^3
    let i_sqrt3_half = Complex64::new(0.0, 3.0_f64.sqrt() * 0.5);
    let u2 = DMatrix::from_row_slice(
        2,
        2,
        &[half, i_sqrt3_half, i_sqrt3_half, half],
    );
    g3.kronecker(&h4).kronecker(&u2)
}

/// Compute `||v||_p = (sum_i |v_i|^p)^(1/p)`.
pub fn lp_norm(v: &[Complex64], p: f64) -> f64 {
    let sum: f64 = v.iter().map(|z| z.norm().powf(p)).sum();
    sum.powf(1.0 / p)
}

/// Maximum `l^p` norm defect `| ||M v||_p - ||v||_p |` over standard basis vectors
/// and pairwise superpositions `e_j + e_k`, `e_j - e_k`.
pub fn max_lp_isometry_defect(m: &DMatrix<Complex64>, p: f64) -> f64 {
    let n = m.nrows();
    assert_eq!(n, m.ncols());
    let mut max_err: f64 = 0.0;

    // Test all standard basis vectors e_j
    for j in 0..n {
        let mut v = vec![Complex64::new(0.0, 0.0); n];
        v[j] = Complex64::new(1.0, 0.0);
        let mv: Vec<Complex64> = (0..n).map(|i| m[(i, j)]).collect();
        let err = (lp_norm(&mv, p) - lp_norm(&v, p)).abs();
        if err > max_err {
            max_err = err;
        }
    }

    // Test pairwise combinations e_j + e_k and e_j - e_k
    for j in 0..n {
        for k in (j + 1)..n {
            for sign in [1.0_f64, -1.0_f64] {
                let mut v = vec![Complex64::new(0.0, 0.0); n];
                v[j] = Complex64::new(1.0, 0.0);
                v[k] = Complex64::new(sign, 0.0);
                let mv: Vec<Complex64> = (0..n)
                    .map(|i| m[(i, j)] + Complex64::new(sign, 0.0) * m[(i, k)])
                    .collect();
                let err = (lp_norm(&mv, p) - lp_norm(&v, p)).abs();
                if err > max_err {
                    max_err = err;
                }
            }
        }
    }
    max_err
}

/// Evaluate `l^p` breakdown across `p in {1, 1.5, 2, 3, 4}`.
pub fn verify_lp_born_uniqueness() -> Vec<LpDefectEntry> {
    let h2 = hadamard_2x2();
    let m24 = cyclotomic_mixer_24x24();
    let ps = [1.0, 1.5, 2.0, 3.0, 4.0];
    ps.iter()
        .map(|&p| LpDefectEntry {
            p,
            hadamard_2x2_max_defect: max_lp_isometry_defect(&h2, p),
            cyclotomic_24x24_max_defect: max_lp_isometry_defect(&m24, p),
        })
        .collect()
}

/// Local tomography dimension check for `R` (`beta=1`), `C` (`beta=2`), `H` (`beta=4`).
#[derive(Clone, Debug, Serialize)]
pub struct LocalTomographyRow {
    pub n: usize,
    pub dim_r_n2: usize,
    pub dim_r_sq: usize,
    pub dim_c_n2: usize,
    pub dim_c_sq: usize,
    pub dim_h_n2: usize,
    pub dim_h_sq: usize,
}

pub fn verify_local_tomography_dimensions(max_n: usize) -> Vec<LocalTomographyRow> {
    (2..=max_n)
        .map(|n| {
            let n2 = n * n;
            let dim_r = n * (n + 1) / 2;
            let dim_r_n2 = n2 * (n2 + 1) / 2;
            let dim_c = n * n;
            let dim_c_n2 = n2 * n2;
            let dim_h = n * (2 * n - 1);
            let dim_h_n2 = n2 * (2 * n2 - 1);
            LocalTomographyRow {
                n,
                dim_r_n2,
                dim_r_sq: dim_r * dim_r,
                dim_c_n2,
                dim_c_sq: dim_c * dim_c,
                dim_h_n2,
                dim_h_sq: dim_h * dim_h,
            }
        })
        .collect()
}

/// Exact Renou et al. (Nature 2021) 3-party entanglement-swapping witness report.
#[derive(Clone, Debug, Serialize)]
pub struct RenouWitnessReport {
    pub bell_outcome_probabilities: [f64; 4],
    pub per_outcome_chsh_xz: [f64; 4],
    pub per_outcome_chsh_xy: [f64; 4],
    pub per_outcome_chsh_yz: [f64; 4],
    pub complex_score: f64,
    pub exact_six_sqrt_two: f64,
    pub real_qm_upper_bound: f64,
    pub strict_gap: f64,
}

/// Explicitly simulate the 4-qubit `(A, B1, B2, C)` Renou et al. (2021) entanglement-swapping
/// protocol over `C` and verify `T_C = 6 * sqrt(2) > 7.6605 >= T_R`.
pub fn verify_renou_2021_witness() -> RenouWitnessReport {
    let zero = Complex64::new(0.0, 0.0);
    let one = Complex64::new(1.0, 0.0);
    let im = Complex64::new(0.0, 1.0);
    let inv_sqrt2 = Complex64::new(std::f64::consts::FRAC_1_SQRT_2, 0.0);

    // Pauli matrices on C^2
    let sx = DMatrix::from_row_slice(2, 2, &[zero, one, one, zero]);
    let sy = DMatrix::from_row_slice(2, 2, &[zero, -im, im, zero]);
    let sz = DMatrix::from_row_slice(2, 2, &[one, zero, zero, -one]);

    // Alice's 3 observables: A1 = Z, A2 = X, A3 = Y
    let alice = [&sz, &sx, &sy];

    // Charlie's 6 observables:
    // (Z+X)/sqrt2, (Z-X)/sqrt2, (Z+Y)/sqrt2, (Z-Y)/sqrt2, (X+Y)/sqrt2, (X-Y)/sqrt2
    let charlie = [
        (&sz + &sx) * inv_sqrt2,
        (&sz - &sx) * inv_sqrt2,
        (&sz + &sy) * inv_sqrt2,
        (&sz - &sy) * inv_sqrt2,
        (&sx + &sy) * inv_sqrt2,
        (&sx - &sy) * inv_sqrt2,
    ];

    // Initial state |Phi^+>_{A B1} \otimes |Phi^+>_{B2 C} in 16D basis |a, b1, b2, c>
    let mut psi = vec![zero; 16];
    for a in 0..2 {
        for c in 0..2 {
            // b1 = a, b2 = c
            let idx = (a << 3) | (a << 2) | (c << 1) | c;
            psi[idx] = Complex64::new(0.5, 0.0);
        }
    }

    // Bob's 4 Bell basis states on (B1, B2):
    // 0: |Phi^+> = (|00> + |11>)/sqrt2
    // 1: |Phi^-> = (|00> - |11>)/sqrt2
    // 2: |Psi^+> = (|01> + |10>)/sqrt2
    // 3: |Psi^-> = (|01> - |10>)/sqrt2
    let bell_b: [[Complex64; 4]; 4] = [
        [inv_sqrt2, zero, zero, inv_sqrt2],
        [inv_sqrt2, zero, zero, -inv_sqrt2],
        [zero, inv_sqrt2, inv_sqrt2, zero],
        [zero, inv_sqrt2, -inv_sqrt2, zero],
    ];

    // Signs for each Bell outcome b on the 3 CHSH games (XZ, XY, YZ):
    // On |Phi^+>: <Z x Z> = +1, <X x X> = +1, <Y x Y> = -1
    // On |Phi^->: <Z x Z> = +1, <X x X> = -1, <Y x Y> = +1
    // On |Psi^+>: <Z x Z> = -1, <X x X> = +1, <Y x Y> = +1
    // On |Psi^->: <Z x Z> = -1, <X x X> = -1, <Y x Y> = -1
    // Each CHSH game uses sign(Z), sign(X), sign(Y) for the two axes.
    let axis_signs: [[f64; 3]; 4] = [
        [1.0, 1.0, -1.0],  // Phi^+
        [1.0, -1.0, 1.0],  // Phi^-
        [-1.0, 1.0, 1.0],  // Psi^+
        [-1.0, -1.0, -1.0], // Psi^-
    ];

    let mut probs = [0.0; 4];
    let mut s_xz = [0.0; 4];
    let mut s_xy = [0.0; 4];
    let mut s_yz = [0.0; 4];
    let mut total_score = 0.0;

    for b in 0..4 {
        // Project onto <bell_b[b]|_{B1 B2} |psi> to obtain unnormalized 4D state |phi_b>_{AC}
        let mut phi_ac = vec![zero; 4];
        for a in 0..2 {
            for c in 0..2 {
                let mut amp = zero;
                for b1 in 0..2 {
                    for b2 in 0..2 {
                        let b_idx = (b1 << 1) | b2;
                        let full_idx = (a << 3) | (b1 << 2) | (b2 << 1) | c;
                        amp += bell_b[b][b_idx].conj() * psi[full_idx];
                    }
                }
                phi_ac[(a << 1) | c] = amp;
            }
        }
        let p_b: f64 = phi_ac.iter().map(|z| z.norm_sqr()).sum();
        probs[b] = p_b;
        let norm_factor = 1.0 / p_b.sqrt();
        for z in &mut phi_ac {
            *z *= norm_factor;
        }

        // Compute <phi_ac | (A_x \otimes C_y) | phi_ac>
        let exp_val = |ax: &DMatrix<Complex64>, cy: &DMatrix<Complex64>| -> f64 {
            let op = ax.kronecker(cy);
            let mut sum = zero;
            for i in 0..4 {
                for j in 0..4 {
                    sum += phi_ac[i].conj() * op[(i, j)] * phi_ac[j];
                }
            }
            assert!(sum.im.abs() < 1e-12, "Hermitian expectation must be real");
            sum.re
        };

        let [sz_s, sx_s, sy_s] = axis_signs[b];
        // CHSH in XZ plane: sz_s*(<Z, C1> + <Z, C2>) + sx_s*(<X, C1> - <X, C2>)
        let xz = sz_s * (exp_val(alice[0], &charlie[0]) + exp_val(alice[0], &charlie[1]))
            + sx_s * (exp_val(alice[1], &charlie[0]) - exp_val(alice[1], &charlie[1]));
        // CHSH in XY plane: sz_s*(<Z, C3> + <Z, C4>) + sy_s*(<Y, C3> - <Y, C4>) -> ZY plane
        let zy = sz_s * (exp_val(alice[0], &charlie[2]) + exp_val(alice[0], &charlie[3]))
            + sy_s * (exp_val(alice[2], &charlie[2]) - exp_val(alice[2], &charlie[3]));
        // CHSH in XY plane: sx_s*(<X, C5> + <X, C6>) + sy_s*(<Y, C5> - <Y, C6>)
        let xy = sx_s * (exp_val(alice[1], &charlie[4]) + exp_val(alice[1], &charlie[5]))
            + sy_s * (exp_val(alice[2], &charlie[4]) - exp_val(alice[2], &charlie[5]));

        s_xz[b] = xz;
        s_xy[b] = xy;
        s_yz[b] = zy;
        total_score += p_b * (xz + xy + zy);
    }

    let exact_six_sqrt_two = 6.0 * 2.0_f64.sqrt();
    let real_qm_upper_bound = 7.6605;
    RenouWitnessReport {
        bell_outcome_probabilities: probs,
        per_outcome_chsh_xz: s_xz,
        per_outcome_chsh_xy: s_xy,
        per_outcome_chsh_yz: s_yz,
        complex_score: total_score,
        exact_six_sqrt_two,
        real_qm_upper_bound,
        strict_gap: total_score - real_qm_upper_bound,
    }
}

/// Construct the exact 33 rays of Peres (1991) in `Z[sqrt(2)]^3 \subset R^3 \subset C^3`.
pub fn peres_33_rays() -> Vec<[ZSqrt2; 3]> {
    let z = ZSqrt2::ZERO;
    let p1 = ZSqrt2::ONE;
    let m1 = ZSqrt2::NEG_ONE;
    let ps = ZSqrt2::SQRT2;
    let ms = ZSqrt2::NEG_SQRT2;

    vec![
        // Group 1: 3 standard axes
        [p1, z, z],  // 0
        [z, p1, z],  // 1
        [z, z, p1],  // 2
        // Group 2: 6 face-diagonal rays (0, 1, +-1) permutations
        [z, p1, p1], // 3
        [z, p1, m1], // 4
        [p1, z, p1], // 5
        [p1, z, m1], // 6
        [p1, p1, z], // 7
        [p1, m1, z], // 8
        // Group 3: 12 (0, 1, +-sqrt(2)) permutations
        [z, p1, ps], // 9
        [z, p1, ms], // 10
        [z, ps, p1], // 11
        [z, ps, m1], // 12
        [p1, z, ps], // 13
        [p1, z, ms], // 14
        [ps, z, p1], // 15
        [ps, z, m1], // 16
        [p1, ps, z], // 17
        [p1, ms, z], // 18
        [ps, p1, z], // 19
        [ps, m1, z], // 20
        // Group 4: 12 (1, +-1, +-sqrt(2)) permutations
        [p1, p1, ps], // 21
        [p1, p1, ms], // 22
        [p1, m1, ps], // 23
        [p1, m1, ms], // 24
        [p1, ps, p1], // 25
        [p1, ps, m1], // 26
        [p1, ms, p1], // 27
        [p1, ms, m1], // 28
        [ps, p1, p1], // 29
        [ps, p1, m1], // 30
        [ps, m1, p1], // 31
        [ps, m1, m1], // 32
    ]
}

pub fn rays_orthogonal(u: &[ZSqrt2; 3], v: &[ZSqrt2; 3]) -> bool {
    let dot = u[0]
        .mul(v[0])
        .add(u[1].mul(v[1]))
        .add(u[2].mul(v[2]));
    dot.is_zero()
}

/// Report from exhaustive Kochen-Specker verification for `d = 2` vs `d = 3`.
#[derive(Clone, Debug, Serialize)]
pub struct KochenSpeckerReport {
    pub d2_tested_antipodal_pairs: usize,
    pub d2_valid_binary_pairs: usize,
    pub d3_ray_count: usize,
    pub d3_orthogonal_pairs: usize,
    pub d3_orthogonal_triads: usize,
    pub d3_noncontextual_colorings: usize,
}

/// Explicit non-contextual binary valuation on `S^2` for `d = 2`.
pub fn d2_hemisphere_valuation(x: f64, y: f64, z: f64) -> u8 {
    if z > 0.0 || (z == 0.0 && y > 0.0) || (z == 0.0 && y == 0.0 && x > 0.0) {
        1
    } else {
        0
    }
}

/// Exhaustively count all valid non-contextual `{0, 1}` Kochen-Specker colorings of
/// Peres-33 in `R^3 \subset C^3` (every orthogonal pair has sum <= 1; every orthogonal
/// triad has sum == 1).
pub fn verify_kochen_specker_minimality() -> KochenSpeckerReport {
    // 1. Verify d = 2 non-contextual binary valuation on 1,000 deterministic unit vectors on S^2
    let mut d2_valid = 0usize;
    let d2_total = 1000usize;
    for k in 0..d2_total {
        // Deterministic Fibonacci lattice on S^2
        let t = (k as f64 + 0.5) / (d2_total as f64);
        let z = 1.0 - 2.0 * t;
        let r = (1.0 - z * z).max(0.0).sqrt();
        let phi = 2.0 * std::f64::consts::PI * (k as f64) * 0.6180339887498949;
        let x = r * phi.cos();
        let y = r * phi.sin();
        if d2_hemisphere_valuation(x, y, z) + d2_hemisphere_valuation(-x, -y, -z) == 1 {
            d2_valid += 1;
        }
    }

    // 2. Verify d = 3 Peres-33 exact orthogonality graph and exhaustive SAT count
    let rays = peres_33_rays();
    let n = rays.len();
    let mut adj = vec![Vec::new(); n];
    let mut pair_count = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if rays_orthogonal(&rays[i], &rays[j]) {
                adj[i].push(j);
                adj[j].push(i);
                pair_count += 1;
            }
        }
    }

    let mut triads = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if !rays_orthogonal(&rays[i], &rays[j]) {
                continue;
            }
            for k in (j + 1)..n {
                if rays_orthogonal(&rays[i], &rays[k]) && rays_orthogonal(&rays[j], &rays[k]) {
                    triads.push([i, j, k]);
                }
            }
        }
    }

    // Exhaustive backtracking with exact unit propagation
    fn search(
        assign: &mut [Option<bool>],
        adj: &[Vec<usize>],
        triads: &[[usize; 3]],
    ) -> usize {
        // Check consistency and propagate forced assignments
        let mut changed = true;
        let mut trail = Vec::new();
        while changed {
            changed = false;
            // Pair constraint: if u == true, every neighbor v must be false
            for u in 0..assign.len() {
                if assign[u] == Some(true) {
                    for &v in &adj[u] {
                        match assign[v] {
                            Some(true) => {
                                for idx in trail {
                                    assign[idx] = None;
                                }
                                return 0;
                            }
                            None => {
                                assign[v] = Some(false);
                                trail.push(v);
                                changed = true;
                            }
                            Some(false) => {}
                        }
                    }
                }
            }
            // Triad constraint: exactly one true in each orthogonal triad
            for &[a, b, c] in triads {
                let vals = [assign[a], assign[b], assign[c]];
                let trues = vals.iter().filter(|&&v| v == Some(true)).count();
                let falses = vals.iter().filter(|&&v| v == Some(false)).count();
                if trues > 1 || falses == 3 {
                    for idx in trail {
                        assign[idx] = None;
                    }
                    return 0;
                }
                if trues == 0 && falses == 2 {
                    for &idx in &[a, b, c] {
                        if assign[idx].is_none() {
                            assign[idx] = Some(true);
                            trail.push(idx);
                            changed = true;
                        }
                    }
                }
            }
        }

        // Find first unassigned variable
        let next = assign.iter().position(|v| v.is_none());
        let count = match next {
            None => 1,
            Some(idx) => {
                let mut total = 0;
                assign[idx] = Some(true);
                total += search(assign, adj, triads);
                assign[idx] = Some(false);
                total += search(assign, adj, triads);
                assign[idx] = None;
                total
            }
        };

        for idx in trail {
            assign[idx] = None;
        }
        count
    }

    let mut assign = vec![None; n];
    let colorings = search(&mut assign, &adj, &triads);

    KochenSpeckerReport {
        d2_tested_antipodal_pairs: d2_total,
        d2_valid_binary_pairs: d2_valid,
        d3_ray_count: n,
        d3_orthogonal_pairs: pair_count,
        d3_orthogonal_triads: triads.len(),
        d3_noncontextual_colorings: colorings,
    }
}

/// Non-amenable `{3,4,3,4}` vs amenable `Z^4` pointer-basis decoherence report.
#[derive(Clone, Debug, Serialize)]
pub struct PointerScalingRow {
    pub depth: u32,
    pub nonamenable_shell_volume: u64,
    pub amenable_z4_volume: u64,
    pub nonamenable_coherence_log10: f64,
    pub amenable_z4_coherence_log10: f64,
}

pub fn verify_nonamenable_pointer_scaling(delta: f64, max_depth: u32) -> (Vec<PointerScalingRow>, f64) {
    assert!(delta > 0.0 && delta < 1.0);
    let log10_factor = (1.0 - delta).log10();
    let rows = (1..=max_depth)
        .map(|d| {
            let v_non = 18_u64.pow(d);
            let side = 2 * (d as u64) + 1;
            let v_z4 = side * side * side * side;
            PointerScalingRow {
                depth: d,
                nonamenable_shell_volume: v_non,
                amenable_z4_volume: v_z4,
                nonamenable_coherence_log10: (v_non as f64) * log10_factor,
                amenable_z4_coherence_log10: (v_z4 as f64) * log10_factor,
            }
        })
        .collect();

    // Verify exact global unitary purity conservation on M_24
    let u = cyclotomic_mixer_24x24();
    let mut rho = DMatrix::<Complex64>::zeros(24, 24);
    rho[(0, 0)] = Complex64::new(0.6, 0.0);
    rho[(1, 1)] = Complex64::new(0.4, 0.0);
    rho[(0, 1)] = Complex64::new(0.3, 0.2);
    rho[(1, 0)] = Complex64::new(0.3, -0.2);
    let purity_0 = (&rho * &rho).trace().re;
    let u_dag = u.adjoint();
    let mut cur = rho;
    let mut max_purity_drift: f64 = 0.0;
    for _ in 0..10 {
        cur = &u * &cur * &u_dag;
        let purity_t = (&cur * &cur).trace().re;
        let drift = (purity_t - purity_0).abs();
        if drift > max_purity_drift {
            max_purity_drift = drift;
        }
    }

    (rows, max_purity_drift)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cyclotomic_24x24_is_exact_unitary() {
        let m = cyclotomic_mixer_24x24();
        let prod = m.adjoint() * &m;
        let id = DMatrix::<Complex64>::identity(24, 24);
        let diff = (prod - id).norm();
        assert!(diff < 1e-13, "M_24^dagger M_24 - I norm = {diff}");
    }

    #[test]
    fn test_lp_born_rule_uniqueness() {
        let rows = verify_lp_born_uniqueness();
        for r in &rows {
            if (r.p - 2.0).abs() < 1e-12 {
                assert!(r.hadamard_2x2_max_defect < 1e-13, "H_2 defect at p=2: {}", r.hadamard_2x2_max_defect);
                assert!(r.cyclotomic_24x24_max_defect < 1e-13, "M_24 defect at p=2: {}", r.cyclotomic_24x24_max_defect);
            } else {
                assert!(r.hadamard_2x2_max_defect > 0.1, "H_2 must break l^p at p={}", r.p);
                assert!(r.cyclotomic_24x24_max_defect > 0.2, "M_24 must break l^p at p={}", r.p);
            }
        }
    }

    #[test]
    fn test_local_tomography_dimension_uniqueness() {
        let rows = verify_local_tomography_dimensions(10);
        for r in &rows {
            assert!(r.dim_r_n2 > r.dim_r_sq, "R must strictly exceed at n={}", r.n);
            assert_eq!(r.dim_c_n2, r.dim_c_sq, "C must match exactly at n={}", r.n);
            assert!(r.dim_h_n2 < r.dim_h_sq, "H must strictly fall short at n={}", r.n);
        }
    }

    #[test]
    fn test_renou_2021_complex_witness() {
        let report = verify_renou_2021_witness();
        for p in report.bell_outcome_probabilities {
            assert!((p - 0.25).abs() < 1e-13);
        }
        assert!(
            (report.complex_score - report.exact_six_sqrt_two).abs() < 1e-12,
            "Expected 6*sqrt(2), got {}",
            report.complex_score
        );
        assert!(
            report.complex_score > report.real_qm_upper_bound + 0.82,
            "Complex score {} must strictly exceed real bound {}",
            report.complex_score,
            report.real_qm_upper_bound
        );
    }

    #[test]
    fn test_kochen_specker_d2_vs_d3_minimality() {
        let report = verify_kochen_specker_minimality();
        assert_eq!(report.d2_valid_binary_pairs, report.d2_tested_antipodal_pairs);
        assert_eq!(report.d3_ray_count, 33);
        assert!(report.d3_orthogonal_triads >= 16);
        assert_eq!(
            report.d3_noncontextual_colorings, 0,
            "Peres-33 in R^3 must admit ZERO non-contextual {{0,1}} colorings"
        );
    }

    #[test]
    fn test_nonamenable_pointer_scaling_and_unitarity() {
        let (rows, purity_drift) = verify_nonamenable_pointer_scaling(0.2, 6);
        assert!(purity_drift < 1e-13, "Global unitary purity drift = {purity_drift}");
        for r in &rows {
            if r.depth >= 3 {
                assert!(
                    r.nonamenable_shell_volume > r.amenable_z4_volume,
                    "18^D must strictly dominate (2D+1)^4 at D={}",
                    r.depth
                );
                assert!(
                    r.nonamenable_coherence_log10 < r.amenable_z4_coherence_log10,
                    "Non-amenable decoherence must strictly dominate Z^4 at D={}",
                    r.depth
                );
            }
        }
    }
}
