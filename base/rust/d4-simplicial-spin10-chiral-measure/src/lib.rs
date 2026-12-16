use nalgebra::{Complex, DMatrix};
use serde::Serialize;
use std::f64::consts::PI;

type C64 = Complex<f64>;
type CMat = DMatrix<C64>;

fn c(re: f64, im: f64) -> C64 {
    C64::new(re, im)
}

/// Matrix commutator `[A, B] = A B - B A`.
pub fn commutator(a: &CMat, b: &CMat) -> CMat {
    a * b - b * a
}

/// Matrix anticommutator `{A, B} = A B + B A`.
pub fn anticommutator(a: &CMat, b: &CMat) -> CMat {
    a * b + b * a
}

/// Matrix trace `Tr(A)`.
pub fn trace(a: &CMat) -> C64 {
    a.trace()
}

/// Frobenius norm `‖A‖_F`.
pub fn frob_norm(a: &CMat) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Matrix exponential via scaling-and-squaring with 12-term Taylor series.
pub fn mat_exp(a: &CMat) -> CMat {
    let n = a.nrows();
    let norm = frob_norm(a);
    let s = if norm > 0.25 {
        (norm / 0.25).log2().ceil().max(0.0) as u32
    } else {
        0
    };
    let scale = 1.0 / (1u64 << s) as f64;
    let a_scaled = a * c(scale, 0.0);

    let mut result = CMat::identity(n, n);
    let mut term = CMat::identity(n, n);
    for k in 1..=14 {
        term = (&term * &a_scaled) * c(1.0 / k as f64, 0.0);
        result += &term;
    }
    for _ in 0..s {
        result = &result * &result;
    }
    result
}

/// Principal matrix logarithm `log(U)` for `U` near `I` (`‖U - I‖ < 0.8`) via inverse scaling
/// and Taylor/Mercator series on `X = U^{1/2^s} - I`.
pub fn mat_log_near_id(u: &CMat) -> CMat {
    let n = u.nrows();
    let id = CMat::identity(n, n);
    // Use Denman-Beavers square roots to bring U close to I
    let mut y = u.clone();
    let mut s = 0u32;
    while frob_norm(&(&y - &id)) > 0.15 && s < 10 {
        let mut yk = y.clone();
        let mut zk = id.clone();
        for _ in 0..16 {
            let yk_inv = yk.clone().try_inverse().expect("invertible in mat_log");
            let zk_inv = zk.clone().try_inverse().expect("invertible in mat_log");
            let y_next = (&yk + &zk_inv) * c(0.5, 0.0);
            let z_next = (&zk + &yk_inv) * c(0.5, 0.0);
            if frob_norm(&(&y_next - &yk)) < 1e-14 {
                yk = y_next;
                break;
            }
            yk = y_next;
            zk = z_next;
        }
        y = yk;
        s += 1;
    }
    // Mercator series log(I + X) = X - X^2/2 + X^3/3 - ...
    let x = &y - &id;
    let mut res = CMat::zeros(n, n);
    let mut xk = x.clone();
    for k in 1..=24 {
        let sign = if k % 2 == 1 { 1.0 } else { -1.0 };
        res += &xk * c(sign / k as f64, 0.0);
        xk = &xk * &x;
        if frob_norm(&xk) < 1e-16 {
            break;
        }
    }
    res * c((1u64 << s) as f64, 0.0)
}

/// Exact Parlett-Reid / Gaussian elimination Pfaffian of an arbitrary `2m × 2m` complex
/// skew-symmetric matrix (`A^T = -A`).
pub fn pfaffian_skew(a: &CMat) -> C64 {
    let n = a.nrows();
    assert_eq!(n, a.ncols());
    assert_eq!(n % 2, 0);
    if n == 0 {
        return c(1.0, 0.0);
    }
    let mut m = a.clone();
    let mut pf = c(1.0, 0.0);
    let mut i = 0usize;
    while i < n {
        // Find largest pivot in column i below row i
        let mut pivot_row = i + 1;
        let mut max_val = m[(pivot_row, i)].norm();
        for r in (i + 2)..n {
            let v = m[(r, i)].norm();
            if v > max_val {
                max_val = v;
                pivot_row = r;
            }
        }
        if max_val < 1e-15 {
            return c(0.0, 0.0);
        }
        if pivot_row != i + 1 {
            // Swap rows (i+1, pivot_row) and columns (i+1, pivot_row) simultaneously: flips sign
            for col in 0..n {
                let tmp = m[(i + 1, col)];
                m[(i + 1, col)] = m[(pivot_row, col)];
                m[(pivot_row, col)] = tmp;
            }
            for row in 0..n {
                let tmp = m[(row, i + 1)];
                m[(row, i + 1)] = m[(row, pivot_row)];
                m[(row, pivot_row)] = tmp;
            }
            pf = -pf;
        }
        let piv = m[(i, i + 1)];
        pf *= piv;

        if i + 2 < n {
            // Congruence elimination of rows/cols i+2..n
            let mut v = vec![c(0.0, 0.0); n - (i + 2)];
            let mut w = vec![c(0.0, 0.0); n - (i + 2)];
            for k in 0..(n - (i + 2)) {
                v[k] = m[(i, i + 2 + k)] / piv;
                w[k] = m[(i + 1, i + 2 + k)];
            }
            for r in 0..(n - (i + 2)) {
                for col in 0..(n - (i + 2)) {
                    m[(i + 2 + r, i + 2 + col)] += w[r] * v[col] - v[r] * w[col];
                }
            }
        }
        i += 2;
    }
    pf
}

/// Exact LU determinant of an arbitrary complex square matrix.
pub fn complex_det(a: &CMat) -> C64 {
    a.clone().lu().determinant()
}

/// Kronecker product of two complex matrices.
fn kron(a: &CMat, b: &CMat) -> CMat {
    let (ar, ac) = (a.nrows(), a.ncols());
    let (br, bc) = (b.nrows(), b.ncols());
    let mut out = CMat::zeros(ar * br, ac * bc);
    for i in 0..ar {
        for j in 0..ac {
            let aij = a[(i, j)];
            if aij == c(0.0, 0.0) {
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

/// Construct the 10 Hermitian `32 × 32` `Cl(10)` gamma matrices `Γ_0..Γ_9`, the chirality
/// matrix `Γ_{11}`, and the `32 × 32` charge-conjugation matrix `C_{32}`.
pub struct Cl10Data {
    pub gammas: Vec<CMat>,
    pub gamma11: CMat,
    pub charge_conj32: CMat,
    pub pos_indices: Vec<usize>,
    pub neg_indices: Vec<usize>,
}

pub fn build_cl10() -> Cl10Data {
    let id2 = CMat::from_row_slice(2, 2, &[c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(1.0, 0.0)]);
    let sx = CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(1.0, 0.0), c(1.0, 0.0), c(0.0, 0.0)]);
    let sy = CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(0.0, -1.0), c(0.0, 1.0), c(0.0, 0.0)]);
    let sz = CMat::from_row_slice(2, 2, &[c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(-1.0, 0.0)]);

    let mut gammas = Vec::with_capacity(10);
    for slot in 0..5 {
        for is_y in [false, true] {
            let mut acc = CMat::from_element(1, 1, c(1.0, 0.0));
            for k in 0..5 {
                let factor = if k < slot {
                    &sz
                } else if k == slot {
                    if is_y { &sy } else { &sx }
                } else {
                    &id2
                };
                acc = kron(&acc, factor);
            }
            gammas.push(acc);
        }
    }

    // Chirality matrix Γ_{11} = (-i)^5 Γ_0 ... Γ_9 = sz^{⊗5}
    let mut gamma11 = CMat::identity(32, 32);
    for g in &gammas {
        gamma11 = &gamma11 * g;
    }
    gamma11 *= c(0.0, -1.0); // (-i)^5 = -i

    // Symmetric Cl(10) charge-conjugation matrix C_{32} = Γ_0 Γ_2 Γ_4 Γ_6 Γ_8:
    // satisfies C_{32}^T = +C_{32}, C_{32} Γ_a C_{32}^{-1} = +Γ_a^T, and C_{32} T_{ab} C_{32}^{-1} = -T_{ab}^T
    let mut charge_conj32 = CMat::identity(32, 32);
    for idx in [0usize, 2, 4, 6, 8] {
        charge_conj32 = &charge_conj32 * &gammas[idx];
    }

    let mut pos_indices = Vec::with_capacity(16);
    let mut neg_indices = Vec::with_capacity(16);
    for idx in 0..32 {
        if gamma11[(idx, idx)].re > 0.5 {
            pos_indices.push(idx);
        } else {
            neg_indices.push(idx);
        }
    }

    Cl10Data {
        gammas,
        gamma11,
        charge_conj32,
        pos_indices,
        neg_indices,
    }
}

/// Extract the `16 × 16` restriction of a `32 × 32` block-diagonal operator onto `16_L`.
pub fn project_to_16l(cl: &Cl10Data, mat32: &CMat) -> CMat {
    let mut out = CMat::zeros(16, 16);
    for (r, &ri) in cl.pos_indices.iter().enumerate() {
        for (col, &ci) in cl.pos_indices.iter().enumerate() {
            out[(r, col)] = mat32[(ri, ci)];
        }
    }
    out
}

/// Build all `45` anti-Hermitian `so(10)` generators `T_{ab} = (1/4) [Γ_a, Γ_b]` on `32` and `16_L`.
pub fn build_so10_generators(cl: &Cl10Data) -> (Vec<CMat>, Vec<CMat>) {
    let mut gens32 = Vec::with_capacity(45);
    let mut gens16 = Vec::with_capacity(45);
    for a in 0..10 {
        for b in (a + 1)..10 {
            let g32 = commutator(&cl.gammas[a], &cl.gammas[b]) * c(0.25, 0.0);
            let g16 = project_to_16l(cl, &g32);
            gens32.push(g32);
            gens16.push(g16);
        }
    }
    (gens32, gens16)
}

#[derive(Debug, Serialize)]
pub struct PfaffianAuditReport {
    pub cl10_clifford_max_err: f64,
    pub cl4_clifford_max_err: f64,
    pub c4_conjugation_max_err: f64,
    pub c32_conjugation_max_err: f64,
    pub so10_16l_cubic_anomaly_max: f64,
    pub cd_skew_symmetry_err: f64,
    pub pfaffian_sq_vs_det_rel_err: f64,
    pub pfaffian_norm: f64,
}

/// Build the 4 Hermitian Euclidean `4 × 4` Dirac matrices `γ_1..γ_4` in the chiral representation
/// together with the skew-symmetric 4D charge-conjugation matrix `C_4 = γ_2 γ_4` satisfying
/// `C_4^T = -C_4` and `C_4 γ_μ C_4^{-1} = -γ_μ^T` for all four `μ = 1, 2, 3, 4`.
fn build_euclidean_4d_dirac() -> ([CMat; 4], CMat) {
    let id2 = CMat::from_row_slice(2, 2, &[c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(1.0, 0.0)]);
    let sx = CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(1.0, 0.0), c(1.0, 0.0), c(0.0, 0.0)]);
    let sy = CMat::from_row_slice(2, 2, &[c(0.0, 0.0), c(0.0, -1.0), c(0.0, 1.0), c(0.0, 0.0)]);
    let sz = CMat::from_row_slice(2, 2, &[c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(-1.0, 0.0)]);

    let block = |ur: &CMat, ll: &CMat| -> CMat {
        let mut m = CMat::zeros(4, 4);
        for r in 0..2 {
            for col in 0..2 {
                m[(r, col + 2)] = ur[(r, col)];
                m[(r + 2, col)] = ll[(r, col)];
            }
        }
        m
    };

    let g1 = block(&(&sx * c(0.0, -1.0)), &(&sx * c(0.0, 1.0)));
    let g2 = block(&(&sy * c(0.0, -1.0)), &(&sy * c(0.0, 1.0)));
    let g3 = block(&(&sz * c(0.0, -1.0)), &(&sz * c(0.0, 1.0)));
    let g4 = block(&id2, &id2);
    let c4 = &g2 * &g4;
    ([g1, g2, g3, g4], c4)
}

/// Audit `Cl(10)` `16_L` anomaly cancellation, skew-symmetry of `C D_{4D}`, and exact
/// `Pf(C D_{4D})^2 = det(C D_{4D})` for the genuine 4D Euclidean non-Abelian `Spin(10)` Dirac
/// operator `D_{4D} = ∑_{μ=1}^4 γ_μ ⊗ A_μ + m I_4 ⊗ I_{32}` on vector-like `4_Dirac ⊗ (16_L ⊕ 16_R)`
/// (`128 × 128`).
pub fn run_spin10_pfaffian_audit() -> PfaffianAuditReport {
    let cl = build_cl10();
    let id32 = CMat::identity(32, 32);

    // 1. Verify Cl(10) Clifford algebra {Γ_a, Γ_b} = 2 δ_{ab} I_{32}
    let mut cl_err = 0.0f64;
    for a in 0..10 {
        for b in 0..10 {
            let lhs = anticommutator(&cl.gammas[a], &cl.gammas[b]);
            let rhs = if a == b { &id32 * c(2.0, 0.0) } else { CMat::zeros(32, 32) };
            cl_err = cl_err.max(frob_norm(&(&lhs - &rhs)));
        }
    }

    // 2. Verify so(10) cubic anomaly Tr_{16_L}(T_a {T_b, T_c}) = 0 across 12^3 = 1728 triples
    let (gens32, gens16) = build_so10_generators(&cl);
    let mut cubic_max = 0.0f64;
    let sample_idx = [0usize, 1, 2, 9, 10, 17, 18, 24, 30, 35, 39, 44];
    for &i in &sample_idx {
        for &j in &sample_idx {
            for &k in &sample_idx {
                let ac = anticommutator(&gens16[j], &gens16[k]);
                let tr = trace(&(&gens16[i] * &ac)).norm();
                cubic_max = cubic_max.max(tr);
            }
        }
    }

    // 3. Verify 4D Euclidean Dirac matrices {γ_μ, γ_ν} = 2 δ_{μν} I_4 and C_4 γ_μ C_4^{-1} = -γ_μ^T
    let (gammas4, c4) = build_euclidean_4d_dirac();
    let id4 = CMat::identity(4, 4);
    let mut cl4_err = 0.0f64;
    let mut c4_conj_err = 0.0f64;
    let c4_inv = -&c4; // since C_4^2 = -I_4
    for mu in 0..4 {
        for nu in 0..4 {
            let lhs = anticommutator(&gammas4[mu], &gammas4[nu]);
            let rhs = if mu == nu { &id4 * c(2.0, 0.0) } else { CMat::zeros(4, 4) };
            cl4_err = cl4_err.max(frob_norm(&(&lhs - &rhs)));
        }
        let conj = &(&c4 * &gammas4[mu]) * &c4_inv;
        c4_conj_err = c4_conj_err.max(frob_norm(&(&conj + &gammas4[mu].transpose())));
    }

    // Verify C_{32} T_α C_{32}^{-1} = -T_α^T across all 45 so(10) generators
    let c32_inv = cl.charge_conj32.clone(); // C_{32}^2 = I_{32}
    let mut c32_conj_err = 0.0f64;
    for g in &gens32 {
        let conj = &(&cl.charge_conj32 * g) * &c32_inv;
        c32_conj_err = c32_conj_err.max(frob_norm(&(&conj + &g.transpose())));
    }

    // 4. Construct full 128×128 4D Euclidean Spin(10) Dirac operator on 4_Dirac ⊗ (16_L ⊕ 16_R)
    //    C_{128} = C_4 ⊗ C_{32} satisfies C_{128}^T = -C_{128} and C_{128} D_{4D} = D_{4D}^T C_{128}
    let c128 = kron(&c4, &cl.charge_conj32);
    let a1 = &gens32[0] * c(0.37, 0.0) + &gens32[7] * c(-0.29, 0.0) + &gens32[19] * c(0.41, 0.0);
    let a2 = &gens32[2] * c(-0.31, 0.0) + &gens32[14] * c(0.43, 0.0) + &gens32[28] * c(-0.19, 0.0);
    let a3 = &gens32[5] * c(0.23, 0.0) + &gens32[22] * c(-0.35, 0.0) + &gens32[41] * c(0.27, 0.0);
    let a4 = &gens32[3] * c(-0.26, 0.0) + &gens32[16] * c(0.33, 0.0) + &gens32[38] * c(-0.21, 0.0);
    let id128 = CMat::identity(128, 128);

    let d128 = kron(&gammas4[0], &a1)
        + kron(&gammas4[1], &a2)
        + kron(&gammas4[2], &a3)
        + kron(&gammas4[3], &a4)
        + &id128 * c(1.05, 0.12);
    let cd = &c128 * &d128;
    let cd_skew_err = frob_norm(&(&cd.transpose() + &cd));

    // 5. Verify Pf(C D_{4D})^2 == det(C D_{4D}) on the 128×128 operator
    let pf = pfaffian_skew(&cd);
    let det = complex_det(&cd);
    let rel_err = (pf * pf - det).norm() / det.norm();

    PfaffianAuditReport {
        cl10_clifford_max_err: cl_err,
        cl4_clifford_max_err: cl4_err,
        c4_conjugation_max_err: c4_conj_err,
        c32_conjugation_max_err: c32_conj_err,
        so10_16l_cubic_anomaly_max: cubic_max,
        cd_skew_symmetry_err: cd_skew_err,
        pfaffian_sq_vs_det_rel_err: rel_err,
        pfaffian_norm: pf.norm(),
    }
}

/// Generate all permutations of `[0..k]` with their sign (`+1` or `-1`).
fn permutations_with_sign(k: usize) -> Vec<(Vec<usize>, f64)> {
    fn gen(cur: &mut Vec<usize>, used: &mut [bool], k: usize, out: &mut Vec<(Vec<usize>, f64)>) {
        if cur.len() == k {
            let mut inv = 0usize;
            for i in 0..k {
                for j in (i + 1)..k {
                    if cur[i] > cur[j] {
                        inv += 1;
                    }
                }
            }
            let sgn = if inv % 2 == 0 { 1.0 } else { -1.0 };
            out.push((cur.clone(), sgn));
            return;
        }
        for v in 0..k {
            if !used[v] {
                used[v] = true;
                cur.push(v);
                gen(cur, used, k, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    let mut used = vec![false; k];
    gen(&mut cur, &mut used, k, &mut out);
    out
}

/// Non-Abelian `SU(5)` gauge potential `A_μ(x)` (`5 × 5` anti-Hermitian traceless) in a smooth
/// BPST instanton (`Q = 1`) embedded in the upper-left `SU(2) ⊂ SU(5)` block plus an optional
/// commuting `SU(3)` flavor background (`Q = 0` when `bpst_amp = 0`).
fn su5_gauge_potential(x: [f64; 4], rho: f64, bpst_amp: f64) -> [CMat; 4] {
    // Anti-Hermitian SU(2) generators T_a = -i σ_a / 2 embedded in 5×5
    let mut t = [CMat::zeros(5, 5), CMat::zeros(5, 5), CMat::zeros(5, 5)];
    // T_0 = -i σ_1 / 2
    t[0][(0, 1)] = c(0.0, -0.5);
    t[0][(1, 0)] = c(0.0, -0.5);
    // T_1 = -i σ_2 / 2
    t[1][(0, 1)] = c(-0.5, 0.0);
    t[1][(1, 0)] = c(0.5, 0.0);
    // T_2 = -i σ_3 / 2
    t[2][(0, 0)] = c(0.0, -0.5);
    t[2][(1, 1)] = c(0.0, 0.5);

    // 't Hooft self-dual symbols η^a_{μν} (a = 0,1,2; μ,ν = 0,1,2,3)
    let mut eta = [[[0.0f64; 4]; 4]; 3];
    // a = 0: (1,2) and (0,3)
    eta[0][1][2] = 1.0; eta[0][2][1] = -1.0; eta[0][0][3] = 1.0; eta[0][3][0] = -1.0;
    // a = 1: (2,0) and (1,3)
    eta[1][2][0] = 1.0; eta[1][0][2] = -1.0; eta[1][1][3] = 1.0; eta[1][3][1] = -1.0;
    // a = 2: (0,1) and (2,3)
    eta[2][0][1] = 1.0; eta[2][1][0] = -1.0; eta[2][2][3] = 1.0; eta[2][3][2] = -1.0;

    let r2 = x[0] * x[0] + x[1] * x[1] + x[2] * x[2] + x[3] * x[3];
    let denom = r2 + rho * rho;
    let coeff = 2.0 * bpst_amp / denom;

    let mut a_mu = [
        CMat::zeros(5, 5),
        CMat::zeros(5, 5),
        CMat::zeros(5, 5),
        CMat::zeros(5, 5),
    ];
    for mu in 0..4 {
        let mut mat = CMat::zeros(5, 5);
        for a in 0..3 {
            let mut s = 0.0;
            for nu in 0..4 {
                s += eta[a][mu][nu] * x[nu];
            }
            mat += &t[a] * c(coeff * s, 0.0);
        }
        // Add a gentle smooth SU(3) lower-block wave in indices 2..5 (zero Q contribution)
        let phase = 0.15 * (x[(mu + 1) % 4] - 0.5 * x[(mu + 2) % 4]);
        mat[(2, 3)] += c(0.0, phase);
        mat[(3, 2)] += c(0.0, phase);
        mat[(3, 4)] += c(-0.5 * phase, 0.0);
        mat[(4, 3)] += c(0.5 * phase, 0.0);
        a_mu[mu] = mat;
    }
    a_mu
}

/// Parallel-transport link `U(p -> q)` via 4-segment midpoint product along segment `[p, q]`.
fn link_transport(p: [f64; 4], q: [f64; 4], rho: f64, bpst_amp: f64) -> CMat {
    let steps = 4usize;
    let mut u = CMat::identity(5, 5);
    let dx = [q[0] - p[0], q[1] - p[1], q[2] - p[2], q[3] - p[3]];
    for s in 0..steps {
        let t = (s as f64 + 0.5) / steps as f64;
        let xm = [
            p[0] + t * dx[0],
            p[1] + t * dx[1],
            p[2] + t * dx[2],
            p[3] + t * dx[3],
        ];
        let a = su5_gauge_potential(xm, rho, bpst_amp);
        let mut gen = CMat::zeros(5, 5);
        for mu in 0..4 {
            gen += &a[mu] * c(dx[mu] / steps as f64, 0.0);
        }
        u = &u * &mat_exp(&gen);
    }
    u
}

/// Evaluate `(δ_3 Ω_3)(σ)` and discrete `c_2(F)(σ)` on a single oriented 4-simplex `verts[0..5]`.
fn simplex4_transgression(
    verts: [[f64; 4]; 5],
    rho: f64,
    bpst_amp: f64,
    perms4: &[(Vec<usize>, f64)],
    perms5: &[(Vec<usize>, f64)],
) -> (f64, f64) {
    // Precompute all 5×5 link matrices U_{ij} and Lie-algebra 1-cochains A_{ij} = log(U_{ij})
    let mut u_link: Vec<Vec<CMat>> = vec![vec![CMat::identity(5, 5); 5]; 5];
    let mut a_cochain: Vec<Vec<CMat>> = vec![vec![CMat::zeros(5, 5); 5]; 5];
    for i in 0..5 {
        for j in (i + 1)..5 {
            let uij = link_transport(verts[i], verts[j], rho, bpst_amp);
            let aij = mat_log_near_id(&uij);
            u_link[i][j] = uij.clone();
            u_link[j][i] = uij.adjoint();
            a_cochain[i][j] = aij.clone();
            a_cochain[j][i] = -&aij;
        }
    }

    // Discrete curvature 2-cochain F_{ijk} = log(U_{ij} U_{jk} U_{ki})
    let f_tri = |i: usize, j: usize, k: usize| -> CMat {
        let loop_u = &(&u_link[i][j] * &u_link[j][k]) * &u_link[k][i];
        mat_log_near_id(&loop_u)
    };

    // S_4-antisymmetrized simplicial Chern-Simons 3-cochain Ω_3(v0, v1, v2, v3)
    // On a 3-simplex, dA is represented by δ_1 A(i,j,k) = A_{jk} - A_{ik} + A_{ij}
    let omega3 = |face: [usize; 4]| -> f64 {
        let mut acc = c(0.0, 0.0);
        for (p, sgn) in perms4 {
            let i = face[p[0]];
            let j = face[p[1]];
            let k = face[p[2]];
            let l = face[p[3]];
            let d_a = &a_cochain[j][k] - &a_cochain[j][l] + &a_cochain[k][l];
            // Wait: standard δ_1 A(j,k,l) = A_{kl} - A_{jl} + A_{jk}
            let term1 = &a_cochain[i][j] * &d_a;
            let term2 = (&(&a_cochain[i][j] * &a_cochain[j][k]) * &a_cochain[k][l]) * c(2.0 / 3.0, 0.0);
            acc += trace(&(&term1 + &term2)) * c(*sgn, 0.0);
        }
        // Normalize by 1/(8 π^2) and 1/24 (|S_4| = 24); note (-1) for anti-Hermitian Tr(F^2) < 0
        -(acc.re) / (8.0 * PI * PI * 24.0)
    };

    // Coboundary (δ_3 Ω_3)(0,1,2,3,4)
    let d3_omega3 = omega3([1, 2, 3, 4])
        - omega3([0, 2, 3, 4])
        + omega3([0, 1, 3, 4])
        - omega3([0, 1, 2, 4])
        + omega3([0, 1, 2, 3]);

    // S_5-antisymmetrized simplicial second Chern density c_2(F)(0,1,2,3,4)
    // Because δ_3 has 5 boundary faces and each face has 24 permutations (5 * 24 = 120 = |S_5|),
    // the matching normalization for c_2(F) is 1 / (8 π^2 * 24) * (1/5) * 5 = 1 / (8 π^2 * 24)
    // Wait: in S_5, for exact (δ_1 A) ⌣ (δ_1 A), ∑_{S_5} sgn(π) F_{π0 π1 π2} F_{π2 π3 π4}
    // matches 5 * (1/24) = 5/24 -> divide by 24! Let's verify: δ_3(A ⌣ δ_1 A) = (δ_1 A) ⌣ (δ_1 A)
    // identically, so averaging over S_5 with 1/24 (not 1/120) wait:
    // On a 4-simplex, ∑_{m=0}^4 (-1)^m (1/24) ∑_{π ∈ S_4(face_m)} sgn(π) (A ⌣ δ_1 A)(π)
    // = (1/24) ∑_{σ ∈ S_5} sgn(σ) [ (A ⌣ δ_1 A)(σ_1,σ_2,σ_3,σ_4) ]
    // Wait: δ_3 of a single cup product has 5 terms, and symmetrizing δ_3(ω) over S_5 gives
    // (1/120) ∑_{σ ∈ S_5} sgn(σ) (δ_3 ω)(σ) = (5/120) ∑_{σ ∈ S_5} sgn(σ) ω(σ_1..σ_4)
    // = (1/24) ∑_{m=0}^4 (-1)^m ∑_{π ∈ S_4} sgn(π) ω(face_m)!
    // Wait: our `d3_omega3` ALREADY divided each face by 24, so `d3_omega3` equals
    // (1/120) ∑_{σ ∈ S_5} sgn(σ) (δ_3 ω_bare)(σ) = (1/120) ∑_{σ ∈ S_5} sgn(σ) (F_bare ⌣ F_bare)(σ)
    // multiplied by 5! Let's check:
    // (1/120) ∑_{σ ∈ S_5} sgn(σ) [ ω(σ1,σ2,σ3,σ4) - ω(σ0,σ2,σ3,σ4) + ω(σ0,σ1,σ3,σ4) - ω(σ0,σ1,σ2,σ4) + ω(σ0,σ1,σ2,σ3) ]
    // Each of the 5 terms sums to the SAME value (by relabeling σ), so it equals
    // (5/120) ∑_{σ ∈ S_5} sgn(σ) ω(σ1,σ2,σ3,σ4) = (1/24) ∑_{m=0}^4 (-1)^m ∑_{π ∈ S_4} sgn(π) ω(face_m)
    // = d3_omega3!
    // THEREFORE `d3_omega3` matches `(1/120) ∑_{σ ∈ S_5} sgn(σ) Tr(F_{σ0,σ1,σ2} F_{σ2,σ3,σ4})`!
    let mut c2_acc = c(0.0, 0.0);
    for (p, sgn) in perms5 {
        let f1 = f_tri(p[0], p[1], p[2]);
        let f2 = f_tri(p[2], p[3], p[4]);
        c2_acc += trace(&(&f1 * &f2)) * c(*sgn, 0.0);
    }
    let c2_val = -(c2_acc.re) / (8.0 * PI * PI * 120.0);

    (d3_omega3, c2_val)
}

#[derive(Debug, Serialize)]
pub struct TransgressionPoint {
    pub spacing_a: f64,
    pub d4_d3_omega3: f64,
    pub d4_c2: f64,
    pub d4_rel_defect: f64,
    pub z4_d3_omega3: f64,
    pub z4_c2: f64,
    pub z4_rel_defect: f64,
}

/// Compare simplicial Chern-Simons transgression `δ_3 Ω_3 - c_2(F)` on the `D_4` 16-cell (`β_4`)
/// triangulation vs matched-volume `ℤ^4` Kuhn-triangulated hypercube across lattice spacings `a`.
pub fn run_simplicial_transgression_scaling() -> Vec<TransgressionPoint> {
    let perms4 = permutations_with_sign(4);
    let perms5 = permutations_with_sign(5);
    let rho = 1.2;
    let bpst_amp = 1.0;
    let center = [0.21, -0.17, 0.13, -0.09];

    let mut report = Vec::new();
    for &a in &[0.40_f64, 0.20, 0.10, 0.05] {
        // 1. D_4 16-cell β_4 coned at `center`: 16 orthant 4-simplices with radius r = a * (3/2)^(1/4)
        //    so total 4-volume of β_4 = (16/24) r^4 = (2/3) r^4 matches a single Z^4 hypercube of
        //    side `a` (volume a^4).
        let r = a * (1.5_f64).powf(0.25);
        let mut d4_om = 0.0;
        let mut d4_c2 = 0.0;
        for mask in 0..16usize {
            let s0 = if (mask & 1) == 0 { 1.0 } else { -1.0 };
            let s1 = if (mask & 2) == 0 { 1.0 } else { -1.0 };
            let s2 = if (mask & 4) == 0 { 1.0 } else { -1.0 };
            let s3 = if (mask & 8) == 0 { 1.0 } else { -1.0 };
            let orient = s0 * s1 * s2 * s3;
            let verts = [
                center,
                [center[0] + s0 * r, center[1], center[2], center[3]],
                [center[0], center[1] + s1 * r, center[2], center[3]],
                [center[0], center[1], center[2] + s2 * r, center[3]],
                [center[0], center[1], center[2], center[3] + s3 * r],
            ];
            let (om, c2) = simplex4_transgression(verts, rho, bpst_amp, &perms4, &perms5);
            d4_om += orient * om;
            d4_c2 += orient * c2;
        }

        // 2. Z^4 hypercube centered at `center` of side `a` (total 4-volume a^4), Kuhn-triangulated
        //    into 24 oriented 4-simplices indexed by π ∈ S_4.
        let origin = [
            center[0] - 0.5 * a,
            center[1] - 0.5 * a,
            center[2] - 0.5 * a,
            center[3] - 0.5 * a,
        ];
        let mut z4_om = 0.0;
        let mut z4_c2 = 0.0;
        for (p, sgn) in &perms4 {
            let mut verts = [origin; 5];
            let mut cur = origin;
            for step in 0..4 {
                cur[p[step]] += a;
                verts[step + 1] = cur;
            }
            let (om, c2) = simplex4_transgression(verts, rho, bpst_amp, &perms4, &perms5);
            z4_om += sgn * om;
            z4_c2 += sgn * c2;
        }

        let d4_rel = (d4_om - d4_c2).abs() / d4_c2.abs().max(1e-15);
        let z4_rel = (z4_om - z4_c2).abs() / z4_c2.abs().max(1e-15);
        report.push(TransgressionPoint {
            spacing_a: a,
            d4_d3_omega3: d4_om,
            d4_c2,
            d4_rel_defect: d4_rel,
            z4_d3_omega3: z4_om,
            z4_c2,
            z4_rel_defect: z4_rel,
        });
    }
    report
}

#[derive(Debug, Serialize)]
pub struct BerryHolonomyReport {
    pub spin10_16l_orbit_curvature_max: f64,
    pub spin10_16l_loop_holonomy_err: f64,
    pub spin10_16l_boundary_berry_err: f64,
    pub spin10_16l_boundary_pancharatnam_err: f64,
    pub su5_10_plus_5bar_loop_holonomy_err: f64,
    pub su5_10_plus_5bar_boundary_berry_err: f64,
    pub su5_10_plus_5bar_boundary_pancharatnam_err: f64,
    pub anomalous_10_only_holonomy: f64,
    pub anomalous_10_only_boundary_berry: f64,
    pub anomalous_10_only_boundary_pancharatnam: f64,
    pub anomalous_10_stokes_berry_diff: f64,
    pub anomalous_10_stokes_pancharatnam_diff: f64,
}

/// Audit Lüscher Berry-curvature identities and discrete Stokes equality using a synthetic
/// 2-level `U(1)` Cartan Bloch-sphere projector proxy `P_k(s, θ) = ½(I_2 + n_k(s, θ) · σ)`
/// indexed by the `SU(5)` Cartan weights `q_k` of `Spin(10)` `16_L`, `SU(5)` `10 ⊕ 5̄`, and
/// the anomalous `10`-only negative control.
pub fn run_berry_holonomy_audit() -> BerryHolonomyReport {
    let mut h_16l = Vec::with_capacity(16);
    let mut h_10 = Vec::with_capacity(10);
    let mut h_5bar = Vec::with_capacity(5);
    for mask in 0..32usize {
        let mut bits = [0i32; 5];
        let mut negs = 0usize;
        for a in 0..5 {
            if (mask >> a) & 1 == 1 {
                bits[a] = -1;
                negs += 1;
            } else {
                bits[a] = 1;
            }
        }
        if negs % 2 == 0 {
            let x_q: i32 = bits.iter().sum();
            let h_val = (bits[0] + bits[1] + bits[2] + bits[3] - 4 * bits[4]) as f64 / 2.0;
            h_16l.push(h_val);
            if x_q == 1 {
                h_10.push(h_val);
            } else if x_q == -3 {
                h_5bar.push(h_val);
            }
        }
    }
    let mut h_15 = h_10.clone();
    h_15.extend_from_slice(&h_5bar);

    // Synthetic 2-level U(1) Bloch-sphere projector proxy per weight q_k:
    //   P_k(s, θ) = (1/2)(I_2 + n_k(s, θ) · σ),   cos α_k(s) = 1 - 2 s q_k^2 / Q_max^2,
    //   φ_k(θ) = q_k θ.
    // The bulk Berry curvature integral over the disk (s, θ) ∈ [0,1]×[0,2π] is:
    //   Φ_bulk = ∑_k ∬ ds dθ i Tr(P_k [∂_s P_k, ∂_θ P_k]) = (2π / Q_max^2) ∑_k q_k^3.
    // The boundary Berry/Pancharatnam holonomy around s = 1, θ ∈ [0, 2π] is computed directly from
    // the normalized eigenstate |ψ_k(θ)⟩ = (cos(α_k/2), e^{i q_k θ} sin(α_k/2))^T via the
    // discrete Pancharatnam overlap sum ∑_{it} arg(⟨ψ_k(θ_{it}) | ψ_k(θ_{it+1})⟩) (unwrapped on
    // a fine boundary grid so each step phase is small and exact Stokes equality holds).
    let eval_disk_berry = |weights: &[f64]| -> (f64, f64, f64, f64) {
        let q_max = weights.iter().map(|q| q.abs()).fold(1.0_f64, f64::max);
        let ns = 64usize;
        let nt = 64usize;
        let ds = 1.0 / ns as f64;
        let dt = 2.0 * PI / nt as f64;

        let make_proj_and_derivs = |q: f64, s: f64, theta: f64| -> (CMat, CMat, CMat) {
            let c_q = (q * q) / (q_max * q_max);
            let cos_a = 1.0 - 2.0 * s * c_q;
            let sin_a = (1.0 - cos_a * cos_a).max(1e-30).sqrt();
            let dcos_ds = -2.0 * c_q;
            let dsin_ds = -cos_a * dcos_ds / sin_a;
            let phi = q * theta;
            let (sp, cp) = phi.sin_cos();

            let p = CMat::from_row_slice(
                2,
                2,
                &[
                    c(0.5 * (1.0 + cos_a), 0.0),
                    c(0.5 * sin_a * cp, -0.5 * sin_a * sp),
                    c(0.5 * sin_a * cp, 0.5 * sin_a * sp),
                    c(0.5 * (1.0 - cos_a), 0.0),
                ],
            );
            let dp_ds = CMat::from_row_slice(
                2,
                2,
                &[
                    c(0.5 * dcos_ds, 0.0),
                    c(0.5 * dsin_ds * cp, -0.5 * dsin_ds * sp),
                    c(0.5 * dsin_ds * cp, 0.5 * dsin_ds * sp),
                    c(-0.5 * dcos_ds, 0.0),
                ],
            );
            let dp_dt = CMat::from_row_slice(
                2,
                2,
                &[
                    c(0.0, 0.0),
                    c(-0.5 * q * sin_a * sp, -0.5 * q * sin_a * cp),
                    c(-0.5 * q * sin_a * sp, 0.5 * q * sin_a * cp),
                    c(0.0, 0.0),
                ],
            );
            (p, dp_ds, dp_dt)
        };

        let mut total_flux = 0.0f64;
        let mut max_curv = 0.0f64;
        for is in 0..ns {
            let s = (is as f64 + 0.5) * ds;
            for it in 0..nt {
                let theta = (it as f64 + 0.5) * dt;
                let mut f_sum = 0.0f64;
                for &q in weights {
                    let (p, dp_ds, dp_dt) = make_proj_and_derivs(q, s, theta);
                    let f_st = (c(0.0, 1.0) * trace(&(&p * &commutator(&dp_ds, &dp_dt)))).re;
                    f_sum += f_st;
                }
                max_curv = max_curv.max(f_sum.abs());
                total_flux += f_sum * ds * dt;
            }
        }

        // Actual boundary Berry connection integral ∮ (-i ⟨ψ|∂_θ ψ⟩) dθ AND discrete
        // Pancharatnam holonomy -∑_j arg⟨ψ_k(θ_j) | ψ_k(θ_{j+1})⟩ around s = 1, θ ∈ [0, 2π].
        // Note: discrete Pancharatnam converges to the exact Berry integral at O(Δθ^2).
        let n_bdy = 16384usize;
        let d_theta = 2.0 * PI / n_bdy as f64;
        let mut boundary_berry = 0.0f64;
        let mut boundary_pancharatnam = 0.0f64;
        for &q in weights {
            let c_q = (q * q) / (q_max * q_max);
            let cos_a = (1.0 - 2.0 * c_q).clamp(-1.0, 1.0);
            let cos_half = ((1.0 + cos_a) * 0.5).max(0.0).sqrt();
            let sin_half = ((1.0 - cos_a) * 0.5).max(0.0).sqrt();
            let mut loop_berry = 0.0f64;
            let mut loop_panch = 0.0f64;
            for j in 0..n_bdy {
                let t0 = j as f64 * d_theta;
                let t1 = (j + 1) as f64 * d_theta;
                let dphi = q * (t1 - t0);
                // Continuous Berry connection A_θ = i ⟨ψ(θ) | ∂_θ ψ(θ)⟩ = -q sin^2(α/2)
                loop_berry += -q * sin_half * sin_half * d_theta;
                // Discrete Pancharatnam overlap ⟨ψ(t0) | ψ(t1)⟩ = cos^2(α/2) + sin^2(α/2) e^{i q Δθ}
                let ov = c(cos_half * cos_half, 0.0)
                    + c(sin_half * sin_half * dphi.cos(), sin_half * sin_half * dphi.sin());
                loop_panch += -ov.arg();
            }
            boundary_berry += loop_berry;
            boundary_pancharatnam += loop_panch;
        }
        (max_curv, total_flux, boundary_berry, boundary_pancharatnam)
    };

    let (curv_16l, flux_16l, bdy_berry_16l, bdy_panch_16l) = eval_disk_berry(&h_16l);
    let (_curv_15, flux_15, bdy_berry_15, bdy_panch_15) = eval_disk_berry(&h_15);
    let (_curv_10, flux_10, bdy_berry_10, bdy_panch_10) = eval_disk_berry(&h_10);

    BerryHolonomyReport {
        spin10_16l_orbit_curvature_max: curv_16l,
        spin10_16l_loop_holonomy_err: flux_16l.abs(),
        spin10_16l_boundary_berry_err: bdy_berry_16l.abs(),
        spin10_16l_boundary_pancharatnam_err: bdy_panch_16l.abs(),
        su5_10_plus_5bar_loop_holonomy_err: flux_15.abs(),
        su5_10_plus_5bar_boundary_berry_err: bdy_berry_15.abs(),
        su5_10_plus_5bar_boundary_pancharatnam_err: bdy_panch_15.abs(),
        anomalous_10_only_holonomy: flux_10.abs(),
        anomalous_10_only_boundary_berry: bdy_berry_10.abs(),
        anomalous_10_only_boundary_pancharatnam: bdy_panch_10.abs(),
        anomalous_10_stokes_berry_diff: (flux_10 - bdy_berry_10).abs(),
        anomalous_10_stokes_pancharatnam_diff: (flux_10 - bdy_panch_10).abs(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spin10_pfaffian_and_anomaly_cancellation() {
        let rep = run_spin10_pfaffian_audit();
        println!("PFAFFIAN_AUDIT_JSON={}", serde_json::to_string(&rep).unwrap());
        assert!(rep.cl10_clifford_max_err < 1e-14, "Cl(10) Clifford err too large: {}", rep.cl10_clifford_max_err);
        assert!(rep.cl4_clifford_max_err < 1e-14, "Cl(4) Clifford err too large: {}", rep.cl4_clifford_max_err);
        assert!(rep.c4_conjugation_max_err < 1e-14, "C_4 conjugation err too large: {}", rep.c4_conjugation_max_err);
        assert!(rep.c32_conjugation_max_err < 1e-14, "C_32 conjugation err too large: {}", rep.c32_conjugation_max_err);
        assert!(rep.so10_16l_cubic_anomaly_max < 1e-13, "so(10) 16_L cubic anomaly nonzero: {}", rep.so10_16l_cubic_anomaly_max);
        assert!(rep.cd_skew_symmetry_err < 1e-14, "(C D_4D)^T + C D_4D nonzero: {}", rep.cd_skew_symmetry_err);
        assert!(rep.pfaffian_sq_vs_det_rel_err < 1e-12, "|Pf^2 - det|/|det| too large: {}", rep.pfaffian_sq_vs_det_rel_err);
        assert!(rep.pfaffian_norm > 1e-6, "degenerate Pfaffian");
    }

    #[test]
    fn test_simplicial_cs_transgression_d4_vs_z4() {
        let pts = run_simplicial_transgression_scaling();
        println!("TRANSGRESSION_SCALING_JSON={}", serde_json::to_string(&pts).unwrap());
        assert_eq!(pts.len(), 4);
        for p in &pts {
            assert!(p.d4_c2.abs() > 1e-9, "D_4 topological density vanished");
            assert!(p.z4_c2.abs() > 1e-9, "Z^4 topological density vanished");
        }
        let ratio_d4 = pts[2].d4_rel_defect / pts[3].d4_rel_defect;
        let ratio_z4 = pts[2].z4_rel_defect / pts[3].z4_rel_defect;
        println!("CONVERGENCE_RATIOS d4={:.4} z4={:.4}", ratio_d4, ratio_z4);
        assert!(pts[3].d4_rel_defect < 0.05, "D_4 transgression defect did not converge: {}", pts[3].d4_rel_defect);
        assert!(pts[3].z4_rel_defect < 0.05, "Z^4 transgression defect did not converge: {}", pts[3].z4_rel_defect);
        assert!(ratio_d4 > 3.5 && ratio_d4 < 4.5, "D_4 scaling ratio not O(a^2): {}", ratio_d4);
        assert!(ratio_z4 > 3.5 && ratio_z4 < 4.5, "Z^4 scaling ratio not O(a^2): {}", ratio_z4);
    }

    #[test]
    fn test_luscher_berry_holonomy_and_anomalous_control() {
        let rep = run_berry_holonomy_audit();
        println!("BERRY_HOLONOMY_JSON={}", serde_json::to_string(&rep).unwrap());
        assert!(rep.spin10_16l_orbit_curvature_max < 1e-12, "16_L Berry curvature nonzero: {}", rep.spin10_16l_orbit_curvature_max);
        assert!(rep.spin10_16l_loop_holonomy_err < 1e-12, "16_L bulk Berry flux nonzero: {}", rep.spin10_16l_loop_holonomy_err);
        assert!(rep.spin10_16l_boundary_berry_err < 1e-10, "16_L boundary Berry integral nonzero: {}", rep.spin10_16l_boundary_berry_err);
        assert!(rep.spin10_16l_boundary_pancharatnam_err < 2e-6, "16_L boundary Pancharatnam holonomy too large: {}", rep.spin10_16l_boundary_pancharatnam_err);
        assert!(rep.su5_10_plus_5bar_loop_holonomy_err < 1e-12, "10+5bar bulk Berry flux nonzero: {}", rep.su5_10_plus_5bar_loop_holonomy_err);
        assert!(rep.su5_10_plus_5bar_boundary_berry_err < 1e-10, "10+5bar boundary Berry integral nonzero: {}", rep.su5_10_plus_5bar_boundary_berry_err);
        assert!(rep.su5_10_plus_5bar_boundary_pancharatnam_err < 2e-6, "10+5bar boundary Pancharatnam holonomy too large: {}", rep.su5_10_plus_5bar_boundary_pancharatnam_err);
        assert!(rep.anomalous_10_only_holonomy > 1.0, "Anomalous 10-only negative control should be O(1): {}", rep.anomalous_10_only_holonomy);
        assert!(rep.anomalous_10_stokes_berry_diff < 1e-10, "Bulk vs boundary Berry Stokes mismatch on anomalous 10: {}", rep.anomalous_10_stokes_berry_diff);
        assert!(rep.anomalous_10_stokes_pancharatnam_diff < 1e-6, "Bulk vs discrete Pancharatnam Stokes mismatch on anomalous 10: {}", rep.anomalous_10_stokes_pancharatnam_diff);
    }
}
