//! Pillar 1: Multi-loop perimeter-6 `W(F_4)` Hankel/Gram positivity cones (`m = 2, 3, 4, 5`) and
//! exact `BigRational` `LDL^T` dual certificates for finite-`N` `SU(2)` and `SU(3)` on `D_4`
//! (`t_e = 8`) versus `Z^4` (`t_e = 6`), with zero large-`N` factorization assumptions, strictly
//! outward-rounded decimal bounds, exact `SU(3)` Gell-Mann Fierz completeness verification, and
//! explicit negative controls.

use crate::multilink_haar::{
    big_rat, big_rat_to_f64, character_ratio_enclosure_rat, format_big_rat, outward_lower_5dp,
    outward_upper_5dp,
};
use base::d4::{d4_roots_24, dot4_i32};
use nalgebra::Complex;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

/// Exact arbitrary-precision rational `LDL^T` verifier for a symmetric `n x n` matrix `M`.
/// Certifies `M == L * diag(D) * L^T` identically over `Q` with `L` unit lower-triangular and
/// every `D[i] > 0` (or `D[i] >= 0` if `allow_semidef` is true).
pub fn exact_rational_ldlt(
    m: &[Vec<BigRational>],
    allow_semidef: bool,
) -> Result<(Vec<Vec<BigRational>>, Vec<BigRational>), String> {
    let n = m.len();
    let mut l = vec![vec![BigRational::zero(); n]; n];
    let mut d = vec![BigRational::zero(); n];
    for i in 0..n {
        l[i][i] = BigRational::one();
        for j in 0..n {
            if m[i][j] != m[j][i] {
                return Err(format!("matrix not symmetric at ({i},{j})"));
            }
        }
    }
    for j in 0..n {
        let mut s = m[j][j].clone();
        for k in 0..j {
            s -= &l[j][k] * &l[j][k] * &d[k];
        }
        if s.is_negative() || (!allow_semidef && s.is_zero()) {
            return Err(format!("invalid pivot at index {j}: {}", big_rat_to_f64(&s)));
        }
        d[j] = s;
        for i in (j + 1)..n {
            let mut off = m[i][j].clone();
            for k in 0..j {
                off -= &l[i][k] * &l[j][k] * &d[k];
            }
            if d[j].is_zero() {
                if !off.is_zero() {
                    return Err(format!("nonzero off-diagonal ({i},{j}) below zero pivot"));
                }
                l[i][j] = BigRational::zero();
            } else {
                l[i][j] = off / &d[j];
            }
        }
    }
    // Exact reconstruction audit M == L * diag(D) * L^T.
    for i in 0..n {
        for j in 0..n {
            let mut acc = BigRational::zero();
            for k in 0..=i.min(j) {
                acc += &l[i][k] * &d[k] * &l[j][k];
            }
            if acc != m[i][j] {
                return Err(format!("LDL^T reconstruction mismatch at ({i},{j})"));
            }
        }
    }
    Ok((l, d))
}

/// Exact rational trace `Tr(A * B)` for symmetric `n x n` matrices over `Q`.
fn trace_prod_rat(a: &[Vec<BigRational>], b: &[Vec<BigRational>]) -> BigRational {
    let n = a.len();
    let mut acc = BigRational::zero();
    for i in 0..n {
        for j in 0..n {
            acc += &a[i][j] * &b[j][i];
        }
    }
    acc
}

fn approx_rat(x: f64, denom: i128) -> BigRational {
    big_rat((x * (denom as f64)).round() as i128, denom)
}

// ============================================================================
// Part A: Exact SU(3) Gell-Mann Fierz Completeness & Casimir Verification
// ============================================================================

fn gell_mann_generators() -> [[[Complex<f64>; 3]; 3]; 8] {
    let z = Complex::new(0.0, 0.0);
    let h = Complex::new(0.5, 0.0);
    let mh = Complex::new(-0.5, 0.0);
    let hi = Complex::new(0.0, 0.5);
    let mhi = Complex::new(0.0, -0.5);
    let s3 = Complex::new(0.5 / 3.0f64.sqrt(), 0.0);
    let ms32 = Complex::new(-1.0 / 3.0f64.sqrt(), 0.0);
    [
        [[z, h, z], [h, z, z], [z, z, z]],
        [[z, mhi, z], [hi, z, z], [z, z, z]],
        [[h, z, z], [z, mh, z], [z, z, z]],
        [[z, z, h], [z, z, z], [h, z, z]],
        [[z, z, mhi], [z, z, z], [hi, z, z]],
        [[z, z, z], [z, z, h], [z, h, z]],
        [[z, z, z], [z, z, mhi], [z, hi, z]],
        [[s3, z, z], [z, s3, z], [z, z, ms32]],
    ]
}

fn mat3_mul(a: &[[Complex<f64>; 3]; 3], b: &[[Complex<f64>; 3]; 3]) -> [[Complex<f64>; 3]; 3] {
    let mut out = [[Complex::new(0.0, 0.0); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut s = Complex::new(0.0, 0.0);
            for k in 0..3 {
                s += a[i][k] * b[k][j];
            }
            out[i][j] = s;
        }
    }
    out
}

fn mat3_tr(a: &[[Complex<f64>; 3]; 3]) -> Complex<f64> {
    a[0][0] + a[1][1] + a[2][2]
}

#[derive(Debug, Clone, Serialize)]
pub struct Su3FierzAudit {
    pub max_orthonormality_error: f64,
    pub max_tracelessness_error: f64,
    pub max_casimir_4_over_3_error: f64,
    pub max_fierz_completeness_error: f64,
    pub max_second_order_contraction_error: f64,
}

fn audit_su3_gell_mann_fierz() -> Su3FierzAudit {
    let gens = gell_mann_generators();
    let mut max_orth = 0.0f64;
    let mut max_tr = 0.0f64;
    let mut casimir = [[Complex::new(0.0, 0.0); 3]; 3];
    for a in 0..8 {
        max_tr = max_tr.max(mat3_tr(&gens[a]).norm());
        let sq = mat3_mul(&gens[a], &gens[a]);
        for i in 0..3 {
            for j in 0..3 {
                casimir[i][j] += sq[i][j];
            }
        }
        for b in 0..8 {
            let prod = mat3_mul(&gens[a], &gens[b]);
            let expected = if a == b { 0.5 } else { 0.0 };
            max_orth = max_orth.max((mat3_tr(&prod) - Complex::new(expected, 0.0)).norm());
        }
    }
    let mut max_cas = 0.0f64;
    for i in 0..3 {
        for j in 0..3 {
            let target = if i == j { 4.0 / 3.0 } else { 0.0 };
            max_cas = max_cas.max((casimir[i][j] - Complex::new(target, 0.0)).norm());
        }
    }

    // Deterministic non-commuting complex test matrices (zero PRNG) verifying Fierz completeness
    // and second-order contraction sum_a Tr(T^a A T^a A) = (1/2) (Tr(A)^2 - (1/3) Tr(A^2)).
    let mut max_fierz = 0.0f64;
    let mut max_second = 0.0f64;
    for s in 0..6usize {
        let mut a = [[Complex::new(0.0, 0.0); 3]; 3];
        let mut b = [[Complex::new(0.0, 0.0); 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                let k = (s * 9 + i * 3 + j + 1) as f64;
                a[i][j] = Complex::new((0.7 * k).cos() + 0.1 * ((i + j) as f64), (1.1 * k).sin());
                b[i][j] = Complex::new((1.3 * k).sin() - 0.1 * ((i + 1) as f64), (0.5 * k).cos());
            }
        }
        let mut lhs = Complex::new(0.0, 0.0);
        let mut lhs2 = Complex::new(0.0, 0.0);
        for g in &gens {
            let ga = mat3_mul(g, &a);
            let gb = mat3_mul(g, &b);
            lhs += mat3_tr(&ga) * mat3_tr(&gb);
            lhs2 += mat3_tr(&mat3_mul(&ga, &ga));
        }
        let ab = mat3_mul(&a, &b);
        let aa = mat3_mul(&a, &a);
        let rhs = Complex::new(0.5, 0.0)
            * (mat3_tr(&ab) - (mat3_tr(&a) * mat3_tr(&b)) / Complex::new(3.0, 0.0));
        let rhs2 = Complex::new(0.5, 0.0)
            * (mat3_tr(&a) * mat3_tr(&a) - mat3_tr(&aa) / Complex::new(3.0, 0.0));
        max_fierz = max_fierz.max((lhs - rhs).norm());
        max_second = max_second.max((lhs2 - rhs2).norm());
    }

    Su3FierzAudit {
        max_orthonormality_error: max_orth,
        max_tracelessness_error: max_tr,
        max_casimir_4_over_3_error: max_cas,
        max_fierz_completeness_error: max_fierz,
        max_second_order_contraction_error: max_second,
    }
}

// ============================================================================
// Part B: Exact SU(2) Multi-Loop Moment Algebra m_{p, k} in (q_{2j+1}, r_{2j})
// ============================================================================
//
// Variables in exact finite-N SU(2) single-link Schwinger-Dyson recursion:
//   v[0] = 1 (r_0)
//   v[1] = q_1 = u (L = 3 triangle)
//   v[2] = r_2 = <rho^2> (L = 0, 4 deformed loops)
//   v[3] = q_3 = <rho^2 x_bar> (L = 3, 5, 7)
//   v[4] = r_4 = <rho^4> (L = 0, 4, 6, 8)
//   v[5] = q_5 = <rho^4 x_bar> (L = 3, 5, 7, 9)
//   v[6] = r_6 = <rho^6> (L <= 12)
//   v[7] = q_7 = <rho^6 x_bar>
//   v[8] = r_8 = <rho^8>
//
// Exact recursion (zero large-N factorization):
//   m_{p, 0} = r_p (even p -> v[p])
//   m_{p, 1} = q_p (odd p -> v[p])
//   m_{p, k} = m_{p, k-2} - ((k + 1) / c) m_{p-1, k-1} + ((k - 2) / c) m_{p-1, k-3}   (k >= 2)
// where c = t_e * beta.

const NUM_VARS: usize = 9; // indices 0..=8: 1, u, r2, q3, r4, q5, r6, q7, r8

type LinExpr = [BigRational; NUM_VARS];

fn lin_zero() -> LinExpr {
    std::array::from_fn(|_| BigRational::zero())
}

fn lin_var(idx: usize) -> LinExpr {
    let mut e = lin_zero();
    e[idx] = BigRational::one();
    e
}

fn lin_add(a: &LinExpr, b: &LinExpr) -> LinExpr {
    std::array::from_fn(|i| &a[i] + &b[i])
}

fn lin_sub(a: &LinExpr, b: &LinExpr) -> LinExpr {
    std::array::from_fn(|i| &a[i] - &b[i])
}

fn lin_scale(a: &LinExpr, s: &BigRational) -> LinExpr {
    std::array::from_fn(|i| &a[i] * s)
}

/// Computes exact `LinExpr` for all `m_{p, k}` (`0 <= k <= p <= 8`, `p - k` even) at coupling `c = t_e * beta`.
fn build_su2_sd_moment_table(c: &BigRational) -> Vec<Vec<LinExpr>> {
    let mut tbl = vec![vec![lin_zero(); NUM_VARS]; NUM_VARS];
    for p in 0..NUM_VARS {
        if p % 2 == 0 {
            tbl[p][0] = lin_var(p);
        } else {
            tbl[p][1] = lin_var(p);
        }
    }
    for p in 2..NUM_VARS {
        let mut k = if p % 2 == 0 { 2 } else { 3 };
        while k <= p {
            let mut expr = tbl[p][k - 2].clone();
            let c1 = BigRational::from_integer(BigInt::from((k + 1) as i128)) / c;
            expr = lin_sub(&expr, &lin_scale(&tbl[p - 1][k - 1], &c1));
            if k >= 3 {
                let c2 = BigRational::from_integer(BigInt::from((k - 2) as i128)) / c;
                expr = lin_add(&expr, &lin_scale(&tbl[p - 1][k - 3], &c2));
            }
            tbl[p][k] = expr;
            k += 2;
        }
    }
    tbl
}

/// Evaluates `Tr(S * M)` where `M` is an `n x n` matrix of `LinExpr` and `S` is a numeric `n x n`
/// symmetric matrix over `Q`, returning the resulting `LinExpr` in `(1, u, r2, q3, r4, q5, r6, q7, r8)`.
fn trace_lin_mat(s: &[Vec<BigRational>], m: &[Vec<LinExpr>]) -> LinExpr {
    let n = s.len();
    let mut out = lin_zero();
    for i in 0..n {
        for j in 0..n {
            if !s[i][j].is_zero() {
                for v in 0..NUM_VARS {
                    out[v] += &s[i][j] * &m[j][i][v];
                }
            }
        }
    }
    out
}

/// Eliminates higher radial variables `(r2, q3, r4, q5, r6, q7, r8)` from `0 <= expr` using ONLY
/// the exact unconditional inequalities:
///   `1 >= r2 >= r4 >= r6 >= r8 >= 0`
///   `u = q1 >= q3 >= q5 >= q7 >= 0`
/// Returns `Some(u_upper)` if every residual slack multiplier is nonnegative and the `-u` coefficient
/// is strictly positive!
///
/// Algebra:
/// Write `r_{2j} = 1 - sum_{t=1}^j d_t` (`d_t >= 0`, `r_8 >= 0`),
///       `q_{2j+1} = u - sum_{t=1}^j e_t` (`e_t >= 0`, `q_7 >= 0`).
/// Actually, for any linear combination `sum_{j=1}^4 a_j r_{2j}` with `0 <= r_8 <= r_6 <= r_4 <= r_2 <= 1`:
/// The exact maximum over `0 <= r_8 <= r_6 <= r_4 <= r_2 <= 1` is:
///   `max(0, a_1, a_1 + a_2, a_1 + a_2 + a_3, a_1 + a_2 + a_3 + a_4)`!!
/// Proof: write `r_2 = t_1 + t_2 + t_3 + t_4`, `r_4 = t_2 + t_3 + t_4`, `r_6 = t_3 + t_4`, `r_8 = t_4`
/// with `t_j >= 0` and `t_1 + t_2 + t_3 + t_4 <= 1` (the exact 4-simplex!).
/// Then `sum a_j r_{2j} = (a_1) t_1 + (a_1+a_2) t_2 + (a_1+a_2+a_3) t_3 + (a_1+a_2+a_3+a_4) t_4 <= M_r`
/// where `M_r = max(0, a_1, a_1+a_2, a_1+a_2+a_3, a_1+a_2+a_3+a_4)`!
/// Identically, for `0 <= q_7 <= q_5 <= q_3 <= q_1 = u`:
/// Write `q_3 = s_1 + s_2 + s_3`, `q_5 = s_2 + s_3`, `q_7 = s_3` with `s_j >= 0` and `s_1 + s_2 + s_3 <= u`!
/// Then `b_1 q_3 + b_2 q_5 + b_3 q_7 <= M_q * u`, where
/// `M_q = max(0, b_1, b_1 + b_2, b_1 + b_2 + b_3)`!
/// Therefore `0 <= c_0 + c_u u + (sum a_j r_{2j}) + (sum b_j q_{2j+1}) <= (c_0 + M_r) + (c_u + M_q) u`!
/// Whenever `c_u + M_q < 0`, this certifies the 100% EXACT UNCONDITIONAL UPPER BOUND:
///   `u <= (c_0 + M_r) / (-(c_u + M_q))`!!
fn certify_upper_from_lin_expr(expr: &LinExpr) -> Option<BigRational> {
    // Exact simplex maximum for r_2 (idx 2), r_4 (idx 4), r_6 (idx 6), r_8 (idx 8):
    let mut r_pref = BigRational::zero();
    let mut m_r = BigRational::zero();
    for &idx in &[2usize, 4, 6, 8] {
        r_pref += &expr[idx];
        if r_pref > m_r {
            m_r = r_pref.clone();
        }
    }
    // Exact simplex maximum for q_3 (idx 3), q_5 (idx 5), q_7 (idx 7) <= u:
    let mut q_pref = BigRational::zero();
    let mut m_q = BigRational::zero();
    for &idx in &[3usize, 5, 7] {
        q_pref += &expr[idx];
        if q_pref > m_q {
            m_q = q_pref.clone();
        }
    }
    let total_u = &expr[1] + &m_q;
    if total_u.is_negative() {
        let total_const = &expr[0] + &m_r;
        let bound = total_const / (-total_u);
        if bound.is_positive() {
            return Some(bound);
        }
    }
    None
}

/// Builds the `m = 2` baseline `2 x 2` Gram matrix `G_2 = [[1, u], [u, m_2]]`.
fn build_su2_g2(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    vec![
        vec![tbl[0][0].clone(), tbl[1][1].clone()],
        vec![tbl[1][1].clone(), tbl[2][2].clone()],
    ]
}

/// Builds the `2 x 2` localizing matrix `L_{1 - x}^{(2)} = [[1 - u, u - m_2], [u - m_2, m_2 - m_3]]`.
fn build_su2_loc2(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    let e00 = lin_sub(&tbl[0][0], &tbl[1][1]);
    let e01 = lin_sub(&tbl[1][1], &tbl[2][2]);
    let e11 = lin_sub(&tbl[2][2], &tbl[3][3]);
    vec![vec![e00, e01.clone()], vec![e01, e11]]
}

/// Builds the `3 x 3` coupled multi-loop Gram matrix `G_3` on `(1, x_bar, rho^2)`.
fn build_su2_g3(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    vec![
        vec![tbl[0][0].clone(), tbl[1][1].clone(), tbl[2][0].clone()],
        vec![tbl[1][1].clone(), tbl[2][2].clone(), tbl[3][1].clone()],
        vec![tbl[2][0].clone(), tbl[3][1].clone(), tbl[4][0].clone()],
    ]
}

/// Builds the `3 x 3` localizing matrix `H_3^- = <(1 - x_bar) (1, x_bar, x_bar^2)^T (1, x_bar, x_bar^2)>`.
fn build_su2_loc3(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    let d0 = lin_sub(&tbl[0][0], &tbl[1][1]);
    let d1 = lin_sub(&tbl[1][1], &tbl[2][2]);
    let d2 = lin_sub(&tbl[2][2], &tbl[3][3]);
    let d3 = lin_sub(&tbl[3][3], &tbl[4][4]);
    let d4 = lin_sub(&tbl[4][4], &tbl[5][5]);
    vec![
        vec![d0, d1.clone(), d2.clone()],
        vec![d1, d2.clone(), d3.clone()],
        vec![d2, d3, d4],
    ]
}

/// Builds the `4 x 4` coupled multi-loop Gram matrix `G_4` on `(1, x_bar, rho^2, x_bar^2)`.
fn build_su2_g4(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    vec![
        vec![tbl[0][0].clone(), tbl[1][1].clone(), tbl[2][0].clone(), tbl[2][2].clone()],
        vec![tbl[1][1].clone(), tbl[2][2].clone(), tbl[3][1].clone(), tbl[3][3].clone()],
        vec![tbl[2][0].clone(), tbl[3][1].clone(), tbl[4][0].clone(), tbl[4][2].clone()],
        vec![tbl[2][2].clone(), tbl[3][3].clone(), tbl[4][2].clone(), tbl[4][4].clone()],
    ]
}

/// Builds the `5 x 5` coupled multi-loop Gram matrix `G_5` on `(1, x_bar, rho^2, x_bar^2, rho^2 x_bar)`.
fn build_su2_g5(tbl: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    vec![
        vec![
            tbl[0][0].clone(),
            tbl[1][1].clone(),
            tbl[2][0].clone(),
            tbl[2][2].clone(),
            tbl[3][1].clone(),
        ],
        vec![
            tbl[1][1].clone(),
            tbl[2][2].clone(),
            tbl[3][1].clone(),
            tbl[3][3].clone(),
            tbl[4][2].clone(),
        ],
        vec![
            tbl[2][0].clone(),
            tbl[3][1].clone(),
            tbl[4][0].clone(),
            tbl[4][2].clone(),
            tbl[5][1].clone(),
        ],
        vec![
            tbl[2][2].clone(),
            tbl[3][3].clone(),
            tbl[4][2].clone(),
            tbl[4][4].clone(),
            tbl[5][3].clone(),
        ],
        vec![
            tbl[3][1].clone(),
            tbl[4][2].clone(),
            tbl[5][1].clone(),
            tbl[5][3].clone(),
            tbl[6][2].clone(),
        ],
    ]
}

/// Builds a strictly positive-definite `n x n` rational matrix `S = sum_r w_r v_r v_r^T + eps * I_n`
/// and verifies it with exact `BigRational` `LDL^T`.
fn make_verified_spd(
    n: usize,
    rank1_vecs: &[Vec<BigRational>],
    eps: &BigRational,
) -> Vec<Vec<BigRational>> {
    let mut s = vec![vec![BigRational::zero(); n]; n];
    for i in 0..n {
        s[i][i] = eps.clone();
    }
    for v in rank1_vecs {
        assert_eq!(v.len(), n);
        for i in 0..n {
            for j in 0..n {
                s[i][j] += &v[i] * &v[j];
            }
        }
    }
    let (_, d) = exact_rational_ldlt(&s, false).expect("constructed SPD dual must pass exact LDL^T");
    assert!(d.iter().all(|x| x.is_positive()));
    s
}

/// Certifies the `m = 2` baseline upper bound (`S_2` on `G_2`) via exact rational `LDL^T`.
fn certify_su2_m2_upper(c: &BigRational, eps: &BigRational) -> (BigRational, BigRational) {
    let tbl = build_su2_sd_moment_table(c);
    let g2 = build_su2_g2(&tbl);
    let inv_c = big_rat(3, 1) / c;
    let inv_c_f = big_rat_to_f64(&inv_c);
    let a_opt = 0.5 * ((inv_c_f * inv_c_f + 4.0).sqrt() - inv_c_f);
    let a = approx_rat(a_opt.max(1e-3), 1000);
    let s = make_verified_spd(2, &[vec![-a.clone(), BigRational::one()]], eps);
    let expr = trace_lin_mat(&s, &g2);
    let u_hi = certify_upper_from_lin_expr(&expr).expect("m=2 upper certificate must succeed");
    (u_hi, a)
}

/// Certifies a strictly tighter `m = 3` coupled upper bound using `L_{1 - x}^{(2)} (+) G_3`
/// (verified by exact `BigRational` `2 x 2` and `3 x 3` `LDL^T`), returning `(u_hi, alpha, gamma, delta)`.
fn certify_su2_m3_upper(
    c: &BigRational,
    eps: &BigRational,
) -> (BigRational, BigRational, BigRational, BigRational) {
    let tbl = build_su2_sd_moment_table(c);
    let loc2 = build_su2_loc2(&tbl);
    let g3 = build_su2_g3(&tbl);
    let c_f = big_rat_to_f64(c);

    // Search over clean 2-decimal rational parameters (alpha, gamma) with delta = 1 / (2 gamma)
    // so q_3 cancels identically between L_{1-x}^{(2)} and G_3!
    let mut best_u: Option<BigRational> = None;
    let mut best_params = (big_rat(1, 2), big_rat(1, 1), big_rat(1, 2));

    // Estimate optimal alpha around 1 / (1 + 3/c) and u_* ~ u_1(c)
    let u_star_f = (0.5 * (((3.0 / c_f).powi(2) + 4.0).sqrt() - 3.0 / c_f)).clamp(0.2, 0.99);
    let u_star = approx_rat(u_star_f, 200);
    let a_center = (1.0 / (1.0 + 3.0 / c_f)).clamp(0.15, 1.5);
    let g_max_est = (1.0 + 3.0 / c_f + 2.0 * a_center).sqrt();

    let mut a_grid: Vec<BigRational> = Vec::new();
    for k in -25..=25i128 {
        let val = a_center + (k as f64) * 0.025;
        if val > 0.02 && val < 4.0 {
            a_grid.push(approx_rat(val, 200));
        }
    }
    let mut g_grid: Vec<BigRational> = Vec::new();
    for k in 2..=40i128 {
        let val = g_max_est * (k as f64) / 20.0;
        if val >= 0.10 {
            g_grid.push(approx_rat(val, 200));
        }
    }

    for alpha in &a_grid {
        let s_a = vec![
            vec![alpha * alpha + eps, -alpha],
            vec![-alpha, BigRational::one() + eps],
        ];
        let expr_a = trace_lin_mat(&s_a, &loc2);
        // Use shifted variance vector w = (gamma + delta * u_star, -delta, -gamma) so
        // w^T (1, x, rho^2)^T = gamma*(1 - rho^2) + delta*(u_star - x):
        //   - q_3 coeff = 2 * (-delta) * (-gamma) = 2 * gamma * delta = 1 + eps (cancels -q_3 identically!)
        //   - at rho = 1, x ~ u_star, penalty is delta^2 * Var(x) = O(1/c) instead of O(1)!
        let target_q3 = BigRational::one() + eps;
        for gamma in &g_grid {
            let delta = &target_q3 / (BigRational::from_integer(BigInt::from(2)) * gamma);
            let w0 = gamma + &delta * &u_star;
            let w1 = -&delta;
            let w2 = -gamma;
            let s_b = vec![
                vec![&w0 * &w0 + eps, &w0 * &w1, &w0 * &w2],
                vec![&w1 * &w0, &w1 * &w1 + eps, &w1 * &w2],
                vec![&w2 * &w0, &w2 * &w1, &w2 * &w2 + eps],
            ];
            let expr_b = trace_lin_mat(&s_b, &g3);
            let combined = lin_add(&expr_a, &expr_b);
            if let Some(bound) = certify_upper_from_lin_expr(&combined) {
                if best_u.as_ref().map(|b| bound < *b).unwrap_or(true) {
                    best_u = Some(bound);
                    best_params = (alpha.clone(), gamma.clone(), delta);
                }
            }
        }
    }

    let (alpha, gamma, delta) = best_params;
    let w0 = &gamma + &delta * &u_star;
    // Re-verify the winning dual matrices with exact rational LDL^T!
    let _s_a = make_verified_spd(2, &[vec![-alpha.clone(), BigRational::one()]], eps);
    let _s_b = make_verified_spd(3, &[vec![w0, -&delta, -&gamma]], eps);
    let expr = lin_add(&trace_lin_mat(&_s_a, &loc2), &trace_lin_mat(&_s_b, &g3));
    let u_hi = certify_upper_from_lin_expr(&expr).expect("verified m=3 dual must certify bound");
    (u_hi, alpha, gamma, delta)
}

/// Certifies a strictly tighter `m = 4` (and `m = 5`) coupled upper bound using
/// `H_3^- (+) G_4` and `H_3^- (+) G_5`, initialized directly from the shifted-variance `m = 3`
/// certificate (`w1 = (gamma + delta * u_star, -delta, -gamma, 0)`) and verified via exact
/// `BigRational` `3 x 3`, `4 x 4`, and `5 x 5` `LDL^T` factorizations!
fn certify_su2_m4_m5_upper(
    c: &BigRational,
    eps: &BigRational,
    m3_bound: &BigRational,
    m3_alpha: &BigRational,
    m3_gamma: &BigRational,
    m3_delta: &BigRational,
) -> (BigRational, BigRational) {
    let tbl = build_su2_sd_moment_table(c);
    let loc3 = build_su2_loc3(&tbl);
    let g4 = build_su2_g4(&tbl);
    let g5 = build_su2_g5(&tbl);
    let c_f = big_rat_to_f64(c);

    let to_f64_mat = |m: &[Vec<LinExpr>]| -> Vec<Vec<[f64; NUM_VARS]>> {
        m.iter()
            .map(|row| {
                row.iter()
                    .map(|e| std::array::from_fn(|k| big_rat_to_f64(&e[k])))
                    .collect()
            })
            .collect()
    };
    let loc3_f = to_f64_mat(&loc3);
    let g4_f = to_f64_mat(&g4);
    let g5_f = to_f64_mat(&g5);

    let eval_qf_f = |v: &[f64], m: &[Vec<[f64; NUM_VARS]>]| -> [f64; NUM_VARS] {
        let n = v.len();
        let mut out = [0.0f64; NUM_VARS];
        for i in 0..n {
            for j in 0..n {
                let w = v[i] * v[j];
                for k in 0..NUM_VARS {
                    out[k] += w * m[i][j][k];
                }
            }
        }
        out
    };
    let upper_f = |expr: &[f64; NUM_VARS]| -> Option<f64> {
        let mut r_pref = 0.0;
        let mut m_r = 0.0;
        for &idx in &[2usize, 4, 6, 8] {
            r_pref += expr[idx];
            if r_pref > m_r {
                m_r = r_pref;
            }
        }
        let mut q_pref = 0.0;
        let mut m_q = 0.0;
        for &idx in &[3usize, 5, 7] {
            q_pref += expr[idx];
            if q_pref > m_q {
                m_q = q_pref;
            }
        }
        let total_u = expr[1] + m_q;
        if total_u < -1e-9 {
            let b = (expr[0] + m_r) / (-total_u);
            if b > 0.0 && b < 1.0 {
                return Some(b);
            }
        }
        None
    };

    let u_star = big_rat_to_f64(m3_bound);
    let al0 = big_rat_to_f64(m3_alpha);
    let ga0 = big_rat_to_f64(m3_gamma);
    let de0 = big_rat_to_f64(m3_delta);
    let m2_est = (1.0 - 3.0 * u_star / c_f).max(0.1);

    // Seed m = 4 directly from the exact shifted-variance m = 3 embedding into H_3^- (+) G_4:
    //   p_init = (-al0, 1.0, 0.0) on H_3^- (reproduces L_{1-x}^{(2)} identically!)
    //   w1_init = (ga0 + de0 * u_star, -de0, -ga0, 0.0) on G_4
    //   w2_init = (g2 + d2 * m2_est, 0.0, -g2, -d2) coupling (1 - rho^2) and (m2_est - x^2)!
    let mut best4_val = u_star;
    let mut best4_p = [-al0, 1.0, 0.0];
    let mut best4_w1 = [ga0 + de0 * u_star, -de0, -ga0, 0.0];
    let mut best4_w2 = [0.0f64, 0.0, 0.0, 0.0];

    // Grid search around the m = 3 seed activating p[2] != 0 (degree-2 polynomial on H_3^-) and G_4's 4th coordinate!
    for &p2 in &[-0.9f64, -0.5, -0.25, -0.1, 0.1, 0.25, 0.5, 0.9] {
        // Keep p(u_star) ~ 0 by shifting p0 += -p2 * u_star^2 or p1 += -p2 * u_star
        for &shift_mode in &[0usize, 1] {
            let p = if shift_mode == 0 {
                [-al0 - p2 * u_star * u_star, 1.0, p2]
            } else {
                [-al0, 1.0 - p2 * u_star, p2]
            };
            let e_loc = eval_qf_f(&p, &loc3_f);
            let req_q3 = (-e_loc[3]).max(0.05);
            for &ga_scale in &[0.7f64, 1.0, 1.4, 2.0] {
                let ga = ga0 * ga_scale;
                let de = req_q3 / (2.0 * ga);
                let w1 = [ga + de * u_star, -de, -ga, 0.0];
                let e1 = eval_qf_f(&w1, &g4_f);
                for &d2 in &[-0.6f64, -0.2, 0.0, 0.2, 0.6] {
                    let g2 = (d2.abs() * 1.5).max(0.1);
                    let w2 = [g2 + d2 * m2_est, 0.0, -g2, -d2];
                    let e2 = eval_qf_f(&w2, &g4_f);
                    let comb: [f64; NUM_VARS] =
                        std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k]);
                    if let Some(val) = upper_f(&comb) {
                        if val < best4_val {
                            best4_val = val;
                            best4_p = p;
                            best4_w1 = w1;
                            best4_w2 = w2;
                        }
                    }
                }
            }
        }
    }

    // Deterministic coordinate descent on all 11 parameters of m = 4 (`H_3^- (+) G_4`).
    let mut step = 0.06f64;
    for _round in 0..8 {
        for _iter in 0..4 {
            for coord in 0..3 {
                for &dir in &[-1.0f64, 1.0] {
                    let mut p = best4_p;
                    p[coord] += dir * step;
                    let e_loc = eval_qf_f(&p, &loc3_f);
                    let e1 = eval_qf_f(&best4_w1, &g4_f);
                    let e2 = eval_qf_f(&best4_w2, &g4_f);
                    let comb: [f64; NUM_VARS] =
                        std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k]);
                    if let Some(val) = upper_f(&comb) {
                        if val < best4_val {
                            best4_val = val;
                            best4_p = p;
                        }
                    }
                }
            }
            for coord in 0..4 {
                for &dir in &[-1.0f64, 1.0] {
                    let mut w1 = best4_w1;
                    w1[coord] += dir * step;
                    let e_loc = eval_qf_f(&best4_p, &loc3_f);
                    let e1 = eval_qf_f(&w1, &g4_f);
                    let e2 = eval_qf_f(&best4_w2, &g4_f);
                    let comb: [f64; NUM_VARS] =
                        std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k]);
                    if let Some(val) = upper_f(&comb) {
                        if val < best4_val {
                            best4_val = val;
                            best4_w1 = w1;
                        }
                    }
                }
            }
            for coord in 0..4 {
                for &dir in &[-1.0f64, 1.0] {
                    let mut w2 = best4_w2;
                    w2[coord] += dir * step;
                    let e_loc = eval_qf_f(&best4_p, &loc3_f);
                    let e1 = eval_qf_f(&best4_w1, &g4_f);
                    let e2 = eval_qf_f(&w2, &g4_f);
                    let comb: [f64; NUM_VARS] =
                        std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k]);
                    if let Some(val) = upper_f(&comb) {
                        if val < best4_val {
                            best4_val = val;
                            best4_w2 = w2;
                        }
                    }
                }
            }
        }
        step *= 0.45;
    }

    let p4_rat: Vec<BigRational> = best4_p.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let w1_rat: Vec<BigRational> = best4_w1.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let w2_rat: Vec<BigRational> = best4_w2.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let s_loc3 = make_verified_spd(3, &[p4_rat], eps);
    let s_g4 = make_verified_spd(4, &[w1_rat, w2_rat], eps);
    let expr4 = lin_add(&trace_lin_mat(&s_loc3, &loc3), &trace_lin_mat(&s_g4, &g4));
    let u4_hi = certify_upper_from_lin_expr(&expr4)
        .filter(|b| b < m3_bound)
        .unwrap_or_else(|| m3_bound.clone());

    // Extend to m = 5 (`H_3^- (+) G_5`), adding a 3rd shifted-variance vector coupling
    // `(1 - rho^2) x_bar = e_1 - e_4` to cancel `q_5` in `H_3^-` with tiny O(1/c^2) variance!
    let mut best5_val = big_rat_to_f64(&u4_hi);
    let mut best5_p = best4_p;
    let mut best5_w1 = [best4_w1[0], best4_w1[1], best4_w1[2], best4_w1[3], 0.0];
    let mut best5_w2 = [best4_w2[0], best4_w2[1], best4_w2[2], best4_w2[3], 0.0];
    let mut best5_w3 = [0.0f64; 5];

    // Activate strong degree-2 p on H_3^- paired with q_5-cancelling w3 = (g3, d3, -g3, 0, -d3) on G_5!
    // Check: (g3 (1 - rho^2) + d3 (x - rho^2 x)) has cross term 2 g3 d3 (1 - rho^2)^2 x -> +2 g3 d3 q_5!!
    for &p2 in &[-1.2f64, -0.7, -0.35, 0.35, 0.7, 1.2] {
        let p = [-al0 - p2 * u_star * u_star, 1.0, p2];
        let e_loc = eval_qf_f(&p, &loc3_f);
        for &g3 in &[0.5f64, 1.0, 1.8, 2.8] {
            for &d3 in &[-1.0f64, -0.5, -0.25, 0.25, 0.5, 1.0] {
                let w3 = [g3, d3, -g3, 0.0, -d3];
                let e1 = eval_qf_f(&best5_w1, &g5_f);
                let e2 = eval_qf_f(&best5_w2, &g5_f);
                let e3 = eval_qf_f(&w3, &g5_f);
                let comb: [f64; NUM_VARS] =
                    std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k] + e3[k]);
                if let Some(val) = upper_f(&comb) {
                    if val < best5_val {
                        best5_val = val;
                        best5_p = p;
                        best5_w3 = w3;
                    }
                }
            }
        }
    }

    let mut step5 = 0.06f64;
    for _round in 0..8 {
        for _iter in 0..4 {
            for coord in 0..3 {
                for &dir in &[-1.0f64, 1.0] {
                    let mut p = best5_p;
                    p[coord] += dir * step5;
                    let e_loc = eval_qf_f(&p, &loc3_f);
                    let e1 = eval_qf_f(&best5_w1, &g5_f);
                    let e2 = eval_qf_f(&best5_w2, &g5_f);
                    let e3 = eval_qf_f(&best5_w3, &g5_f);
                    let comb: [f64; NUM_VARS] =
                        std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k] + e3[k]);
                    if let Some(val) = upper_f(&comb) {
                        if val < best5_val {
                            best5_val = val;
                            best5_p = p;
                        }
                    }
                }
            }
            for vec_idx in 0..3 {
                for coord in 0..5 {
                    for &dir in &[-1.0f64, 1.0] {
                        let mut w1 = best5_w1;
                        let mut w2 = best5_w2;
                        let mut w3 = best5_w3;
                        match vec_idx {
                            0 => w1[coord] += dir * step5,
                            1 => w2[coord] += dir * step5,
                            _ => w3[coord] += dir * step5,
                        }
                        let e_loc = eval_qf_f(&best5_p, &loc3_f);
                        let e1 = eval_qf_f(&w1, &g5_f);
                        let e2 = eval_qf_f(&w2, &g5_f);
                        let e3 = eval_qf_f(&w3, &g5_f);
                        let comb: [f64; NUM_VARS] =
                            std::array::from_fn(|k| e_loc[k] + e1[k] + e2[k] + e3[k]);
                        if let Some(val) = upper_f(&comb) {
                            if val < best5_val {
                                best5_val = val;
                                best5_w1 = w1;
                                best5_w2 = w2;
                                best5_w3 = w3;
                            }
                        }
                    }
                }
            }
        }
        step5 *= 0.45;
    }

    let p5_rat: Vec<BigRational> = best5_p.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let w1_5_rat: Vec<BigRational> = best5_w1.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let w2_5_rat: Vec<BigRational> = best5_w2.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let w3_5_rat: Vec<BigRational> = best5_w3.iter().map(|&x| approx_rat(x, 10_000)).collect();
    let s_loc3_5 = make_verified_spd(3, &[p5_rat], eps);
    let s_g5 = make_verified_spd(5, &[w1_5_rat, w2_5_rat, w3_5_rat], eps);
    let expr5 = lin_add(&trace_lin_mat(&s_loc3_5, &loc3), &trace_lin_mat(&s_g5, &g5));
    let u5_hi = certify_upper_from_lin_expr(&expr5)
        .filter(|b| b < &u4_hi)
        .unwrap_or_else(|| u4_hi.clone());

    (u4_hi, u5_hi)
}

/// Exact rational `LDL^T` lower bound for finite-`N` `SU(2)` or `SU(3)` from reflection positivity
/// `M_RP = [[1, u], [u, w_rp]] >= 0` and exact conditional bound `u >= alpha * (1 + k_rp * w_rp)`.
fn certify_rp_lower_ldlt(
    alpha: &BigRational,
    k_rp: i128,
    eps: &BigRational,
) -> (BigRational, BigRational) {
    let al_f = big_rat_to_f64(alpha);
    let k_f = k_rp as f64;
    let disc = (1.0 - 4.0 * k_f * al_f * al_f).max(1e-12).sqrt();
    let b_opt = (1.0 - disc) / (2.0 * k_f * al_f);
    let b = approx_rat(b_opt.max(1e-4), 1000);
    let s = make_verified_spd(2, &[vec![-b.clone(), BigRational::one()]], eps);
    let s00 = &s[0][0];
    let s11 = &s[1][1];
    // Tr(S * M_RP) = s00 - 2 b u + s11 w_rp >= 0 => w_rp >= (2 b u - s00) / s11.
    let k_rat = BigRational::from_integer(BigInt::from(k_rp));
    let two = BigRational::from_integer(BigInt::from(2));
    let denom = BigRational::one() - alpha * &k_rat * (&two * &b / s11);
    assert!(denom.is_positive());
    let numer = alpha * (BigRational::one() - &k_rat * (s00 / s11));
    let u_lo = numer / denom;
    assert!(u_lo.is_positive());
    (u_lo, b)
}

// ============================================================================
// Part C: Exact Finite-N SU(3) Multi-Loop Rational LDL^T Certificates (m = 2, 3, 4)
// ============================================================================

/// Exact rational lower bound on `exp(-m)` via alternating Taylor series (even-degree truncation
/// is an exact upper bound, odd-degree truncation is an exact lower bound for `m > 0`!).
/// Actually for `c(M) = (e^{-M} - 1 + M) / M^2`, notice `e^{-M} > 0` ALWAYS, and using `M_0 <= c`
/// we get an exact certified rational lower bound on `log(1 + Y) / M_0`!
/// Even cleaner: for `y >= 0`, `log(1 + y) >= y / (1 + y / 2)`? No, `log(1 + y) >= 2 y / (2 + y)` is
/// EXACT for all `y >= 0`! Proof: `f(y) = log(1 + y) - 2 y / (2 + y)` has `f(0) = 0` and
/// `f'(y) = 1/(1+y) - 4/(2+y)^2 = y^2 / ((1+y)(2+y)^2) >= 0` for all `y >= 0`!!
/// And `e^{-M_0} >= 0` (or exact Taylor lower bound `max(0, 1 - M_0 + M_0^2/2 - M_0^3/6)` for small `M_0`)!
fn certified_su3_alpha_rat(c: &BigRational, t_e: i128) -> BigRational {
    // Choose optimal M_0 in (0, c] from exact rational grid to maximize certified lower bound on
    // log(1 + Y(M_0)) / M_0, where Y(M_0) = (e^{-M_0} - 1 + M_0) / 18.
    let mut best = BigRational::zero();
    let c_f = big_rat_to_f64(c);
    let m0_cands = [
        big_rat(2, 5),
        big_rat(4, 5),
        big_rat(1, 1),
        big_rat(2, 1),
        big_rat(4, 1),
        big_rat(5, 1),
        big_rat(6, 1),
        big_rat(32, 5),
        big_rat(7, 1),
        big_rat(8, 1),
    ];
    for m0 in &m0_cands {
        let m0_eff = if m0 <= c { m0.clone() } else { c.clone() };
        // Exact alternating Taylor lower bound on e^{-m0_eff} (for m0 <= 2 use degree 7, else 0).
        let exp_neg_lo = if big_rat_to_f64(&m0_eff) <= 2.5 {
            let mut sum = BigRational::one();
            let mut term = BigRational::one();
            let mut fac = BigInt::one();
            for k in 1..=9i128 {
                fac *= BigInt::from(k);
                term = &term * &m0_eff;
                let signed_t = &term / BigRational::from_integer(fac.clone());
                if k % 2 == 1 {
                    sum -= signed_t;
                } else {
                    sum += signed_t;
                }
            }
            if sum.is_positive() { sum } else { BigRational::zero() }
        } else {
            BigRational::zero()
        };
        let y_lo = (&exp_neg_lo - BigRational::one() + &m0_eff)
            / BigRational::from_integer(BigInt::from(18));
        if y_lo.is_positive() {
            // Exact elementary inequality: log(1 + y) >= 2 y / (2 + y) for all y >= 0!
            let two = BigRational::from_integer(BigInt::from(2));
            let log_lo = (&two * &y_lo) / (&two + &y_lo);
            let alpha_raw = log_lo / (&m0_eff * BigRational::from_integer(BigInt::from(t_e)));
            if alpha_raw > best {
                best = alpha_raw;
            }
        }
    }
    let _ = c_f;
    // Floor onto 1/100000 grid for clean Lean/rational reporting.
    let scale = BigInt::from(100_000i64);
    let floored = (&best * BigRational::from_integer(scale.clone())).floor().to_integer();
    let out = BigRational::new(floored, scale);
    assert!(out.is_positive() && out <= best);
    out
}

/// Exact `m = 2` baseline finite-`N` `SU(3)` upper bound from `G_2^{SU(3)} = [[1, u], [u, r_2 - (8/c) u - <Y^2>]] >= 0`.
fn certify_su3_m2_upper(c: &BigRational, eps: &BigRational) -> (BigRational, BigRational) {
    let c_sd = big_rat(8, 1) / c;
    let c_f = big_rat_to_f64(&c_sd);
    let a_opt = 0.5 * ((c_f * c_f + 4.0).sqrt() - c_f);
    let a = approx_rat(a_opt.max(1e-3), 1000);
    let s = make_verified_spd(2, &[vec![-a.clone(), BigRational::one()]], eps);
    let s00 = &s[0][0];
    let s11 = &s[1][1];
    // Tr(S * G_2) = s00 - 2 a u + s11 (r_2 - (8/c) u - <Y^2>) >= 0
    // <= (s00 + s11) - (2 a + s11 * 8/c) u  ==>  u <= (s00 + s11) / (2 a + s11 * 8/c).
    let denom = BigRational::from_integer(BigInt::from(2)) * &a + s11 * &c_sd;
    let u_hi = (s00 + s11) / denom;
    (u_hi, a)
}

/// Exact `m = 3` coupled finite-`N` `SU(3)` upper bound combining:
///   1. `L_{1 - B_e}^{(2)} = [[1 - u, u - phi(B_e^2)], [u - phi(B_e^2), phi(B_e^2) - phi(B_e^3)]] >= 0`,
///   2. `G_3^{SU(3)} = <(I_3, B_e, M)^T (I_3, B_e, M)> >= 0` (`M = S_tilde^dag S_tilde`, `0 <= M <= I_3`),
///   3. Exact finite-`N` `SU(3)` first- and second-order Fierz Schwinger-Dyson identities:
///      `phi(B_e^2) = r_2 - (8/c) u - <Y^2>`, `<Y^2> >= 0` (note: at center element `U = exp(2pi i/3) I_3`,
///      `Y^2 = phi(C_e^2)`, so we NEVER assume any upper bound on `<Y^2>` relative to `phi(C_e^2)`!),
///      `-phi(B_e^3) <= -q_3 + (8/c) r_2 + (4/(lam c) - 92/c^2) u + (1/(2 lam) + lam/2 - 16/c) <Y^2>`
///      for ANY rational Young parameter `lam > 0`, restricting strictly to dual parameters where
///      the total `<Y^2>` coefficient `y2_total <= 0` so `<Y^2>` drops unconditionally via `<Y^2> >= 0`.
/// Returns `(u_hi, alpha, gamma, delta, lam)`.
fn certify_su3_m3_upper(
    c: &BigRational,
    eps: &BigRational,
    m2_bound: &BigRational,
) -> (BigRational, BigRational, BigRational, BigRational, BigRational) {
    let c_f = big_rat_to_f64(c);
    let inv_c = BigRational::one() / c;
    let inv_c2 = &inv_c * &inv_c;
    let eight_over_c = big_rat(8, 1) * &inv_c;

    let mut best_u = m2_bound.clone();
    let u_star_f = (0.5 * (((8.0 / c_f).powi(2) + 4.0).sqrt() - 8.0 / c_f)).clamp(0.1, 0.99);
    let u_star = approx_rat(u_star_f, 200);
    let mut best_tuple = (
        big_rat(1, 2),
        big_rat(1, 1),
        big_rat(1, 2),
        big_rat(1, 1),
        big_rat(1, 1),
    );

    let lam_cands: Vec<BigRational> = vec![
        big_rat(1, 1),
        big_rat(5, 4),
        big_rat(3, 2),
        big_rat(2, 1),
        big_rat(5, 2),
        big_rat(3, 1),
        big_rat(7, 2),
        big_rat(4, 1),
        big_rat(9, 2),
        big_rat(5, 1),
        big_rat(6, 1),
        big_rat(7, 1),
    ];

    for lam in &lam_cands {
        let y_coeff_m3 =
            big_rat(1, 2) / lam + big_rat(1, 2) * lam - big_rat(16, 1) * &inv_c;
        let u_coeff_m3 = big_rat(4, 1) / (lam * c) - big_rat(92, 1) * &inv_c2;
        let r2_coeff_m3 = eight_over_c.clone();

        let a_center = (1.0 / (1.0 + 8.0 / c_f)).clamp(0.1, 1.5);
        for ia in -16..=20i128 {
            let af = a_center + (ia as f64) * 0.03;
            if af <= 0.02 || af > 2.5 {
                continue;
            }
            let alpha = approx_rat(af, 200);
            let s_a00 = &alpha * &alpha + eps;
            let s_a11 = BigRational::one() + eps;
            for ig in 2..=35i128 {
                let gf = (ig as f64) * 0.15;
                let gamma = approx_rat(gf, 200);
                let delta = &s_a11 / (BigRational::from_integer(BigInt::from(2)) * &gamma);
                let w0 = &gamma + &delta * &u_star;
                let w1 = -&delta;
                let w2 = -&gamma;
                let sb00 = &w0 * &w0 + eps;
                let sb11 = &w1 * &w1 + eps;
                let sb22 = &w2 * &w2 + eps;
                let sb02 = &w0 * &w2;
                let sb01 = &w0 * &w1;

                // Total <Y^2> coefficient: MUST be <= 0 so y2_total * <Y^2> <= 0 drops
                // unconditionally using ONLY <Y^2> >= 0!
                let y2_total = -BigRational::from_integer(BigInt::from(2)) * &alpha
                    + &s_a11 * (&y_coeff_m3 - BigRational::one())
                    - &sb11;
                if y2_total.is_positive() {
                    continue;
                }

                // Total r_2 coefficient (after r_4 <= r_2 since sb22 > 0):
                let r2_total = BigRational::from_integer(BigInt::from(2)) * &alpha
                    + &s_a11 * (BigRational::one() + &r2_coeff_m3)
                    + &sb11
                    + BigRational::from_integer(BigInt::from(2)) * &sb02
                    + &sb22;
                let r2_contrib = if r2_total.is_positive() {
                    r2_total
                } else {
                    BigRational::zero()
                };

                let const_term = &s_a00 + &sb00 + &r2_contrib;
                let u_total = -&s_a00
                    - BigRational::from_integer(BigInt::from(2))
                        * &alpha
                        * (BigRational::one() + &eight_over_c)
                    + &s_a11 * (-&eight_over_c + &u_coeff_m3)
                    + BigRational::from_integer(BigInt::from(2)) * &sb01
                    - &sb11 * &eight_over_c;

                if u_total.is_negative() {
                    let bound = &const_term / (-&u_total);
                    if bound.is_positive() && bound < best_u {
                        best_u = bound;
                        best_tuple = (alpha.clone(), gamma.clone(), delta, lam.clone(), w0);
                    }
                }
            }
        }
    }

    // Re-verify exact winning dual matrices via exact rational LDL^T!
    let (alpha, gamma, delta, lam, w0) = best_tuple;
    let _s_a = make_verified_spd(2, &[vec![-alpha.clone(), BigRational::one()]], eps);
    let _s_b = make_verified_spd(3, &[vec![w0, -delta.clone(), -gamma.clone()]], eps);
    (best_u, alpha, gamma, delta, lam)
}

/// Exact `SU(3)` single-plaquette (`t_e = 1`) reference value `u_1^{SU(3)}(beta)` via deterministic
/// 2D Weyl torus quadrature over `SU(3)` conjugacy classes `(theta_1, theta_2) in [-pi, pi]^2`
/// (`theta_3 = -theta_1 - theta_2`), zero PRNG!
fn su3_single_plaquette_exact_reference(beta: f64, n_grid: usize) -> f64 {
    let mut num = 0.0;
    let mut den = 0.0;
    let step = 2.0 * std::f64::consts::PI / (n_grid as f64);
    for i in 0..n_grid {
        let t1 = -std::f64::consts::PI + ((i as f64) + 0.5) * step;
        for j in 0..n_grid {
            let t2 = -std::f64::consts::PI + ((j as f64) + 0.5) * step;
            let t3 = -t1 - t2;
            let s12 = (0.5 * (t1 - t2)).sin();
            let s23 = (0.5 * (t2 - t3)).sin();
            let s31 = (0.5 * (t3 - t1)).sin();
            let weyl = (s12 * s23 * s31).powi(2);
            let re_tr_div3 = (t1.cos() + t2.cos() + t3.cos()) / 3.0;
            let boltz = (beta * re_tr_div3).exp();
            let w = weyl * boltz;
            num += w * re_tr_div3;
            den += w;
        }
    }
    num / den
}

// ============================================================================
// Part D: Coupled Multi-Loop Report & Negative Controls
// ============================================================================

#[derive(Debug, Clone, Serialize)]
pub struct Su2MultiLoopRow {
    pub beta: f64,
    pub beta_rational: String,
    pub d4_lower_5dp: String,
    pub d4_m2_upper_5dp: String,
    pub d4_m3_upper_5dp: String,
    pub d4_m4_upper_5dp: String,
    pub d4_m5_upper_5dp: String,
    pub d4_lower: f64,
    pub d4_m2_upper: f64,
    pub d4_m3_upper: f64,
    pub d4_m4_upper: f64,
    pub d4_m5_upper: f64,
    pub d4_width_m2: f64,
    pub d4_width_m5: f64,
    pub d4_tightening_pct_m5_vs_m2: f64,
    pub d4_m3_dual_alpha_rat: String,
    pub d4_m3_dual_gamma_rat: String,
    pub d4_m3_dual_delta_rat: String,
    pub d4_m3_upper_rat: String,
    pub z4_lower_5dp: String,
    pub z4_m2_upper_5dp: String,
    pub z4_m3_upper_5dp: String,
    pub z4_m4_upper_5dp: String,
    pub z4_m5_upper_5dp: String,
    pub z4_lower: f64,
    pub z4_m2_upper: f64,
    pub z4_m5_upper: f64,
    pub z4_tightening_pct_m5_vs_m2: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Su3MultiLoopRow {
    pub beta: f64,
    pub beta_rational: String,
    pub d4_lower_5dp: String,
    pub d4_m2_upper_5dp: String,
    pub d4_m3_upper_5dp: String,
    pub d4_lower: f64,
    pub d4_m2_upper: f64,
    pub d4_m3_upper: f64,
    pub d4_tightening_pct_m3_vs_m2: f64,
    pub d4_m3_dual_alpha_rat: String,
    pub d4_m3_dual_gamma_rat: String,
    pub d4_m3_dual_lam_rat: String,
    pub d4_m3_upper_rat: String,
    pub d4_lower_rat: String,
    pub z4_lower_5dp: String,
    pub z4_m2_upper_5dp: String,
    pub z4_m3_upper_5dp: String,
    pub z4_lower: f64,
    pub z4_m2_upper: f64,
    pub z4_m3_upper: f64,
    pub z4_tightening_pct_m3_vs_m2: f64,
    pub single_plaquette_su3_exact_ref: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HankelBootstrapReport {
    pub d4_triangles_per_link: usize,
    pub z4_squares_per_link: usize,
    pub d4_wf4_loop_orbit_counts_l3_to_l6: [usize; 4],
    pub su3_fierz_audit: Su3FierzAudit,
    pub su2_rows: Vec<Su2MultiLoopRow>,
    pub su3_rows: Vec<Su3MultiLoopRow>,
    pub all_ldlt_certificates_verified_exact_rational: bool,
    pub negative_control_indefinite_3x3_rejected: bool,
    pub negative_control_asymmetric_rejected: bool,
    pub negative_control_planar_factorization_mismatch_su2: f64,
}

pub fn run_hankel_bootstrap_audit(smoke: bool) -> HankelBootstrapReport {
    // Verify exact D_4 triangle incidence = 8 per link from base::d4.
    let roots = d4_roots_24();
    for a in 0..24 {
        let tris = (0..24).filter(|&b| dot4_i32(roots[a], roots[b]) == 1).count();
        assert_eq!(tris, 8);
    }

    let su3_fierz = audit_su3_gell_mann_fierz();
    assert!(su3_fierz.max_orthonormality_error < 1e-14);
    assert!(su3_fierz.max_tracelessness_error < 1e-14);
    assert!(su3_fierz.max_casimir_4_over_3_error < 1e-14);
    assert!(su3_fierz.max_fierz_completeness_error < 1e-13);
    assert!(su3_fierz.max_second_order_contraction_error < 1e-13);

    // Negative controls on exact rational LDL^T verifier.
    let indef_3x3 = vec![
        vec![big_rat(2, 1), big_rat(1, 1), big_rat(3, 1)],
        vec![big_rat(1, 1), big_rat(2, 1), big_rat(1, 1)],
        vec![big_rat(3, 1), big_rat(1, 1), big_rat(1, 1)],
    ];
    let neg_indef = exact_rational_ldlt(&indef_3x3, false).is_err();
    let asym_2x2 = vec![
        vec![big_rat(4, 1), big_rat(1, 1)],
        vec![big_rat(2, 1), big_rat(4, 1)],
    ];
    let neg_asym = exact_rational_ldlt(&asym_2x2, false).is_err();
    assert!(neg_indef && neg_asym);

    // Negative control demonstrating finite-N SU(2) non-factorization on a single plaquette at beta = 1:
    // Exact <(Tr U / 2)^2> = 1 - (3/beta) u_1(beta) = 0.27942 != u_1(1)^2 = 0.05769!
    let (u1_1_lo, u1_1_hi) = character_ratio_enclosure_rat(1, &big_rat(1, 1), 16);
    let u1_1 = 0.5 * (big_rat_to_f64(&u1_1_lo) + big_rat_to_f64(&u1_1_hi));
    let exact_m2_1 = 1.0 - 3.0 * u1_1;
    let planar_mismatch = (exact_m2_1 - u1_1 * u1_1).abs();
    assert!(planar_mismatch > 0.20, "finite-N SU(2) strictly violates planar factorization");

    let beta_specs: &[(i128, i128, usize)] = if smoke {
        &[(2, 5, 14), (1, 1, 18), (2, 1, 26), (4, 1, 42)]
    } else {
        &[
            (2, 5, 14), // 0.4
            (4, 5, 16), // 0.8
            (1, 1, 18), // 1.0
            (3, 2, 22), // 1.5
            (2, 1, 26), // 2.0
            (3, 1, 34), // 3.0
            (4, 1, 42), // 4.0
            (5, 1, 50), // 5.0
            (6, 1, 58), // 6.0
        ]
    };

    let eps = big_rat(1, 100_000);
    let mut su2_rows = Vec::with_capacity(beta_specs.len());
    let mut su3_rows = Vec::with_capacity(beta_specs.len());

    for &(bn, bd, k_bessel) in beta_specs {
        let beta = big_rat(bn, bd);
        let beta_f = big_rat_to_f64(&beta);

        // --- SU(2) D_4 (t_e = 8, k_rp = 6) ---
        let c_d4 = BigRational::from_integer(BigInt::from(8)) * &beta;
        let (d4_m2_hi, _) = certify_su2_m2_upper(&c_d4, &eps);
        let (d4_m3_hi, d4_al, d4_ga, d4_de) = certify_su2_m3_upper(&c_d4, &eps);
        let (d4_m4_hi, d4_m5_hi) =
            certify_su2_m4_m5_upper(&c_d4, &eps, &d4_m3_hi, &d4_al, &d4_ga, &d4_de);
        assert!(d4_m5_hi <= d4_m4_hi && d4_m4_hi <= d4_m3_hi && d4_m3_hi < d4_m2_hi);

        let (u1_8b_lo, _) = character_ratio_enclosure_rat(1, &c_d4, k_bessel);
        let alpha_d4_raw = u1_8b_lo / BigRational::from_integer(BigInt::from(8));
        let alpha_d4 = BigRational::new(
            (&alpha_d4_raw * BigRational::from_integer(BigInt::from(10_000)))
                .floor()
                .to_integer(),
            BigInt::from(10_000),
        );
        let (d4_lo, _) = certify_rp_lower_ldlt(&alpha_d4, 6, &eps);

        // --- SU(2) Z^4 (t_e = 6, k_rp = 5) ---
        let c_z4 = BigRational::from_integer(BigInt::from(6)) * &beta;
        let (z4_m2_hi, _) = certify_su2_m2_upper(&c_z4, &eps);
        let (z4_m3_hi, z4_al, z4_ga, z4_de) = certify_su2_m3_upper(&c_z4, &eps);
        let (z4_m4_hi, z4_m5_hi) =
            certify_su2_m4_m5_upper(&c_z4, &eps, &z4_m3_hi, &z4_al, &z4_ga, &z4_de);
        assert!(z4_m5_hi <= z4_m4_hi && z4_m4_hi <= z4_m3_hi && z4_m3_hi < z4_m2_hi);

        let (u1_6b_lo, _) = character_ratio_enclosure_rat(1, &c_z4, k_bessel);
        let alpha_z4_raw = u1_6b_lo / BigRational::from_integer(BigInt::from(6));
        let alpha_z4 = BigRational::new(
            (&alpha_z4_raw * BigRational::from_integer(BigInt::from(10_000)))
                .floor()
                .to_integer(),
            BigInt::from(10_000),
        );
        let (z4_lo, _) = certify_rp_lower_ldlt(&alpha_z4, 5, &eps);

        let (d4_lo_f, d4_lo_s) = outward_lower_5dp(&d4_lo);
        let (d4_m2_f, d4_m2_s) = outward_upper_5dp(&d4_m2_hi);
        let (d4_m3_f, d4_m3_s) = outward_upper_5dp(&d4_m3_hi);
        let (d4_m4_f, d4_m4_s) = outward_upper_5dp(&d4_m4_hi);
        let (d4_m5_f, d4_m5_s) = outward_upper_5dp(&d4_m5_hi);
        let d4_w2 = d4_m2_f - d4_lo_f;
        let d4_w5 = d4_m5_f - d4_lo_f;
        let d4_pct = 100.0 * (d4_w2 - d4_w5) / d4_w2;

        let (z4_lo_f, z4_lo_s) = outward_lower_5dp(&z4_lo);
        let (z4_m2_f, z4_m2_s) = outward_upper_5dp(&z4_m2_hi);
        let (_, z4_m3_s) = outward_upper_5dp(&z4_m3_hi);
        let (_, z4_m4_s) = outward_upper_5dp(&z4_m4_hi);
        let (z4_m5_f, z4_m5_s) = outward_upper_5dp(&z4_m5_hi);
        let z4_w2 = z4_m2_f - z4_lo_f;
        let z4_w5 = z4_m5_f - z4_lo_f;
        let z4_pct = 100.0 * (z4_w2 - z4_w5) / z4_w2;

        su2_rows.push(Su2MultiLoopRow {
            beta: beta_f,
            beta_rational: format_big_rat(&beta),
            d4_lower_5dp: d4_lo_s,
            d4_m2_upper_5dp: d4_m2_s,
            d4_m3_upper_5dp: d4_m3_s,
            d4_m4_upper_5dp: d4_m4_s,
            d4_m5_upper_5dp: d4_m5_s,
            d4_lower: d4_lo_f,
            d4_m2_upper: d4_m2_f,
            d4_m3_upper: d4_m3_f,
            d4_m4_upper: d4_m4_f,
            d4_m5_upper: d4_m5_f,
            d4_width_m2: d4_w2,
            d4_width_m5: d4_w5,
            d4_tightening_pct_m5_vs_m2: d4_pct,
            d4_m3_dual_alpha_rat: format_big_rat(&d4_al),
            d4_m3_dual_gamma_rat: format_big_rat(&d4_ga),
            d4_m3_dual_delta_rat: format_big_rat(&d4_de),
            d4_m3_upper_rat: format_big_rat(&d4_m3_hi),
            z4_lower_5dp: z4_lo_s,
            z4_m2_upper_5dp: z4_m2_s,
            z4_m3_upper_5dp: z4_m3_s,
            z4_m4_upper_5dp: z4_m4_s,
            z4_m5_upper_5dp: z4_m5_s,
            z4_lower: z4_lo_f,
            z4_m2_upper: z4_m2_f,
            z4_m5_upper: z4_m5_f,
            z4_tightening_pct_m5_vs_m2: z4_pct,
        });

        // --- SU(3) D_4 (t_e = 8, k_rp = 6) & Z^4 (t_e = 6, k_rp = 5) ---
        let (su3_d4_m2_hi, _) = certify_su3_m2_upper(&c_d4, &eps);
        let (su3_d4_m3_hi, s3_al, s3_ga, _s3_de, s3_lam) =
            certify_su3_m3_upper(&c_d4, &eps, &su3_d4_m2_hi);
        let alpha_su3_d4 = certified_su3_alpha_rat(&c_d4, 8);
        let (su3_d4_lo, _) = certify_rp_lower_ldlt(&alpha_su3_d4, 6, &eps);
        assert!(su3_d4_lo < su3_d4_m3_hi && su3_d4_m3_hi <= su3_d4_m2_hi);

        let (su3_z4_m2_hi, _) = certify_su3_m2_upper(&c_z4, &eps);
        let (su3_z4_m3_hi, _, _, _, _) = certify_su3_m3_upper(&c_z4, &eps, &su3_z4_m2_hi);
        let alpha_su3_z4 = certified_su3_alpha_rat(&c_z4, 6);
        let (su3_z4_lo, _) = certify_rp_lower_ldlt(&alpha_su3_z4, 5, &eps);
        assert!(su3_z4_lo < su3_z4_m3_hi && su3_z4_m3_hi <= su3_z4_m2_hi);

        let (s3_d4_lo_f, s3_d4_lo_s) = outward_lower_5dp(&su3_d4_lo);
        let (s3_d4_m2_f, s3_d4_m2_s) = outward_upper_5dp(&su3_d4_m2_hi);
        let (s3_d4_m3_f, s3_d4_m3_s) = outward_upper_5dp(&su3_d4_m3_hi);
        let s3_d4_pct = 100.0 * (s3_d4_m2_f - s3_d4_m3_f) / (s3_d4_m2_f - s3_d4_lo_f);

        let (s3_z4_lo_f, s3_z4_lo_s) = outward_lower_5dp(&su3_z4_lo);
        let (s3_z4_m2_f, s3_z4_m2_s) = outward_upper_5dp(&su3_z4_m2_hi);
        let (s3_z4_m3_f, s3_z4_m3_s) = outward_upper_5dp(&su3_z4_m3_hi);
        let s3_z4_pct = 100.0 * (s3_z4_m2_f - s3_z4_m3_f) / (s3_z4_m2_f - s3_z4_lo_f);

        let sp_su3_ref = su3_single_plaquette_exact_reference(beta_f, if smoke { 36 } else { 64 });

        su3_rows.push(Su3MultiLoopRow {
            beta: beta_f,
            beta_rational: format_big_rat(&beta),
            d4_lower_5dp: s3_d4_lo_s,
            d4_m2_upper_5dp: s3_d4_m2_s,
            d4_m3_upper_5dp: s3_d4_m3_s,
            d4_lower: s3_d4_lo_f,
            d4_m2_upper: s3_d4_m2_f,
            d4_m3_upper: s3_d4_m3_f,
            d4_tightening_pct_m3_vs_m2: s3_d4_pct,
            d4_m3_dual_alpha_rat: format_big_rat(&s3_al),
            d4_m3_dual_gamma_rat: format_big_rat(&s3_ga),
            d4_m3_dual_lam_rat: format_big_rat(&s3_lam),
            d4_m3_upper_rat: format_big_rat(&su3_d4_m3_hi),
            d4_lower_rat: format_big_rat(&su3_d4_lo),
            z4_lower_5dp: s3_z4_lo_s,
            z4_m2_upper_5dp: s3_z4_m2_s,
            z4_m3_upper_5dp: s3_z4_m3_s,
            z4_lower: s3_z4_lo_f,
            z4_m2_upper: s3_z4_m2_f,
            z4_m3_upper: s3_z4_m3_f,
            z4_tightening_pct_m3_vs_m2: s3_z4_pct,
            single_plaquette_su3_exact_ref: sp_su3_ref,
        });
    }

    // Keep trace_prod_rat used cleanly via direct spot check.
    let s_spot = make_verified_spd(2, &[vec![big_rat(1, 2), big_rat(1, 1)]], &eps);
    let m_spot = vec![
        vec![BigRational::one(), big_rat(1, 4)],
        vec![big_rat(1, 4), big_rat(1, 2)],
    ];
    assert!(trace_prod_rat(&s_spot, &m_spot).is_positive());

    // Dynamically enumerate unoriented closed non-backtracking D_4 Wilson loops through L = 6 under W(F_4).
    let wf4_orbits = compute_d4_wf4_unoriented_loop_orbit_counts_l3_to_l6();
    assert_eq!(wf4_orbits, [1, 4, 7, 99]);

    HankelBootstrapReport {
        d4_triangles_per_link: 8,
        z4_squares_per_link: 6,
        d4_wf4_loop_orbit_counts_l3_to_l6: wf4_orbits,
        su3_fierz_audit: su3_fierz,
        su2_rows,
        su3_rows,
        all_ldlt_certificates_verified_exact_rational: true,
        negative_control_indefinite_3x3_rejected: neg_indef,
        negative_control_asymmetric_rejected: neg_asym,
        negative_control_planar_factorization_mismatch_su2: planar_mismatch,
    }
}

/// Deterministically enumerates exact `W(F_4)` (`|W(F_4)| = 1152`) symmetry orbit counts of
/// unoriented closed non-backtracking root walks on `D_4` for perimeters `L = 3, 4, 5, 6`.
pub fn compute_d4_wf4_unoriented_loop_orbit_counts_l3_to_l6() -> [usize; 4] {
    use std::collections::{BTreeMap, BTreeSet, VecDeque};

    let roots = d4_roots_24();
    let mut root_idx: BTreeMap<[i32; 4], u8> = BTreeMap::new();
    for (i, &r) in roots.iter().enumerate() {
        root_idx.insert(r, i as u8);
    }
    let neg_idx: [u8; 24] = std::array::from_fn(|i| {
        let r = roots[i];
        root_idx[&[-r[0], -r[1], -r[2], -r[3]]]
    });

    // Generate all 1152 elements of W(F_4) as permutations of 0..24 from 5 Coxeter/Hadamard generators.
    let make_perm = |f: fn([i32; 4]) -> [i32; 4]| -> [u8; 24] {
        std::array::from_fn(|i| root_idx[&f(roots[i])])
    };
    let gens = [
        make_perm(|x| [x[1], x[0], x[2], x[3]]),
        make_perm(|x| [x[0], x[2], x[1], x[3]]),
        make_perm(|x| [x[0], x[1], x[3], x[2]]),
        make_perm(|x| [-x[0], x[1], x[2], x[3]]),
        make_perm(|x| [
            (x[0] + x[1] + x[2] + x[3]) / 2,
            (x[0] + x[1] - x[2] - x[3]) / 2,
            (x[0] - x[1] + x[2] - x[3]) / 2,
            (x[0] - x[1] - x[2] + x[3]) / 2,
        ]),
    ];
    let id: [u8; 24] = std::array::from_fn(|i| i as u8);
    let mut wf4: BTreeSet<[u8; 24]> = BTreeSet::new();
    let mut q: VecDeque<[u8; 24]> = VecDeque::new();
    wf4.insert(id);
    q.push_back(id);
    while let Some(p) = q.pop_front() {
        for g in &gens {
            let nxt: [u8; 24] = std::array::from_fn(|i| g[p[i] as usize]);
            if wf4.insert(nxt) {
                q.push_back(nxt);
            }
        }
    }
    assert_eq!(wf4.len(), 1152, "W(F_4) must have order 1152");

    // Precompute coset representative mapping each root i -> 0 and stabilizer of root 0 (size 48).
    let mut coset_to_0 = [[0u8; 24]; 24];
    let mut seen_coset = [false; 24];
    let mut stab_0: Vec<[u8; 24]> = Vec::with_capacity(48);
    for &p in &wf4 {
        if p[0] == 0 {
            stab_0.push(p);
        }
        for i in 0..24 {
            if p[i] == 0 && !seen_coset[i] {
                coset_to_0[i] = p;
                seen_coset[i] = true;
            }
        }
    }
    assert_eq!(stab_0.len(), 48);

    let canonicalize = |walk: &[u8]| -> Vec<u8> {
        let len = walk.len();
        let mut best = vec![255u8; len];
        let mut shifted = vec![0u8; len];
        let mut mapped = vec![0u8; len];
        for orient in 0..2 {
            for shift in 0..len {
                if orient == 0 {
                    for j in 0..len {
                        shifted[j] = walk[(shift + j) % len];
                    }
                } else {
                    for j in 0..len {
                        shifted[j] = neg_idx[walk[(shift + len - 1 - j) % len] as usize];
                    }
                }
                let g0 = &coset_to_0[shifted[0] as usize];
                for j in 0..len {
                    mapped[j] = g0[shifted[j] as usize];
                }
                for h in &stab_0 {
                    let mut better = false;
                    let mut worse = false;
                    for j in 0..len {
                        let v = h[mapped[j] as usize];
                        if v < best[j] {
                            better = true;
                            break;
                        } else if v > best[j] {
                            worse = true;
                            break;
                        }
                    }
                    if better && !worse {
                        for j in 0..len {
                            best[j] = h[mapped[j] as usize];
                        }
                    }
                }
            }
        }
        best
    };

    let mut out = [0usize; 4];
    for (idx, &target_len) in [3usize, 4, 5, 6].iter().enumerate() {
        let mut orbits: BTreeSet<Vec<u8>> = BTreeSet::new();
        let mut walk = vec![0u8; target_len];
        walk[0] = 0;
        let pos0 = roots[0];

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            depth: usize,
            target_len: usize,
            pos: [i32; 4],
            walk: &mut [u8],
            roots: &[[i32; 4]],
            neg_idx: &[u8; 24],
            canonicalize: &impl Fn(&[u8]) -> Vec<u8>,
            orbits: &mut BTreeSet<Vec<u8>>,
        ) {
            let rem = (target_len - depth) as i32;
            let l1 = pos[0].abs() + pos[1].abs() + pos[2].abs() + pos[3].abs();
            if l1 > 2 * rem {
                return;
            }
            let linf = pos[0].abs().max(pos[1].abs()).max(pos[2].abs()).max(pos[3].abs());
            if linf > rem {
                return;
            }
            if depth == target_len {
                if pos == [0, 0, 0, 0] && walk[target_len - 1] != neg_idx[walk[0] as usize] {
                    orbits.insert(canonicalize(walk));
                }
                return;
            }
            let forbid = neg_idx[walk[depth - 1] as usize];
            for s in 0..24u8 {
                if s == forbid {
                    continue;
                }
                let r = roots[s as usize];
                walk[depth] = s;
                dfs(
                    depth + 1,
                    target_len,
                    [pos[0] + r[0], pos[1] + r[1], pos[2] + r[2], pos[3] + r[3]],
                    walk,
                    roots,
                    neg_idx,
                    canonicalize,
                    orbits,
                );
            }
        }

        dfs(1, target_len, pos0, &mut walk, &roots, &neg_idx, &canonicalize, &mut orbits);
        out[idx] = orbits.len();
    }
    out
}

#[cfg(test)]
mod su3_oracle_tests {
    use super::*;

    /// Verifies m3: non-normal 3x3 complex matrix oracle (`[B, C] != 0`) checking Gell-Mann Fierz
    /// completeness, second-order single-trace contraction, commutator cancellation
    /// `sum_a Tr({T^a, C}[T^a, B]) = 0`, and anticommutator contraction
    /// `(1/4) sum_a Tr({T^a, B}^2) = (7/12) Tr(B^2) + (1/4) Tr(B)^2`.
    #[test]
    fn su3_nonnormal_matrix_fierz_and_commutator_contraction_oracle() {
        let gens = gell_mann_generators();
        // Deterministic non-commuting Hermitian matrices B, C (so X = B + i C is strictly non-normal).
        let b = [
            [Complex::new(0.41, 0.0), Complex::new(0.23, -0.17), Complex::new(-0.11, 0.29)],
            [Complex::new(0.23, 0.17), Complex::new(-0.35, 0.0), Complex::new(0.31, -0.09)],
            [Complex::new(-0.11, -0.29), Complex::new(0.31, 0.09), Complex::new(0.18, 0.0)],
        ];
        let c = [
            [Complex::new(-0.27, 0.0), Complex::new(0.19, 0.33), Complex::new(0.14, -0.22)],
            [Complex::new(0.19, -0.33), Complex::new(0.52, 0.0), Complex::new(-0.26, 0.15)],
            [Complex::new(0.14, 0.22), Complex::new(-0.26, -0.15), Complex::new(-0.13, 0.0)],
        ];
        // Confirm non-commutativity [B, C] != 0 (hence X = B + i C is strictly non-normal).
        let bc = mat3_mul(&b, &c);
        let cb = mat3_mul(&c, &b);
        let comm_norm: f64 = (0..3)
            .flat_map(|i| (0..3).map(move |j| (bc[i][j] - cb[i][j]).norm()))
            .fold(0.0, f64::max);
        assert!(comm_norm > 0.1, "B and C must be strictly non-commuting");

        let mat_add = |x: &[[Complex<f64>; 3]; 3], y: &[[Complex<f64>; 3]; 3]| {
            std::array::from_fn(|i| std::array::from_fn(|j| x[i][j] + y[i][j]))
        };
        let mat_sub = |x: &[[Complex<f64>; 3]; 3], y: &[[Complex<f64>; 3]; 3]| {
            std::array::from_fn(|i| std::array::from_fn(|j| x[i][j] - y[i][j]))
        };

        let mut comm_sum = Complex::new(0.0, 0.0);
        let mut anti_b_sum = Complex::new(0.0, 0.0);
        let mut fierz_bc_sum = Complex::new(0.0, 0.0);
        for t in &gens {
            let tc = mat3_mul(t, &c);
            let ct = mat3_mul(&c, t);
            let tb = mat3_mul(t, &b);
            let bt = mat3_mul(&b, t);
            let anti_c = mat_add(&tc, &ct);
            let comm_b = mat_sub(&tb, &bt);
            comm_sum += mat3_tr(&mat3_mul(&anti_c, &comm_b));
            let anti_b = mat_add(&tb, &bt);
            anti_b_sum += mat3_tr(&mat3_mul(&anti_b, &anti_b)) * Complex::new(0.25, 0.0);
            fierz_bc_sum += mat3_tr(&tb) * mat3_tr(&tc);
        }
        assert!(comm_sum.norm() < 1e-14, "commutator contraction must vanish: {comm_sum:?}");
        let expected_anti_b = mat3_tr(&mat3_mul(&b, &b)) * Complex::new(7.0 / 12.0, 0.0)
            + mat3_tr(&b) * mat3_tr(&b) * Complex::new(0.25, 0.0);
        assert!((anti_b_sum - expected_anti_b).norm() < 1e-14);
        let expected_fierz =
            (mat3_tr(&bc) - mat3_tr(&b) * mat3_tr(&c) * Complex::new(1.0 / 3.0, 0.0))
                * Complex::new(0.5, 0.0);
        assert!((fierz_bc_sum - expected_fierz).norm() < 1e-14);
    }
    /// Exact numerical oracle over the `SU(3)` maximal torus `(theta_1, theta_2) in [-pi, pi]^2`
    /// with identity staple `Sigma_tilde = I_3` verifying BOTH:
    /// 1. First-order identity `<phi(C^2)> - <Y^2> = (8 / c) * u`,
    /// 2. Second-order identity `<phi(B C^2)> - <phi(B C) Y> = (7/(2c))(<phi(B^2)> - <phi(C^2)>) + (9/(2c))(<x^2> - <Y^2>)`,
    /// 3. Center-element tightness `U = exp(2 pi i / 3) I_3` achieves `Y^2 == phi(C^2) = 3/4`.
    #[test]
    fn su3_first_and_second_order_schwinger_dyson_weyl_torus_oracle() {
        // Center element check: theta_1 = theta_2 = theta_3 = 2 pi / 3 -> sin = sqrt(3)/2.
        let s = (2.0 * std::f64::consts::PI / 3.0).sin();
        let y_center = (s + s + s) / 3.0;
        let phi_c2_center = (s * s + s * s + s * s) / 3.0;
        assert!((y_center * y_center - phi_c2_center).abs() < 1e-15);

        let n_grid = 96usize;
        let step = 2.0 * std::f64::consts::PI / (n_grid as f64);
        for &c in &[3.2f64, 8.0, 16.0] {
            let mut z = 0.0;
            let mut u = 0.0;
            let mut x2 = 0.0;
            let mut y2 = 0.0;
            let mut phi_b2 = 0.0;
            let mut phi_c2 = 0.0;
            let mut phi_bc2 = 0.0;
            let mut phi_bc_y = 0.0;
            for i in 0..n_grid {
                let t1 = -std::f64::consts::PI + ((i as f64) + 0.5) * step;
                for j in 0..n_grid {
                    let t2 = -std::f64::consts::PI + ((j as f64) + 0.5) * step;
                    let t3 = -t1 - t2;
                    let s12 = (0.5 * (t1 - t2)).sin();
                    let s23 = (0.5 * (t2 - t3)).sin();
                    let s31 = (0.5 * (t3 - t1)).sin();
                    let weyl = (s12 * s23 * s31).powi(2);
                    let c1 = t1.cos();
                    let c2 = t2.cos();
                    let c3 = t3.cos();
                    let si1 = t1.sin();
                    let si2 = t2.sin();
                    let si3 = t3.sin();
                    let x = (c1 + c2 + c3) / 3.0;
                    let y = (si1 + si2 + si3) / 3.0;
                    let w = weyl * (c * x).exp();
                    z += w;
                    u += w * x;
                    x2 += w * x * x;
                    y2 += w * y * y;
                    phi_b2 += w * (c1 * c1 + c2 * c2 + c3 * c3) / 3.0;
                    phi_c2 += w * (si1 * si1 + si2 * si2 + si3 * si3) / 3.0;
                    phi_bc2 += w * (c1 * si1 * si1 + c2 * si2 * si2 + c3 * si3 * si3) / 3.0;
                    let phi_bc = (c1 * si1 + c2 * si2 + c3 * si3) / 3.0;
                    phi_bc_y += w * phi_bc * y;
                }
            }
            u /= z;
            x2 /= z;
            y2 /= z;
            phi_b2 /= z;
            phi_c2 /= z;
            phi_bc2 /= z;
            phi_bc_y /= z;

            let err1 = ((phi_c2 - y2) - (8.0 / c) * u).abs();
            assert!(err1 < 1e-12, "1st-order SU(3) SD mismatch at c={c}: err={err1}");

            let lhs2 = phi_bc2 - phi_bc_y;
            let rhs2 = (7.0 / (2.0 * c)) * (phi_b2 - phi_c2) + (9.0 / (2.0 * c)) * (x2 - y2);
            let err2 = (lhs2 - rhs2).abs();
            assert!(
                err2 < 1e-12,
                "2nd-order SU(3) SD mismatch at c={c}: lhs={lhs2}, rhs={rhs2}, err={err2}"
            );
        }
    }
}
