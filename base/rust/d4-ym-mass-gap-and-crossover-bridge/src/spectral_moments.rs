use nalgebra::{DMatrix, DVector};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use serde::Serialize;

use crate::d4_rp::clean_zero;

#[derive(Debug, Clone, Serialize)]
pub struct HankelOrderRow {
    pub order_k: usize,
    pub moment_count: usize,
    pub m_upper_bound: f64,
    pub epsilon_max_gapless_atom: f64,
    pub cholesky_min_pivot_h0_shifted: f64,
    pub cholesky_min_pivot_h1_shifted: f64,
    pub cholesky_min_pivot_h0_minus_h1: f64,
    pub all_hausdorff_cones_strictly_pd: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct GlueballModelAudit {
    pub true_m0: f64,
    pub true_m1: f64,
    pub connected_susceptibility: f64,
    pub m_eff_zero: f64,
    pub stieltjes_lower_bound_on_m_eff_zero: f64,
    pub hankel_order_rows: Vec<HankelOrderRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoAtomCountermodelRow {
    pub target_chi_zero: f64,
    pub delta: f64,
    pub atom_weight_epsilon: f64,
    pub realized_c0: f64,
    pub realized_chi: f64,
    pub realized_m_gap: f64,
    pub realized_m_eff_zero: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExactRationalK2SchurCheck {
    pub c0: String,
    pub c1: String,
    pub c2: String,
    pub c3: String,
    pub epsilon_max_rational: String,
    pub epsilon_max_float: f64,
    pub det_h0_shifted_at_half_eps: String,
    pub det_h1_shifted_at_half_eps: String,
    pub det_h0_minus_h1: String,
    pub all_leading_minors_strictly_positive: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SpectralMomentObstructionAudit {
    pub glueball_models: Vec<GlueballModelAudit>,
    pub two_atom_countermodels: Vec<TwoAtomCountermodelRow>,
    pub exact_rational_k2_schur_check: ExactRationalK2SchurCheck,
}

fn cholesky_min_pivot(mat: &[Vec<f64>]) -> f64 {
    let n = mat.len();
    let mut lower = vec![vec![0.0_f64; n]; n];
    let mut min_d = f64::INFINITY;
    for i in 0..n {
        for j in 0..=i {
            let mut s = 0.0_f64;
            for k in 0..j {
                s += lower[i][k] * lower[j][k];
            }
            if i == j {
                let d = mat[i][i] - s;
                min_d = min_d.min(d);
                if d <= 0.0 {
                    return min_d;
                }
                lower[i][j] = d.sqrt();
            } else {
                lower[i][j] = (mat[i][j] - s) / lower[j][j];
            }
        }
    }
    min_d
}

fn true_moments(m0: f64, m1: f64, t_max: usize) -> (Vec<f64>, f64) {
    let lam0 = (-2.0 * m0).exp();
    let lam1 = (-2.0 * m1).exp();
    let lam_c = (-4.0 * m0).exp();
    let mut cs = Vec::with_capacity(t_max + 1);
    for t in 0..=t_max {
        let ti = t as i32;
        let c = 0.7 * lam0.powi(ti)
            + 0.25 * lam1.powi(ti)
            + 0.05 * lam_c.powi(ti) / ((t + 1) as f64);
        cs.push(c);
    }
    let chi = 0.7 / (1.0 - lam0) + 0.25 / (1.0 - lam1) + 0.05 * (-(1.0 - lam_c).ln() / lam_c);
    (cs, chi)
}

fn solve_h_inv_ones(h: &[Vec<f64>]) -> f64 {
    let n = h.len();
    let mut data = Vec::with_capacity(n * n);
    for row in h {
        data.extend_from_slice(row);
    }
    let mat = DMatrix::from_row_slice(n, n, &data);
    let ones = DVector::from_element(n, 1.0_f64);
    let sol = mat
        .lu()
        .solve(&ones)
        .expect("strictly positive-definite Hankel matrix is invertible");
    sol.iter().sum()
}

fn exact_rational_k2_schur() -> ExactRationalK2SchurCheck {
    // Concrete rational 2-atom gapped measure: 3/4 at lambda = 1/2, 1/4 at lambda = 1/4.
    let w0 = BigRational::new(BigInt::from(3), BigInt::from(4));
    let w1 = BigRational::new(BigInt::from(1), BigInt::from(4));
    let l0 = BigRational::new(BigInt::from(1), BigInt::from(2));
    let l1 = BigRational::new(BigInt::from(1), BigInt::from(4));
    let pow_r = |base: &BigRational, e: usize| -> BigRational {
        let mut acc = BigRational::from_integer(BigInt::from(1));
        for _ in 0..e {
            acc *= base;
        }
        acc
    };
    let c: Vec<BigRational> = (0..4)
        .map(|t| &w0 * pow_r(&l0, t) + &w1 * pow_r(&l1, t))
        .collect();

    // For 2x2 symmetric [[a, b], [b, d]], 1^T H^{-1} 1 = (a + d - 2 b) / (a d - b^2).
    let two = BigRational::from_integer(BigInt::from(2));
    let quad_inv_ones = |a: &BigRational, b: &BigRational, d: &BigRational| -> BigRational {
        let det = a * d - b * b;
        (a + d - &two * b) / det
    };
    let q0 = quad_inv_ones(&c[0], &c[1], &c[2]);
    let q1 = quad_inv_ones(&c[1], &c[2], &c[3]);
    let inv_q0 = q0.recip();
    let inv_q1 = q1.recip();
    let eps_max = if inv_q0 <= inv_q1 {
        inv_q0.clone()
    } else {
        inv_q1.clone()
    };
    let eps_half = &eps_max / &two;

    let det2_shifted = |a: &BigRational, b: &BigRational, d: &BigRational, e: &BigRational| {
        (a - e) * (d - e) - (b - e) * (b - e)
    };
    let d0_shift = det2_shifted(&c[0], &c[1], &c[2], &eps_half);
    let d1_shift = det2_shifted(&c[1], &c[2], &c[3], &eps_half);
    let a_diff = &c[0] - &c[1];
    let b_diff = &c[1] - &c[2];
    let d_diff = &c[2] - &c[3];
    let det_diff = &a_diff * &d_diff - &b_diff * &b_diff;

    let all_pos = (&c[0] - &eps_half).is_positive()
        && d0_shift.is_positive()
        && (&c[1] - &eps_half).is_positive()
        && d1_shift.is_positive()
        && a_diff.is_positive()
        && det_diff.is_positive();

    let fmt = |q: &BigRational| format!("{}/{}", q.numer(), q.denom());
    ExactRationalK2SchurCheck {
        c0: fmt(&c[0]),
        c1: fmt(&c[1]),
        c2: fmt(&c[2]),
        c3: fmt(&c[3]),
        epsilon_max_rational: fmt(&eps_max),
        epsilon_max_float: clean_zero(eps_max.to_f64().unwrap_or(0.0)),
        det_h0_shifted_at_half_eps: fmt(&d0_shift),
        det_h1_shifted_at_half_eps: fmt(&d1_shift),
        det_h0_minus_h1: fmt(&det_diff),
        all_leading_minors_strictly_positive: all_pos,
    }
}

pub fn run_spectral_moment_obstruction_audit() -> SpectralMomentObstructionAudit {
    let mut glueball_models = Vec::new();
    for &(m0, m1) in &[(0.5_f64, 1.2_f64), (1.0, 2.0)] {
        let (cs, chi) = true_moments(m0, m1, 16);
        let m_eff0 = -0.5 * (cs[1] / cs[0]).ln();
        let m_susc_lo = -0.5 * (1.0 - cs[0] / chi).ln();
        let mut order_rows = Vec::new();
        for k in 1..=4 {
            let h0: Vec<Vec<f64>> = (0..k)
                .map(|i| (0..k).map(|j| cs[i + j]).collect())
                .collect();
            let h1: Vec<Vec<f64>> = (0..k)
                .map(|i| (0..k).map(|j| cs[i + j + 1]).collect())
                .collect();

            let mut lo = 0.0_f64;
            let mut hi = 1.0_f64;
            for _ in 0..64 {
                let mid = 0.5 * (lo + hi);
                let pencil: Vec<Vec<f64>> = (0..k)
                    .map(|i| (0..k).map(|j| mid * h0[i][j] - h1[i][j]).collect())
                    .collect();
                if cholesky_min_pivot(&pencil) > 0.0 {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            let lam_up = 0.5 * (lo + hi);
            let m_up = -0.5 * lam_up.ln();

            let q0 = solve_h_inv_ones(&h0);
            let q1 = solve_h_inv_ones(&h1);
            let eps_max = (1.0 / q0).min(1.0 / q1);
            let eps_half = 0.5 * eps_max;

            let h0_s: Vec<Vec<f64>> = (0..k)
                .map(|i| (0..k).map(|j| h0[i][j] - eps_half).collect())
                .collect();
            let h1_s: Vec<Vec<f64>> = (0..k)
                .map(|i| (0..k).map(|j| h1[i][j] - eps_half).collect())
                .collect();
            let h_diff: Vec<Vec<f64>> = (0..k)
                .map(|i| (0..k).map(|j| h0[i][j] - h1[i][j]).collect())
                .collect();

            let p0 = cholesky_min_pivot(&h0_s);
            let p1 = cholesky_min_pivot(&h1_s);
            let pd = cholesky_min_pivot(&h_diff);

            order_rows.push(HankelOrderRow {
                order_k: k,
                moment_count: 2 * k,
                m_upper_bound: clean_zero(m_up),
                epsilon_max_gapless_atom: clean_zero(eps_max),
                cholesky_min_pivot_h0_shifted: clean_zero(p0),
                cholesky_min_pivot_h1_shifted: clean_zero(p1),
                cholesky_min_pivot_h0_minus_h1: clean_zero(pd),
                all_hausdorff_cones_strictly_pd: p0 > 0.0 && p1 > 0.0 && pd > 0.0,
            });
        }
        glueball_models.push(GlueballModelAudit {
            true_m0: clean_zero(m0),
            true_m1: clean_zero(m1),
            connected_susceptibility: clean_zero(chi),
            m_eff_zero: clean_zero(m_eff0),
            stieltjes_lower_bound_on_m_eff_zero: clean_zero(m_susc_lo),
            hankel_order_rows: order_rows,
        });
    }

    // Explicit 2-atom countermodel: finite susceptibility chi_0 = 2.0, yet m_gap -> 0 as delta -> 0.
    let chi0 = 2.0_f64;
    let two_atom_countermodels = [1e-1_f64, 1e-2, 1e-4, 1e-6]
        .iter()
        .map(|&delta| {
            let eps = (chi0 - 1.0) * delta / (1.0 - delta);
            let w0 = 1.0 - eps;
            let lam1 = 1.0 - delta;
            let c0 = w0 + eps;
            let c1 = eps * lam1;
            let chi_real = w0 + eps / delta;
            let m_gap = -0.5 * lam1.ln();
            let m_eff0 = -0.5 * (c1 / c0).ln();
            TwoAtomCountermodelRow {
                target_chi_zero: chi0,
                delta: clean_zero(delta),
                atom_weight_epsilon: clean_zero(eps),
                realized_c0: clean_zero(c0),
                realized_chi: clean_zero(chi_real),
                realized_m_gap: clean_zero(m_gap),
                realized_m_eff_zero: clean_zero(m_eff0),
            }
        })
        .collect();

    let exact_rational_k2_schur_check = exact_rational_k2_schur();

    SpectralMomentObstructionAudit {
        glueball_models,
        two_atom_countermodels,
        exact_rational_k2_schur_check,
    }
}
