//! Exact rational 24-cell Green's functions (`Ratio<BigInt>`) and curved interacting
//! 2-loop `λ φ^4` / sunset / 3-loop effective action curvature response across `m^2 ∈ [0.05, 10.0]`.

use nalgebra::DMatrix;
use num_bigint::BigInt;
use num_rational::Ratio;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;

use crate::hodge::{
    compute_hodge_spectra, dot4_i64, richardson_even_second_deriv, Cell24Complex,
    CurvedCell24Geometry,
};

type BigRat = Ratio<BigInt>;

fn br(n: i64, d: i64) -> BigRat {
    BigRat::new(BigInt::from(n), BigInt::from(d))
}

fn br_to_f64(r: &BigRat) -> f64 {
    let n = r.numer().to_f64().unwrap_or(0.0);
    let d = r.denom().to_f64().unwrap_or(1.0);
    n / d
}

fn format_br(r: &BigRat) -> String {
    if r.denom().is_one() {
        format!("{}", r.numer())
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

/// Exact closed-form rational shell Green's functions `(G_0, G_1, G_2, G_3, G_4)` on the bare
/// 24-cell `L_0 + m^2 I`.
pub fn exact_cell24_green_shells(m_sq: &BigRat) -> [BigRat; 5] {
    let c24 = br(1, 24);
    let t0 = BigRat::one() / m_sq;
    let t4 = BigRat::one() / (m_sq + br(4, 1));
    let t8 = BigRat::one() / (m_sq + br(8, 1));
    let t10 = BigRat::one() / (m_sq + br(10, 1));
    let t12 = BigRat::one() / (m_sq + br(12, 1));

    let g0 = &c24 * (&t0 + br(4, 1) * &t4 + br(9, 1) * &t8 + br(8, 1) * &t10 + br(2, 1) * &t12);
    let g1 = &c24 * (&t0 + br(2, 1) * &t4 - br(2, 1) * &t10 - &t12);
    let g2 = &c24 * (&t0 - br(3, 1) * &t8 + br(2, 1) * &t12);
    let g3 = &c24 * (&t0 - br(2, 1) * &t4 + br(2, 1) * &t10 - &t12);
    let g4 = &c24 * (&t0 - br(4, 1) * &t4 + br(9, 1) * &t8 - br(8, 1) * &t10 + br(2, 1) * &t12);
    [g0, g1, g2, g3, g4]
}

/// Exact `Ratio<BigInt>` verification of `(L_0 + m^2 I) * G(m^2) = I_24` and rational diagram sums.
#[derive(Debug, Clone, Serialize)]
pub struct ExactRationalBareRow {
    pub m_sq_exact: String,
    pub m_sq_f64: f64,
    pub exact_matrix_inverse_verified: bool,
    pub g_shells_exact: [String; 5],
    pub g_shells_f64: [f64; 5],
    pub tadpole_i1_exact: String,
    pub tadpole_i1_f64: f64,
    pub figure_eight_d8_exact: String,
    pub figure_eight_d8_f64: f64,
    pub sunset_s2_exact: String,
    pub sunset_s2_f64: f64,
    pub watermelon_w3_exact: String,
    pub watermelon_w3_f64: f64,
    pub ratio_sunset_to_i1_cubed: f64,
}

fn verify_exact_bare_mass(complex: &Cell24Complex, m_sq: BigRat) -> ExactRationalBareRow {
    let shells = exact_cell24_green_shells(&m_sq);

    // Build exact 24 x 24 matrices L_0 + m^2 I and G(m^2) over Ratio<BigInt>
    let mut k_mat = vec![vec![BigRat::zero(); 24]; 24];
    let mut g_mat = vec![vec![BigRat::zero(); 24]; 24];
    for i in 0..24 {
        for j in 0..24 {
            let dot = dot4_i64(complex.vertices[i], complex.vertices[j]);
            let s = (2 - dot) as usize;
            g_mat[i][j] = shells[s].clone();
            if i == j {
                k_mat[i][j] = br(8, 1) + &m_sq;
            } else if dot == 1 {
                k_mat[i][j] = br(-1, 1);
            }
        }
    }

    // Verify K * G = I_24 exactly
    let mut exact_ok = true;
    for i in 0..24 {
        for j in 0..24 {
            let mut acc = BigRat::zero();
            for l in 0..24 {
                if !k_mat[i][l].is_zero() {
                    acc += &k_mat[i][l] * &g_mat[l][j];
                }
            }
            let target = if i == j { BigRat::one() } else { BigRat::zero() };
            if acc != target {
                exact_ok = false;
            }
        }
    }

    let i1 = shells[0].clone();
    let d8 = &i1 * &i1;
    let weights = [br(1, 1), br(8, 1), br(6, 1), br(8, 1), br(1, 1)];
    let mut s2 = BigRat::zero();
    let mut w3 = BigRat::zero();
    for s in 0..5 {
        let g2 = &shells[s] * &shells[s];
        let g3 = &g2 * &shells[s];
        let g4 = &g3 * &shells[s];
        s2 += &weights[s] * &g3;
        w3 += &weights[s] * &g4;
    }

    // Cross-check sunset S_2 against direct 24 x 24 double sum (1/24) ∑_{x,y} G(x,y)^3
    let mut s2_direct = BigRat::zero();
    for i in 0..24 {
        for j in 0..24 {
            let g = &g_mat[i][j];
            s2_direct += g * g * g;
        }
    }
    s2_direct /= br(24, 1);
    assert_eq!(s2, s2_direct, "shell sunset must equal direct 24x24 sum");

    let i1_f = br_to_f64(&i1);
    let s2_f = br_to_f64(&s2);

    ExactRationalBareRow {
        m_sq_exact: format_br(&m_sq),
        m_sq_f64: br_to_f64(&m_sq),
        exact_matrix_inverse_verified: exact_ok,
        g_shells_exact: [
            format_br(&shells[0]),
            format_br(&shells[1]),
            format_br(&shells[2]),
            format_br(&shells[3]),
            format_br(&shells[4]),
        ],
        g_shells_f64: [
            br_to_f64(&shells[0]),
            br_to_f64(&shells[1]),
            br_to_f64(&shells[2]),
            br_to_f64(&shells[3]),
            br_to_f64(&shells[4]),
        ],
        tadpole_i1_exact: format_br(&i1),
        tadpole_i1_f64: i1_f,
        figure_eight_d8_exact: format_br(&d8),
        figure_eight_d8_f64: br_to_f64(&d8),
        sunset_s2_exact: format_br(&s2),
        sunset_s2_f64: s2_f,
        watermelon_w3_exact: format_br(&w3),
        watermelon_w3_f64: br_to_f64(&w3),
        ratio_sunset_to_i1_cubed: s2_f / (i1_f * i1_f * i1_f),
    }
}

/// Evaluates the curved 1-loop, 2-loop (`λ φ^4` figure-eight + `φ^3` sunset), and 3-loop (`O(λ^2)`
/// watermelon + double-bubble) effective action functionals on `∂C_{24}(ε)` at given `(m^2, ε)`.
struct CurvedEffectiveActionVals {
    gamma_1loop: f64,
    gamma_2loop_fig8: f64,
    sunset_functional: f64,
    gamma_3loop_1pi: f64,
}

fn eval_curved_effective_action(
    geom: &CurvedCell24Geometry,
    s0: &DMatrix<f64>,
    eigs_s0: &[f64],
    m_sq: f64,
) -> CurvedEffectiveActionVals {
    let n = 24;
    let gamma_1loop: f64 = 0.5 * eigs_s0.iter().map(|&lam| (lam + m_sq).ln()).sum::<f64>();

    // Invert K = S_0 + m^2 I
    let mut k = s0.clone();
    for i in 0..n {
        k[(i, i)] += m_sq;
    }
    let k_inv = k.try_inverse().expect("SPD kinetic matrix must invert");

    // Metric propagator G_phi(x, y) = |★x|^{-1/2} K^{-1}_{x,y} |★y|^{-1/2}
    let mut g_phi = [[0.0_f64; 24]; 24];
    for i in 0..n {
        let si = geom.star0[i].sqrt();
        for j in 0..n {
            let sj = geom.star0[j].sqrt();
            g_phi[i][j] = k_inv[(i, j)] / (si * sj);
        }
    }

    // 2-loop figure-eight (coefficient of λ in Γ): +(1/8) ∑_x |★x| G_phi(x, x)^2
    let gamma_2loop_fig8: f64 = (0..n)
        .map(|i| 0.125 * geom.star0[i] * g_phi[i][i] * g_phi[i][i])
        .sum();

    // 2-loop sunset integral ∑_{x,y} |★x| |★y| G_phi(x, y)^3
    let mut sunset_functional = 0.0_f64;
    let mut watermelon = 0.0_f64;
    let mut double_bubble = 0.0_f64;
    for i in 0..n {
        let wi = geom.star0[i];
        let gii = g_phi[i][i];
        for j in 0..n {
            let wj = geom.star0[j];
            let gij = g_phi[i][j];
            let gij2 = gij * gij;
            let ww = wi * wj;
            sunset_functional += ww * gij2 * gij;
            watermelon += ww * gij2 * gij2;
            double_bubble += ww * gii * gij2 * g_phi[j][j];
        }
    }
    // O(λ^2) 3-loop 1PI vacuum functional in Γ = Γ^{(1)} + λ Γ^{(2)} + λ^2 Γ^{(3)}:
    let gamma_3loop_1pi = -(1.0 / 48.0) * watermelon - (1.0 / 16.0) * double_bubble;

    CurvedEffectiveActionVals {
        gamma_1loop,
        gamma_2loop_fig8,
        sunset_functional,
        gamma_3loop_1pi,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoLoopCurvatureRow {
    pub m_sq: f64,
    pub gamma_1loop_at_zero: f64,
    pub gamma_2loop_fig8_at_zero: f64,
    pub sunset_functional_at_zero: f64,
    pub gamma_3loop_1pi_at_zero: f64,
    pub c_1loop_dgamma_dr: f64,
    pub b_2loop_fig8_dgamma_dr: f64,
    pub b_sunset_phi3_dgamma_dr: f64,
    pub b_3loop_1pi_dgamma_dr: f64,
    pub ratio_b2_over_c1: f64,
    pub two_loop_opposes_one_loop: bool,
    pub lambda_crit_sign_flip: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoLoopAuditReport {
    pub exact_bare_rational_rows: Vec<ExactRationalBareRow>,
    pub curved_mass_sweep: Vec<TwoLoopCurvatureRow>,
    pub all_masses_c1_positive: bool,
    pub all_masses_b2_opposes_c1: bool,
    pub min_lambda_crit_over_grid: Option<f64>,
    pub max_lambda_crit_over_grid: Option<f64>,
    pub sign_interpretation: String,
}

pub fn run_two_loop_audit() -> TwoLoopAuditReport {
    let complex = Cell24Complex::build();

    let bare_masses = [br(1, 2), br(1, 1), br(2, 1), br(4, 1)];
    let exact_bare_rational_rows: Vec<ExactRationalBareRow> = bare_masses
        .into_iter()
        .map(|m| verify_exact_bare_mass(&complex, m))
        .collect();

    // Volume-fixed curved 24-cell geometries at ε = 0, 0.02, 0.04
    let h = 0.02_f64;
    let geoms = [
        CurvedCell24Geometry::build(&complex, 0.0),
        CurvedCell24Geometry::build(&complex, h),
        CurvedCell24Geometry::build(&complex, 2.0 * h),
    ];
    let specs: Vec<_> = geoms
        .iter()
        .map(|g| compute_hodge_spectra(&complex, &g.star0, &g.star1, &g.star2, &g.star3))
        .collect();

    let r_d2 = richardson_even_second_deriv(
        geoms[0].mean_scalar_curvature,
        geoms[1].mean_scalar_curvature,
        geoms[2].mean_scalar_curvature,
        h,
    );
    let vol3 = geoms[0].total_volume_3d;

    let mass_grid = [0.05, 0.10, 0.25, 0.50, 1.00, 2.00, 4.00, 6.00, 10.00];
    let mut curved_mass_sweep = Vec::with_capacity(mass_grid.len());

    for &m_sq in &mass_grid {
        let v0 = eval_curved_effective_action(&geoms[0], &specs[0].s0_matrix, &specs[0].eig_delta0, m_sq);
        let v1 = eval_curved_effective_action(&geoms[1], &specs[1].s0_matrix, &specs[1].eig_delta0, m_sq);
        let v2 = eval_curved_effective_action(&geoms[2], &specs[2].s0_matrix, &specs[2].eig_delta0, m_sq);

        // Induced Newton coupling convention: Γ_eff = ... - (1 / (16 π G_eff)) ∫ R dV
        // So c_1loop = -(1 / Vol_3) ∂Γ^{(1)} / ∂R̄, b_2loop = -(1 / Vol_3) ∂Γ^{(2)} / ∂R̄.
        let c1 = -richardson_even_second_deriv(v0.gamma_1loop, v1.gamma_1loop, v2.gamma_1loop, h)
            / (r_d2 * vol3);
        let b2 = -richardson_even_second_deriv(
            v0.gamma_2loop_fig8,
            v1.gamma_2loop_fig8,
            v2.gamma_2loop_fig8,
            h,
        ) / (r_d2 * vol3);
        // For g φ^3 / 3!, Γ^{(2)}_{sunset} = -(g^2 / 12) S_2, so -∂Γ^{(2)}_{sunset}/∂R̄ = +(g^2 / 12) ∂S_2/∂R̄
        let b_sunset = (1.0 / 12.0)
            * richardson_even_second_deriv(
                v0.sunset_functional,
                v1.sunset_functional,
                v2.sunset_functional,
                h,
            )
            / (r_d2 * vol3);
        let b3 = -richardson_even_second_deriv(
            v0.gamma_3loop_1pi,
            v1.gamma_3loop_1pi,
            v2.gamma_3loop_1pi,
            h,
        ) / (r_d2 * vol3);

        let opposes = (c1 > 0.0 && b2 < 0.0) || (c1 < 0.0 && b2 > 0.0);
        let lambda_crit = if opposes && b2.abs() > 1e-18 {
            Some(-c1 / b2)
        } else {
            None
        };

        curved_mass_sweep.push(TwoLoopCurvatureRow {
            m_sq,
            gamma_1loop_at_zero: v0.gamma_1loop,
            gamma_2loop_fig8_at_zero: v0.gamma_2loop_fig8,
            sunset_functional_at_zero: v0.sunset_functional,
            gamma_3loop_1pi_at_zero: v0.gamma_3loop_1pi,
            c_1loop_dgamma_dr: c1,
            b_2loop_fig8_dgamma_dr: b2,
            b_sunset_phi3_dgamma_dr: b_sunset,
            b_3loop_1pi_dgamma_dr: b3,
            ratio_b2_over_c1: b2 / c1,
            two_loop_opposes_one_loop: opposes,
            lambda_crit_sign_flip: lambda_crit,
        });
    }

    let all_c1_pos = curved_mass_sweep.iter().all(|r| r.c_1loop_dgamma_dr > 0.0);
    let all_oppose = curved_mass_sweep
        .iter()
        .all(|r| r.two_loop_opposes_one_loop);
    let crits: Vec<f64> = curved_mass_sweep
        .iter()
        .filter_map(|r| r.lambda_crit_sign_flip)
        .collect();
    let min_crit = crits.iter().copied().reduce(f64::min);
    let max_crit = crits.iter().copied().reduce(f64::max);

    let sign_interpretation = if all_oppose {
        "Across the entire audited mass grid m^2 in [0.05, 10.0], the 2-loop figure-eight quartic coefficient b_2loop carries the opposite sign to c_1loop, suppressing the 1-loop induced-gravity response with a finite perturbative crossing threshold lambda_crit = -c_1loop / b_2loop.".to_string()
    } else {
        "The relative sign between b_2loop and c_1loop varies across the audited mass grid m^2 in [0.05, 10.0]; see curved_mass_sweep for exact regime-by-regime signs and thresholds.".to_string()
    };

    TwoLoopAuditReport {
        exact_bare_rational_rows,
        curved_mass_sweep,
        all_masses_c1_positive: all_c1_pos,
        all_masses_b2_opposes_c1: all_oppose,
        min_lambda_crit_over_grid: min_crit,
        max_lambda_crit_over_grid: max_crit,
        sign_interpretation,
    }
}
