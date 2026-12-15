#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact 24th-order Rayleigh-Schrodinger perturbation series, Mercer-Roberts complex
//! Kato branch-point locator, complex-ray eigenvalue tracking, Mobius-Euler conformal
//! resummation at `lambda = 1`, and finite-depth unitary disentangler versus multi-order
//! Schrieffer-Wolff comparison on periodic spin-1 chains (`L = 4, 6, 8`).

use std::collections::BTreeMap;

use nalgebra::{DMatrix, DVector};
use num_complex::Complex64;
use serde::Serialize;

use crate::fusion::{eigh_matrix, operator_norm, FusionBasis};

#[derive(Debug, Clone, Serialize)]
pub struct MercerRobertsEstimate {
    pub order_n: usize,
    pub radius_est: f64,
    pub angle_deg: f64,
    pub real_part: f64,
    pub imag_part: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChainAnalyticityRow {
    pub chain_sites: usize,
    pub j0_dim: usize,
    pub e0_order1_per_site: f64,
    pub e0_order24_per_site: f64,
    pub mercer_roberts_estimates: Vec<MercerRobertsEstimate>,
    pub closest_complex_ray_gap: f64,
    pub closest_complex_ray_r: f64,
    pub closest_complex_ray_deg: f64,
    pub closest_complex_ray_re: f64,
    pub closest_complex_ray_im: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EulerResummationOrderRow {
    pub order_n: usize,
    pub raw_taylor_energy: f64,
    pub raw_taylor_abs_err: f64,
    pub euler_c06_energy: f64,
    pub euler_c06_abs_err: f64,
    pub euler_c10_energy: f64,
    pub euler_c10_abs_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct EulerResummationChainRow {
    pub chain_sites: usize,
    pub exact_heisenberg_e0: f64,
    pub orders: Vec<EulerResummationOrderRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct RealAxisSpectrumRow {
    pub lambda: f64,
    pub e0_j0: f64,
    pub gap_j0_excited: f64,
    pub gap_j1_lowest: f64,
    pub gap_j2_lowest: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DisentanglerComparisonRow {
    pub lambda: f64,
    pub bare_offdiag_per_site: f64,
    pub g1_opt_offdiag_per_site: f64,
    pub u1_offdiag_per_site: f64,
    pub u2_u1_offdiag_per_site: f64,
    pub u3_u2_u1_offdiag_per_site: f64,
    pub fidelity_bare: f64,
    pub fidelity_g1_opt: f64,
    pub fidelity_u3_u2_u1: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct AnalyticityEulerReport {
    pub chain_analyticity: Vec<ChainAnalyticityRow>,
    pub real_axis_l8_spectrum: Vec<RealAxisSpectrumRow>,
    pub euler_conformal_heisenberg: Vec<EulerResummationChainRow>,
    pub l8_disentangler_comparison: Vec<DisentanglerComparisonRow>,
    pub l8_sw_generator_norms_per_site: Vec<f64>,
}

type PbcRingJ0 = (DMatrix<f64>, DMatrix<f64>, Vec<DMatrix<f64>>, Vec<DMatrix<f64>>);

fn build_pbc_ring_j0(l: usize) -> PbcRingJ0 {
    let fb = FusionBasis::build(l);
    let j0 = 0usize;
    let d0 = fb.paths[&j0].len();
    let mut swaps = Vec::new();
    for b in 0..(l - 1) {
        swaps.push(fb.bond_op(b, 1.0, -1.0, 1.0)[&j0].clone());
    }
    let mut t_shift = DMatrix::<f64>::identity(d0, d0);
    for swap in swaps.iter().take(l - 1) {
        t_shift = swap * t_shift;
    }
    let p2_0 = fb.bond_op(0, 0.0, 0.0, 1.0)[&j0].clone();
    let p0_0 = fb.bond_op(0, 1.0, 0.0, 0.0)[&j0].clone();
    let mut p2_ring = vec![p2_0];
    let mut p0_ring = vec![p0_0];
    for _ in 1..l {
        let n2 = &t_shift * p2_ring.last().unwrap() * t_shift.transpose();
        let n0 = &t_shift * p0_ring.last().unwrap() * t_shift.transpose();
        p2_ring.push((&n2 + n2.transpose()) * 0.5);
        p0_ring.push((&n0 + n0.transpose()) * 0.5);
    }
    let mut h0 = DMatrix::<f64>::zeros(d0, d0);
    let mut v_op = DMatrix::<f64>::zeros(d0, d0);
    for r in 0..l {
        h0 += &p2_ring[r] * 2.0;
        v_op -= &p0_ring[r];
    }
    (h0, v_op, p2_ring, p0_ring)
}

/// Exact Rayleigh-Schrodinger perturbation series `E(lambda) = sum e_n lambda^n`.
pub fn rs_perturbation_series(
    h0: &DMatrix<f64>,
    v_op: &DMatrix<f64>,
    max_ord: usize,
) -> (Vec<f64>, Vec<f64>) {
    let d = h0.nrows();
    let (evs, vecs) = eigh_matrix(h0);
    assert!(evs[0].abs() < 1e-10 && evs[1] > 0.3);
    let phi0 = vecs.column(0).into_owned();
    let mut hinv = DMatrix::<f64>::zeros(d, d);
    for (k, &ev) in evs.iter().enumerate().take(d).skip(1) {
        let c = vecs.column(k);
        hinv += (c * c.transpose()) * (1.0 / ev);
    }
    let mut phis: Vec<DVector<f64>> = vec![phi0.clone()];
    let mut es: Vec<f64> = vec![0.0];
    for n in 1..=max_ord {
        let v_prev = v_op * &phis[n - 1];
        let en = phi0.dot(&v_prev);
        es.push(en);
        let mut rhs = -&v_prev;
        for k in 1..n {
            rhs += &phis[n - k] * es[k];
        }
        let ov = phi0.dot(&rhs);
        rhs -= &phi0 * ov;
        phis.push(&hinv * rhs);
    }
    let phi_norms: Vec<f64> = phis.iter().map(|v| v.norm()).collect();
    (es, phi_norms)
}

/// Exact binomial Euler conformal re-expansion for `w = lambda / (1 + c lambda)`:
/// `sum_{k >= 1} e_k lambda^k = sum_{m >= 1} (sum_{k=1}^m binom(m-1, k-1) c^{m-k} e_k) w^m`.
pub fn euler_conformal_coeffs(e: &[f64], c: f64) -> Vec<f64> {
    let n_max = e.len() - 1;
    let mut out = vec![0.0f64; n_max + 1];
    out[0] = e[0];
    for (m, out_m) in out.iter_mut().enumerate().take(n_max + 1).skip(1) {
        let mut acc = 0.0f64;
        let mut binom = 1.0f64;
        for (k, &ek) in e.iter().enumerate().take(m + 1).skip(1) {
            if k == 1 {
                binom = 1.0;
            } else {
                binom = binom * ((m - k + 1) as f64) / ((k - 1) as f64);
            }
            acc += ek * binom * c.powi((m - k) as i32);
        }
        *out_m = acc;
    }
    out
}

fn track_eigenvalues_along_ray(
    h0: &DMatrix<f64>,
    v_op: &DMatrix<f64>,
    theta: f64,
    r_max: f64,
    steps: usize,
) -> (f64, f64) {
    let d = h0.nrows();
    let (evs, vecs) = eigh_matrix(h0);
    let n_track = d.min(6);
    let mut e_cur: Vec<Complex64> = (0..n_track).map(|k| Complex64::new(evs[k], 0.0)).collect();
    let mut v_cur: Vec<Vec<Complex64>> = (0..n_track)
        .map(|k| (0..d).map(|i| Complex64::new(vecs[(i, k)], 0.0)).collect())
        .collect();

    let mut min_gap = f64::INFINITY;
    let mut r_at_min = 0.0;
    let dir = Complex64::from_polar(1.0, theta);
    let dr = r_max / (steps as f64);

    let solve_c = |a_in: &[Vec<Complex64>], b_in: &[Complex64]| -> Option<Vec<Complex64>> {
        let n = b_in.len();
        let mut a = a_in.to_vec();
        let mut b = b_in.to_vec();
        for col in 0..n {
            let mut piv = col;
            let mut best = a[col][col].norm();
            for (row, a_row) in a.iter().enumerate().take(n).skip(col + 1) {
                let nm = a_row[col].norm();
                if nm > best {
                    best = nm;
                    piv = row;
                }
            }
            if best < 1e-14 {
                return None;
            }
            if piv != col {
                a.swap(col, piv);
                b.swap(col, piv);
            }
            let diag = a[col][col];
            for row in (col + 1)..n {
                let fac = a[row][col] / diag;
                if fac.norm() > 0.0 {
                    let (top, bot) = a.split_at_mut(row);
                    let piv_row = &top[col];
                    let dst_row = &mut bot[0];
                    for (dst, &src) in dst_row.iter_mut().zip(piv_row.iter()).skip(col) {
                        *dst -= fac * src;
                    }
                    let bt = b[col];
                    b[row] -= fac * bt;
                }
            }
        }
        let mut x = vec![Complex64::new(0.0, 0.0); n];
        for row in (0..n).rev() {
            let mut s = b[row];
            for c in (row + 1)..n {
                s -= a[row][c] * x[c];
            }
            x[row] = s / a[row][row];
        }
        Some(x)
    };

    for step in 1..=steps {
        let r = (step as f64) * dr;
        let z = dir * r;
        let mut hz = vec![vec![Complex64::new(0.0, 0.0); d]; d];
        for i in 0..d {
            for j in 0..d {
                hz[i][j] = Complex64::new(h0[(i, j)], 0.0) + z * v_op[(i, j)];
            }
        }
        for k in 0..n_track {
            let mut v = v_cur[k].clone();
            let mut mu = e_cur[k];
            for _ in 0..4 {
                let mut shifted = hz.clone();
                for (i, row_i) in shifted.iter_mut().enumerate().take(d) {
                    row_i[i] -= mu + Complex64::new(1e-11, 1e-11);
                }
                if let Some(w) = solve_c(&shifted, &v) {
                    let nrm = w.iter().map(|c| c.norm_sqr()).sum::<f64>().sqrt();
                    if nrm > 0.0 && nrm.is_finite() {
                        v = w.into_iter().map(|c| c / nrm).collect();
                        let mut num = Complex64::new(0.0, 0.0);
                        let mut den = Complex64::new(0.0, 0.0);
                        for i in 0..d {
                            let mut hvi = Complex64::new(0.0, 0.0);
                            for j in 0..d {
                                hvi += hz[i][j] * v[j];
                            }
                            num += v[i].conj() * hvi;
                            den += v[i].conj() * v[i];
                        }
                        mu = num / den;
                    }
                }
            }
            e_cur[k] = mu;
            v_cur[k] = v;
        }
        for k in 1..n_track {
            let ov: Complex64 = (0..d).map(|i| v_cur[0][i].conj() * v_cur[k][i]).sum();
            let gap = (e_cur[k] - e_cur[0]).norm();
            if gap < min_gap && (ov.norm() < 0.999 || gap < 0.05) {
                min_gap = gap;
                r_at_min = r;
            }
        }
    }
    (r_at_min, min_gap)
}

/// Matrix exponential `exp(A)` for skew-symmetric real matrix `A` via scaling and squaring.
fn exp_skew(a: &DMatrix<f64>) -> DMatrix<f64> {
    let d = a.nrows();
    let nrm = operator_norm(a);
    let s = if nrm > 0.25 {
        ((nrm / 0.25).log2().ceil() as u32).max(1)
    } else {
        0
    };
    let scaled = a * (0.5f64.powi(s as i32));
    let mut out = DMatrix::<f64>::identity(d, d);
    let mut term = DMatrix::<f64>::identity(d, d);
    for k in 1..=20 {
        term = &term * &scaled * (1.0 / (k as f64));
        out += &term;
        if term.norm() < 1e-16 {
            break;
        }
    }
    for _ in 0..s {
        out = &out * &out;
    }
    out
}

/// Runs the complete complex-`lambda` analyticity, Euler resummation, and disentangler suite.
pub fn run_analyticity_and_euler_suite(smoke: bool) -> AnalyticityEulerReport {
    let mut chain_analyticity = Vec::new();
    let mut euler_conformal_heisenberg = Vec::new();

    for &l in &[4usize, 6, 8] {
        let (h0, v_op, _, _) = build_pbc_ring_j0(l);
        let (es, _) = rs_perturbation_series(&h0, &v_op, 24);
        let mut mr = Vec::new();
        for n in [10usize, 14, 18, 22] {
            let num = es[n + 1] * es[n - 1] - es[n] * es[n];
            let den = es[n] * es[n - 2] - es[n - 1] * es[n - 1];
            if den.abs() > 1e-30 && num / den > 0.0 {
                let b_n = (num / den).sqrt();
                let r_est = 1.0 / b_n;
                let cos_th = 0.5
                    * ((es[n + 1] / (b_n * es[n])) + (b_n * es[n - 1] / es[n])).clamp(-1.0, 1.0);
                let th_deg = cos_th.acos().to_degrees();
                mr.push(MercerRobertsEstimate {
                    order_n: n,
                    radius_est: r_est,
                    angle_deg: th_deg,
                    real_part: r_est * cos_th,
                    imag_part: r_est * (1.0 - cos_th * cos_th).max(0.0).sqrt(),
                });
            }
        }
        let step_deg = if smoke { 20usize } else { 10usize };
        let ray_steps = if smoke { 120usize } else { 200usize };
        let mut best_ray = (f64::INFINITY, 0.0, 0.0);
        for deg in (0..=180).step_by(step_deg) {
            let th = (deg as f64).to_radians();
            let (r_m, mg) = track_eigenvalues_along_ray(&h0, &v_op, th, 2.0, ray_steps);
            if mg < best_ray.0 {
                best_ray = (mg, deg as f64, r_m);
            }
        }
        chain_analyticity.push(ChainAnalyticityRow {
            chain_sites: l,
            j0_dim: h0.nrows(),
            e0_order1_per_site: es[1] / (l as f64),
            e0_order24_per_site: es[24] / (l as f64),
            mercer_roberts_estimates: mr,
            closest_complex_ray_gap: best_ray.0,
            closest_complex_ray_r: best_ray.2,
            closest_complex_ray_deg: best_ray.1,
            closest_complex_ray_re: best_ray.2 * best_ray.1.to_radians().cos(),
            closest_complex_ray_im: best_ray.2 * best_ray.1.to_radians().sin(),
        });

        if l >= 6 {
            let h_heis = &h0 + &v_op;
            let (evs_heis, _) = eigh_matrix(&h_heis);
            let e_exact = evs_heis[0];
            let te_06 = euler_conformal_coeffs(&es, 0.6);
            let te_10 = euler_conformal_coeffs(&es, 1.0);
            let w06: f64 = 1.0 / 1.6;
            let w10: f64 = 0.5;
            let mut raw_s = 0.0f64;
            let mut e06_s = 0.0f64;
            let mut e10_s = 0.0f64;
            let mut orders = Vec::new();
            for m in 0..=24 {
                raw_s += es[m];
                e06_s += te_06[m] * w06.powi(m as i32);
                e10_s += te_10[m] * w10.powi(m as i32);
                if matches!(m, 6 | 12 | 18 | 24) {
                    orders.push(EulerResummationOrderRow {
                        order_n: m,
                        raw_taylor_energy: raw_s,
                        raw_taylor_abs_err: (raw_s - e_exact).abs(),
                        euler_c06_energy: e06_s,
                        euler_c06_abs_err: (e06_s - e_exact).abs(),
                        euler_c10_energy: e10_s,
                        euler_c10_abs_err: (e10_s - e_exact).abs(),
                    });
                }
            }
            euler_conformal_heisenberg.push(EulerResummationChainRow {
                chain_sites: l,
                exact_heisenberg_e0: e_exact,
                orders,
            });
        }
    }

    // Real-axis full J = 0, 1, 2 spectrum on L = 8 PBC across [-1.5, 1.0]
    let fb8 = FusionBasis::build(8);
    let mut h0_all = BTreeMap::new();
    let mut v_all = BTreeMap::new();
    for &j in &[0usize, 1, 2] {
        let d = fb8.paths[&j].len();
        let mut swaps = Vec::new();
        for b in 0..7 {
            swaps.push(fb8.bond_op(b, 1.0, -1.0, 1.0)[&j].clone());
        }
        let mut t_shift = DMatrix::<f64>::identity(d, d);
        for swap in swaps.iter().take(7) {
            t_shift = swap * t_shift;
        }
        let mut p2 = fb8.bond_op(0, 0.0, 0.0, 1.0)[&j].clone();
        let mut p0 = fb8.bond_op(0, 1.0, 0.0, 0.0)[&j].clone();
        let mut h0 = DMatrix::<f64>::zeros(d, d);
        let mut v = DMatrix::<f64>::zeros(d, d);
        for _ in 0..8 {
            h0 += &p2 * 2.0;
            v -= &p0;
            let n2 = &t_shift * &p2 * t_shift.transpose();
            let n0 = &t_shift * &p0 * t_shift.transpose();
            p2 = (&n2 + n2.transpose()) * 0.5;
            p0 = (&n0 + n0.transpose()) * 0.5;
        }
        h0_all.insert(j, h0);
        v_all.insert(j, v);
    }
    let mut real_axis_l8_spectrum = Vec::new();
    for &lam in &[-1.5f64, -1.2, -1.0, -0.8, -0.5, 0.0, 0.5, 1.0] {
        let e0 = eigh_matrix(&(&h0_all[&0] + &v_all[&0] * lam)).0;
        let e1 = eigh_matrix(&(&h0_all[&1] + &v_all[&1] * lam)).0;
        let e2 = eigh_matrix(&(&h0_all[&2] + &v_all[&2] * lam)).0;
        real_axis_l8_spectrum.push(RealAxisSpectrumRow {
            lambda: lam,
            e0_j0: e0[0],
            gap_j0_excited: e0[1] - e0[0],
            gap_j1_lowest: e1[0] - e0[0],
            gap_j2_lowest: e2[0] - e0[0],
        });
    }

    // Direct L = 8 PBC (J = 0) disentangler vs multi-order SW comparison
    let l = 8usize;
    let (h0, v_op, p2_ring, p0_ring) = build_pbc_ring_j0(l);
    let d = h0.nrows();
    let (evs0, vecs0) = eigh_matrix(&h0);
    let psi_aklt = vecs0.column(0).into_owned();
    let p_aklt = &psi_aklt * psi_aklt.transpose();
    let q_aklt = DMatrix::<f64>::identity(d, d) - &p_aklt;
    let mut hinv = DMatrix::<f64>::zeros(d, d);
    for (k, &ev) in evs0.iter().enumerate().take(d).skip(1) {
        let c = vecs0.column(k);
        hinv += (c * c.transpose()) * (1.0 / ev);
    }
    let off_norm = |h: &DMatrix<f64>| -> f64 { (&q_aklt * h * &psi_aklt).norm() / (l as f64) };

    let mut g1 = DMatrix::<f64>::zeros(d, d);
    for x in 0..l {
        let xp = (x + 1) % l;
        let c1 = &p2_ring[x] * &p0_ring[xp] - &p0_ring[xp] * &p2_ring[x];
        let c2 = &p2_ring[xp] * &p0_ring[x] - &p0_ring[x] * &p2_ring[xp];
        g1 += c1 + c2;
    }
    assert!(operator_norm(&(&g1 + g1.transpose())) < 1e-12);

    let solve_sw = |op: &DMatrix<f64>| -> DMatrix<f64> {
        let x = &hinv * op * &p_aklt;
        &x - x.transpose()
    };
    let s1 = solve_sw(&v_op);
    let d1 = &q_aklt * &v_op * &q_aklt + &p_aklt * &v_op * &p_aklt;
    let w2 = (&s1 * (&v_op + &d1) - (&v_op + &d1) * &s1) * 0.5;
    let s2 = solve_sw(&w2);
    let ad1_2v_d1 = &s1 * (&v_op * 2.0 + &d1) - (&v_op * 2.0 + &d1) * &s1;
    let w3_a = (&s1 * &ad1_2v_d1 - &ad1_2v_d1 * &s1) * (1.0 / 6.0);
    let w3_b = &s2 * &d1 - &d1 * &s2;
    let w3 = w3_a + w3_b;
    let s3 = solve_sw(&w3);

    let l8_sw_generator_norms_per_site = vec![
        operator_norm(&s1) / (l as f64),
        operator_norm(&s2) / (l as f64),
        operator_norm(&s3) / (l as f64),
    ];

    let lambdas: &[f64] = &[0.001, 0.01, 0.05, 0.10, 0.25, 0.50, 0.75, 1.00];
    let mut l8_disentangler_comparison = Vec::new();
    for &lam in lambdas {
        let h_lam = &h0 + &v_op * lam;
        let (_, evecs_lam) = eigh_matrix(&h_lam);
        let psi_lam = evecs_lam.column(0).into_owned();
        let f_bare = psi_aklt.dot(&psi_lam).powi(2);
        let off_bare = off_norm(&h_lam);

        let eval_g1 = |th: f64| -> f64 {
            let u = exp_skew(&(&g1 * th));
            let ht = &u * &h_lam * u.transpose();
            off_norm(&ht)
        };
        let (mut lo, mut hi) = (-0.5 * lam - 0.05, 0.5 * lam + 0.05);
        for _ in 0..35 {
            let m1 = lo + 0.38196601125 * (hi - lo);
            let m2 = hi - 0.38196601125 * (hi - lo);
            if eval_g1(m1) < eval_g1(m2) {
                hi = m2;
            } else {
                lo = m1;
            }
        }
        let th_opt = 0.5 * (lo + hi);
        let u_g1 = exp_skew(&(&g1 * th_opt));
        let off_g1 = off_norm(&(&u_g1 * &h_lam * u_g1.transpose()));
        let f_g1 = (u_g1.transpose() * &psi_aklt).dot(&psi_lam).powi(2);

        let u1 = exp_skew(&(&s1 * lam));
        let h1 = &u1 * &h_lam * u1.transpose();
        let off_u1 = off_norm(&h1);

        let u2 = exp_skew(&(&s2 * (lam * lam)));
        let h2 = &u2 * &h1 * u2.transpose();
        let off_u2 = off_norm(&h2);

        let u3 = exp_skew(&(&s3 * (lam * lam * lam)));
        let h3 = &u3 * &h2 * u3.transpose();
        let off_u3 = off_norm(&h3);
        let u_tot = &u3 * &u2 * &u1;
        let f_u3 = (u_tot.transpose() * &psi_aklt).dot(&psi_lam).powi(2);

        l8_disentangler_comparison.push(DisentanglerComparisonRow {
            lambda: lam,
            bare_offdiag_per_site: off_bare,
            g1_opt_offdiag_per_site: off_g1,
            u1_offdiag_per_site: off_u1,
            u2_u1_offdiag_per_site: off_u2,
            u3_u2_u1_offdiag_per_site: off_u3,
            fidelity_bare: f_bare,
            fidelity_g1_opt: f_g1,
            fidelity_u3_u2_u1: f_u3,
        });
    }

    AnalyticityEulerReport {
        chain_analyticity,
        real_axis_l8_spectrum,
        euler_conformal_heisenberg,
        l8_disentangler_comparison,
        l8_sw_generator_norms_per_site,
    }
}
