//! Exact 2-loop and 3-loop `SU(N_c)` Caswell-Banks-Zaks conformal-window scanner, chiral-wall
//! ceiling audit (`gamma_m <= 1 => gamma_NS < 2/3 < 15/19`), first-principles `d`-dimensional
//! `O(1/N_f)` spin-1/spin-2 derivation check (`T_1(d) = 0`, `T_2(d) = 8(d - 2)/(d + 2)`), and
//! exact all-orders Large-`N_f` `F(K)` sign-reversal curve verifier.

use std::f64::consts::PI;

use serde::Serialize;

use crate::cellular_qed::clean_zero;

/// Target anomalous dimension to bridge `O(1) -> 10^-15` across `M_Pl = 1.22e19 GeV -> 1 GeV`
/// (`log10(1.22e19) = 19.08636` decades).
pub const CRAB_TARGET_GAMMA_O1: f64 = 15.0 / 19.086359830674748;

/// High-precision Lanczos log-Gamma (`15` significant digits on `z > 0`).
pub fn gamma_ln(z: f64) -> f64 {
    const G: f64 = 7.0;
    const P: [f64; 9] = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    if z < 0.5 {
        return (PI / (PI * z).sin()).ln() - gamma_ln(1.0 - z);
    }
    let zm = z - 1.0;
    let mut x = P[0];
    for (i, &c) in P.iter().enumerate().skip(1) {
        x += c / (zm + i as f64);
    }
    let t = zm + G + 0.5;
    0.5 * (2.0 * PI).ln() + (zm + 0.5) * t.ln() - t + x.ln()
}

/// Real Gamma function `Gamma(z)` for positive `z` (and non-integer negative `z`).
pub fn gamma_fn(z: f64) -> f64 {
    if z < 0.5 {
        PI / ((PI * z).sin() * gamma_ln(1.0 - z).exp())
    } else {
        gamma_ln(z).exp()
    }
}

/// Exact `SU(N_c)` gauge-theory beta-function, quark-mass, and twist-2 spin-2 anomalous-dimension
/// coefficients in `d/d ln mu` convention (`a = g^2 / (16 pi^2)`).
#[derive(Debug, Clone, Copy)]
pub struct GaugeCoeffs {
    pub c_a: f64,
    pub c_f: f64,
    pub t_f_n_f: f64,
    pub b0: f64,
    pub b1: f64,
    pub b2: f64,
    pub gm0: f64,
    pub gm1: f64,
    pub gns0: f64,
    pub gns1: f64,
    pub gs0: f64,
}

pub fn su_nc_coeffs(n_c: f64, n_f: f64) -> GaugeCoeffs {
    let c_a = n_c;
    let c_f = (n_c * n_c - 1.0) / (2.0 * n_c);
    let t_f_n_f = 0.5 * n_f;

    let b0 = (11.0 / 3.0) * c_a - (4.0 / 3.0) * t_f_n_f;
    let b1 = (34.0 / 3.0) * c_a * c_a - (20.0 / 3.0) * c_a * t_f_n_f - 4.0 * c_f * t_f_n_f;
    let b2 = (2857.0 / 54.0) * c_a.powi(3)
        + (2.0 * c_f * c_f - (205.0 / 9.0) * c_f * c_a - (1415.0 / 27.0) * c_a * c_a) * t_f_n_f
        + ((44.0 / 9.0) * c_f + (158.0 / 27.0) * c_a) * t_f_n_f * t_f_n_f;

    let gm0 = 6.0 * c_f;
    let gm1 = 3.0 * c_f * c_f + (97.0 / 3.0) * c_f * c_a - (20.0 / 3.0) * c_f * t_f_n_f;

    let gns0 = (16.0 / 3.0) * c_f;
    let gns1 = -(224.0 / 27.0) * c_f * c_f
        + (752.0 / 27.0) * c_f * c_a
        - (256.0 / 27.0) * c_f * t_f_n_f;

    let gs0 = (16.0 / 3.0) * c_f + (8.0 / 3.0) * t_f_n_f;

    GaugeCoeffs {
        c_a,
        c_f,
        t_f_n_f,
        b0,
        b1,
        b2,
        gm0,
        gm1,
        gns0,
        gns1,
        gs0,
    }
}

/// Smallest positive root of `b0 + b1 a + b2 a^2 = 0`.
pub fn solve_3loop_fp(b0: f64, b1: f64, b2: f64) -> Option<f64> {
    if b0 <= 0.0 {
        return None;
    }
    if b2.abs() < 1e-14 {
        return if b1 < 0.0 { Some(-b0 / b1) } else { None };
    }
    let disc = b1 * b1 - 4.0 * b0 * b2;
    if disc < 0.0 {
        return None;
    }
    let s = disc.sqrt();
    let r1 = (-b1 - s) / (2.0 * b2);
    let r2 = (-b1 + s) / (2.0 * b2);
    let mut pos: Vec<f64> = [r1, r2].into_iter().filter(|&r| r > 0.0).collect();
    pos.sort_by(|a, b| a.total_cmp(b));
    pos.first().copied()
}

/// Exact all-orders `O(1 / N_f)` spin-2 non-singlet scaling function `F(K)` at `K = (4/3) T_F N_f a`.
pub fn large_nf_f_of_k(k: f64) -> f64 {
    if (k - 1.0).abs() < 1e-14 {
        return 0.0;
    }
    let num = 2.0 * (1.0 - k) * gamma_fn(4.0 - 2.0 * k);
    let den = (3.0 - k) * gamma_fn(2.0 - k).powi(3) * gamma_fn(k);
    clean_zero(num / den)
}

#[derive(Debug, Clone, Serialize)]
pub struct BanksZaksRow {
    pub n_c: usize,
    pub n_f: usize,
    pub x_ratio: f64,
    pub a_star_2l: f64,
    pub a_star_3l: Option<f64>,
    pub gm_1l: f64,
    pub gm_2l: f64,
    pub gns_1l_at_2l: f64,
    pub gns_2l_at_2l: f64,
    pub gns_2l_at_3l: Option<f64>,
    pub gs_1l_at_3l: Option<f64>,
    pub status: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct GroupCeilingSummary {
    pub n_c: usize,
    pub max_pert_bz_gns_2l_at_3l: f64,
    pub max_pert_bz_gs_1l_at_3l: f64,
    pub best_pert_bz_nf: usize,
    pub max_chiral_wall_gns_2l_at_3l: f64,
    pub best_chiral_wall_nf: usize,
    pub max_chiral_wall_gs_1l_at_3l: f64,
    pub below_two_thirds: bool,
    pub below_crab_target: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct LargeNfPoint {
    pub k_val: f64,
    pub f_of_k: f64,
    pub gns_su3_nf20: f64,
    pub gs_leading_2k: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct LargeNfDerivationCheck {
    pub max_spin1_ward_err: f64,
    pub max_spin2_t2_formula_err: f64,
    pub taylor_1loop_coeff: f64,
    pub exact_1loop_coeff: f64,
    pub taylor_2loop_cf_tf_nf: f64,
    pub exact_2loop_cf_tf_nf: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Pillar3ConformalCeilings {
    pub crab_target_o1: f64,
    pub crab_target_d4_qed: f64,
    pub su3_coeff_check_err: f64,
    pub su2_window: Vec<BanksZaksRow>,
    pub su3_window: Vec<BanksZaksRow>,
    pub su4_window: Vec<BanksZaksRow>,
    pub veneziano_scan: Vec<BanksZaksRow>,
    pub ceiling_summaries: Vec<GroupCeilingSummary>,
    pub universal_chiral_wall_max_gns: f64,
    pub large_nf_derivation: LargeNfDerivationCheck,
    pub large_nf_f_max_01: f64,
    pub large_nf_k_at_max: f64,
    pub large_nf_f_at_1: f64,
    pub large_nf_all_negative_on_1_to_3half: bool,
    pub large_nf_curve: Vec<LargeNfPoint>,
}

fn scan_group_window(n_c: usize) -> Vec<BanksZaksRow> {
    let nc_f = n_c as f64;
    let nf_max = ((11.0 * nc_f) / 2.0 - 1e-9).floor() as usize;
    let nf_min = ((34.0 * nc_f.powi(3)) / (13.0 * nc_f * nc_f - 3.0) + 1e-9).ceil() as usize;
    let mut rows = Vec::new();
    for n_f in (nf_min..=nf_max).rev() {
        let c = su_nc_coeffs(nc_f, n_f as f64);
        let a2 = -c.b0 / c.b1;
        let a3 = solve_3loop_fp(c.b0, c.b1, c.b2);
        let a_ref = a3.unwrap_or(a2);
        let gm1 = c.gm0 * a_ref;
        let gm2 = c.gm0 * a_ref + c.gm1 * a_ref * a_ref;
        let gns_1l_2l = c.gns0 * a2;
        let gns_2l_2l = c.gns0 * a2 + c.gns1 * a2 * a2;
        let gns_2l_3l = a3.map(|a| clean_zero(c.gns0 * a + c.gns1 * a * a));
        let gs_1l_3l = a3.map(|a| clean_zero(c.gs0 * a));
        let status = if gm2 >= 1.0 || gm1 >= 1.0 {
            "chiral-wall"
        } else if a3.is_some_and(|a| (a - a2).abs() / a2 > 0.35) {
            "non-pert-3l"
        } else {
            "pert-bz"
        };
        rows.push(BanksZaksRow {
            n_c,
            n_f,
            x_ratio: clean_zero((n_f as f64) / nc_f),
            a_star_2l: clean_zero(a2),
            a_star_3l: a3.map(clean_zero),
            gm_1l: clean_zero(gm1),
            gm_2l: clean_zero(gm2),
            gns_1l_at_2l: clean_zero(gns_1l_2l),
            gns_2l_at_2l: clean_zero(gns_2l_2l),
            gns_2l_at_3l: gns_2l_3l,
            gs_1l_at_3l: gs_1l_3l,
            status: status.to_string(),
        });
    }
    rows
}

fn summarize_group_ceiling(n_c: usize) -> GroupCeilingSummary {
    let nc_f = n_c as f64;
    let nf_max = ((11.0 * nc_f) / 2.0 - 1e-9).floor() as usize;
    let nf_min = ((34.0 * nc_f.powi(3)) / (13.0 * nc_f * nc_f - 3.0) + 1e-9).ceil() as usize;

    let mut max_pert_gns = 0.0_f64;
    let mut max_pert_gs = 0.0_f64;
    let mut best_pert_nf = nf_max;
    let mut max_wall_gns = 0.0_f64;
    let mut best_wall_nf = nf_max;
    let mut max_wall_gs = 0.0_f64;

    for n_f in (nf_min..=nf_max).rev() {
        let c = su_nc_coeffs(nc_f, n_f as f64);
        let a2 = -c.b0 / c.b1;
        let Some(a3) = solve_3loop_fp(c.b0, c.b1, c.b2) else {
            continue;
        };
        let gm2 = c.gm0 * a3 + c.gm1 * a3 * a3;
        if gm2 > 1.0 {
            continue;
        }
        let gns2 = c.gns0 * a3 + c.gns1 * a3 * a3;
        let gs1 = c.gs0 * a3;
        if gns2 > max_wall_gns {
            max_wall_gns = gns2;
            best_wall_nf = n_f;
        }
        if gs1 > max_wall_gs {
            max_wall_gs = gs1;
        }
        if (a3 - a2).abs() / a2 <= 0.35 && gns2 > max_pert_gns {
            max_pert_gns = gns2;
            max_pert_gs = gs1;
            best_pert_nf = n_f;
        }
    }

    GroupCeilingSummary {
        n_c,
        max_pert_bz_gns_2l_at_3l: clean_zero(max_pert_gns),
        max_pert_bz_gs_1l_at_3l: clean_zero(max_pert_gs),
        best_pert_bz_nf: best_pert_nf,
        max_chiral_wall_gns_2l_at_3l: clean_zero(max_wall_gns),
        best_chiral_wall_nf: best_wall_nf,
        max_chiral_wall_gs_1l_at_3l: clean_zero(max_wall_gs),
        below_two_thirds: max_wall_gns < 2.0 / 3.0,
        below_crab_target: max_wall_gns < CRAB_TARGET_GAMMA_O1,
    }
}

pub fn run_pillar3_conformal_ceilings(d4_sync_qed_diff: f64) -> Pillar3ConformalCeilings {
    // Verify exact SU(3), N_f = 6 rational coefficients against textbook MVV / Tarasov values.
    let c36 = su_nc_coeffs(3.0, 6.0);
    let su3_coeff_check_err = (c36.b0 - 7.0)
        .abs()
        .max((c36.b1 - 26.0).abs())
        .max((c36.b2 - (2857.0 / 2.0 - (5033.0 / 18.0) * 6.0 + (325.0 / 54.0) * 36.0)).abs())
        .max((c36.gns1 - 2.0 * (11744.0 / 243.0 - (256.0 / 81.0) * 6.0)).abs());
    assert!(su3_coeff_check_err < 1e-11);

    let su2_window = scan_group_window(2);
    let su3_window = scan_group_window(3);
    let su4_window = scan_group_window(4);

    // Veneziano scan at N_c = 10000 across x = N_f / N_c.
    let nc_big = 10000usize;
    let xs = [5.4, 5.2, 5.0, 4.8, 4.6, 4.4, 4.2, 4.0, 3.8, 3.6, 3.4, 3.2, 3.0];
    let mut veneziano_scan = Vec::with_capacity(xs.len());
    for &x in &xs {
        let nf = (x * nc_big as f64).round() as usize;
        let c = su_nc_coeffs(nc_big as f64, nf as f64);
        let a2 = -c.b0 / c.b1;
        let a3 = solve_3loop_fp(c.b0, c.b1, c.b2);
        let a_ref = a3.unwrap_or(a2);
        let gm1 = c.gm0 * a_ref;
        let gm2 = c.gm0 * a_ref + c.gm1 * a_ref * a_ref;
        let status = if gm2 >= 1.0 || gm1 >= 1.0 {
            "chiral-wall"
        } else if a3.is_some_and(|a| (a - a2).abs() / a2 > 0.35) {
            "non-pert-3l"
        } else {
            "pert-bz"
        };
        veneziano_scan.push(BanksZaksRow {
            n_c: nc_big,
            n_f: nf,
            x_ratio: x,
            a_star_2l: clean_zero(a2),
            a_star_3l: a3.map(clean_zero),
            gm_1l: clean_zero(gm1),
            gm_2l: clean_zero(gm2),
            gns_1l_at_2l: clean_zero(c.gns0 * a2),
            gns_2l_at_2l: clean_zero(c.gns0 * a2 + c.gns1 * a2 * a2),
            gns_2l_at_3l: a3.map(|a| clean_zero(c.gns0 * a + c.gns1 * a * a)),
            gs_1l_at_3l: a3.map(|a| clean_zero(c.gs0 * a)),
            status: status.to_string(),
        });
    }

    let ceiling_summaries: Vec<GroupCeilingSummary> = [2, 3, 4, 10, 1000]
        .into_iter()
        .map(summarize_group_ceiling)
        .collect();
    let universal_chiral_wall_max_gns = ceiling_summaries
        .iter()
        .map(|s| s.max_chiral_wall_gns_2l_at_3l)
        .fold(0.0_f64, f64::max);

    // First-principles d-dimensional O(1/N_f) verification of T_1(d) = 0, T_2(d) = 8(d - 2)/(d + 2),
    // and Taylor expansion reproducing 1-loop 16/3 and 2-loop -256/27.
    let mut max_spin1_ward_err = 0.0_f64;
    let mut max_spin2_t2_err = 0.0_f64;
    for &mu in &[1.999_f64, 1.99, 1.9, 1.75, 1.5, 1.25] {
        let d: f64 = 2.0 * mu;
        let psi = -((d - 1.0) * (d - 4.0)) / d;
        let v1_n1 = ((d - 2.0) * (d - 2.0)) / d - 1.0;
        let v1_n2 = (d - 2.0).powi(3) / (d * (d + 2.0)) - 1.0;
        let v23_n2 = 4.0 * (d - 2.0) / d;
        let t1 = v1_n1 + psi;
        let t2 = v23_n2 - v1_n2 - psi;
        let t2_exact = 8.0 * (d - 2.0) / (d + 2.0);
        max_spin1_ward_err = max_spin1_ward_err.max(t1.abs());
        max_spin2_t2_err = max_spin2_t2_err.max((t2 - t2_exact).abs());
    }
    let eps = 1e-4;
    let fp = large_nf_f_of_k(eps);
    let fm = large_nf_f_of_k(-eps);
    let c1 = (fp - fm) / (2.0 * eps);
    let c2 = (fp + fm) / (2.0 * eps * eps);
    let large_nf_derivation = LargeNfDerivationCheck {
        max_spin1_ward_err: clean_zero(max_spin1_ward_err),
        max_spin2_t2_formula_err: clean_zero(max_spin2_t2_err),
        taylor_1loop_coeff: clean_zero(c1 * 4.0 / 3.0),
        exact_1loop_coeff: 16.0 / 3.0,
        taylor_2loop_cf_tf_nf: clean_zero(c2 * 16.0 / 9.0),
        exact_2loop_cf_tf_nf: -256.0 / 27.0,
    };

    // High-resolution scan of F(K) on (0, 1) and sign verification on (1, 3/2).
    let mut f_max = f64::NEG_INFINITY;
    let mut k_at_max = 0.0;
    for i in 1..10000 {
        let k = (i as f64) / 10000.0;
        let val = large_nf_f_of_k(k);
        if val > f_max {
            f_max = val;
            k_at_max = k;
        }
    }
    let mut all_neg = true;
    for i in 1..500 {
        let k = 1.0 + 0.5 * (i as f64) / 500.0;
        if large_nf_f_of_k(k) >= 0.0 {
            all_neg = false;
        }
    }

    let sample_ks = [
        0.05, 0.10, 0.20, 0.30, 0.37, 0.40, 0.50, 0.70, 0.90, 1.00, 1.20, 1.35, 1.45,
    ];
    let mut large_nf_curve = Vec::with_capacity(sample_ks.len());
    for &k in &sample_ks {
        let f_val = large_nf_f_of_k(k);
        let gns_su3_nf20 = clean_zero(((4.0 / 3.0) / 10.0) * f_val);
        large_nf_curve.push(LargeNfPoint {
            k_val: k,
            f_of_k: f_val,
            gns_su3_nf20,
            gs_leading_2k: clean_zero(2.0 * k),
        });
    }

    let decades = 1.22e19_f64.log10();
    let crab_target_d4_qed = clean_zero((d4_sync_qed_diff.abs() / 1.0e-15).log10() / decades);

    Pillar3ConformalCeilings {
        crab_target_o1: clean_zero(CRAB_TARGET_GAMMA_O1),
        crab_target_d4_qed,
        su3_coeff_check_err: clean_zero(su3_coeff_check_err),
        su2_window,
        su3_window,
        su4_window,
        veneziano_scan,
        ceiling_summaries,
        universal_chiral_wall_max_gns: clean_zero(universal_chiral_wall_max_gns),
        large_nf_derivation,
        large_nf_f_max_01: clean_zero(f_max),
        large_nf_k_at_max: clean_zero(k_at_max),
        large_nf_f_at_1: large_nf_f_of_k(1.0),
        large_nf_all_negative_on_1_to_3half: all_neg,
        large_nf_curve,
    }
}
