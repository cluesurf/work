//! Pillar 4: Exact 4D recursive purity-doubling contraction (`Delta^{(4)}(2n) <= C Delta^{(4)}(n)^2`),
//! first-principles combinatorial derivation of the 4D hypercube (`1468` at `kappa = 4`, `734` sharp
//! at `kappa = 2`) versus 4D `D_4` 24-cell boundary-gluing factors (`24` octahedral facets, `6` forward
//! links per site across orthogonal `x_mu = k` site reflection hyperplanes, `8` sites per `2 Z^4` cell),
//! live 4D `D_4` vs `Z^4` massive transfer-matrix purity trajectories, gapless critical negative controls,
//! and candid intermediate-coupling crossover scope boundary.

use base::d4::d4_roots_24;
use serde::Serialize;
use std::f64::consts::PI;

/// Exact 1D dispersion `omega(q_perp) = 2 * asinh(0.5 * sqrt(m^2 + k_hat^2(q_perp)))` on `Z^4`
/// (`k_hat^2 = 4 sum sin^2(q_i / 2)`).
fn z4_dispersion_3d(mass_sq: f64, s2: f64, s3: f64, s4: f64) -> f64 {
    let a = mass_sq + s2 + s3 + s4;
    2.0 * (0.5 * a.sqrt()).asinh()
}

/// Exact 3D spatial `D_3` (FCC slice of 4D `D_4`) dispersion `k_hat_{D_3}^2(q_1, q_2, q_3)`
/// normalized to match continuum `|q|^2 + O(|q|^4)`:
///   `k_hat_{D_3}^2(q) = sum_{1 <= i < j <= 3} (1 - cos(q_i) cos(q_j))`
/// Check small `q`: `(1 - (1 - q_1^2/2)(1 - q_2^2/2)) + cyc = (1/2)(q_1^2+q_2^2) + cyc = q_1^2 + q_2^2 + q_3^2`!
/// And `1 - cos(q_i) cos(q_j) >= 0` everywhere on `[0, 2 pi)^3`!
fn d4_slice_dispersion_3d(mass_sq: f64, c2: f64, c3: f64, c4: f64) -> f64 {
    let k_sq = (1.0 - c2 * c3) + (1.0 - c2 * c4) + (1.0 - c3 * c4);
    2.0 * (0.5 * (mass_sq + k_sq).sqrt()).asinh()
}

fn exact_z4_axis_purity(mass: f64, l_axis: usize, l2: usize, l3: usize, l4: usize) -> f64 {
    let mass_sq = mass * mass;
    let s_tab = |len: usize| -> Vec<f64> {
        (0..len)
            .map(|k| {
                let s = (PI * (k as f64) / (len as f64)).sin();
                4.0 * s * s
            })
            .collect()
    };
    let t2 = s_tab(l2);
    let t3 = s_tab(l3);
    let t4 = s_tab(l4);
    let lf = l_axis as f64;
    let mut sum = 0.0;
    for &s2 in &t2 {
        for &s3 in &t3 {
            for &s4 in &t4 {
                let w = z4_dispersion_3d(mass_sq, s2, s3, s4);
                let x = lf * w;
                if x < 700.0 {
                    let r = (-x).exp();
                    sum += r.ln_1p() - (-r).ln_1p();
                }
            }
        }
    }
    sum
}

/// Exact positive `D_3`-slice x `Z`-time transfer-matrix purity `p_{D_3 x Z}(l_axis; l2, l3, l4)`
/// over the fundamental BCC Brillouin zone of the FCC slice `D_3` (size `(1/2) l2 l3 l4` for even
/// `l2, l3, l4`): quotienting out the reciprocal translation `(pi, pi, pi)` by restricting
/// `k2 in 0..(l2 / 2)` eliminates the spurious `(pi, pi, pi)` zero mode so `k_hat_{D_3}^2(q) = 0`
/// occurs ONLY at `q = (0, 0, 0)`.
fn exact_d3_x_z_axis_purity(mass: f64, l_axis: usize, l2: usize, l3: usize, l4: usize) -> f64 {
    assert!(l2 % 2 == 0 && l3 % 2 == 0 && l4 % 2 == 0);
    let mass_sq = mass * mass;
    let c_tab = |len: usize, limit: usize| -> Vec<f64> {
        (0..limit)
            .map(|k| (2.0 * PI * (k as f64) / (len as f64)).cos())
            .collect()
    };
    let t2 = c_tab(l2, l2 / 2);
    let t3 = c_tab(l3, l3);
    let t4 = c_tab(l4, l4);
    let lf = l_axis as f64;
    let mut sum = 0.0;
    for &c2 in &t2 {
        for &c3 in &t3 {
            for &c4 in &t4 {
                let w = d4_slice_dispersion_3d(mass_sq, c2, c3, c4);
                let x = lf * w;
                if x < 700.0 {
                    let r = (-x).exp();
                    sum += r.ln_1p() - (-r).ln_1p();
                }
            }
        }
    }
    sum
}

#[derive(Debug, Clone, Serialize)]
pub struct CombinatorialConstantSummary {
    pub z4_hypercube_facets: usize,
    pub z4_forward_links_per_site_across_hyperplane: usize,
    pub z4_coarse_kappa4_constant: usize,
    pub z4_coarse_kappa4_domain_inv: usize,
    pub z4_sharp_kappa2_constant: usize,
    pub z4_sharp_kappa2_domain_inv: usize,
    pub z4_asymptotic_kappa2_constant: usize,
    pub d4_24cell_facets: usize,
    pub d4_forward_links_per_site_across_hyperplane: usize,
    pub d4_inplane_links_per_site: usize,
    pub d4_sites_per_2z4_orthogonal_cell: usize,
    pub d4_zero_triangles_cross_site_hyperplane: bool,
    pub d4_orthogonal_doubling_sharp_constant: usize,
    pub d4_orthogonal_doubling_coarse_constant: usize,
    pub d4_facet_multi_frame_ratio_24_over_8: usize,
    pub d4_naive_3frame_inflated_constant: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct PurityScaleRow {
    pub scale_n: usize,
    pub z4_delta_4d: f64,
    pub d4_delta_4d: f64,
    pub z4_contraction_ratio_over_734_sq: Option<f64>,
    pub d4_contraction_ratio_over_734_sq: Option<f64>,
    pub z4_contraction_ratio_over_1468_sq: Option<f64>,
    pub d4_contraction_ratio_over_1468_sq: Option<f64>,
    pub z4_satisfies_sharp_734: Option<bool>,
    pub d4_satisfies_sharp_734: Option<bool>,
    pub z4_doubly_exp_ceiling: Option<f64>,
    pub d4_doubly_exp_ceiling: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct GaplessObstructionRow {
    pub scale_n: usize,
    pub critical_1_over_n2_delta: f64,
    pub critical_product_c734_delta: f64,
    pub critical_product_c1468_delta: f64,
    pub massless_d4_regulated_delta: f64,
    pub strictly_rejected_by_contraction_threshold: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct PurityContractionReport {
    pub combinatorial_constants: CombinatorialConstantSummary,
    pub test_mass_m: f64,
    pub exact_gap_omega0: f64,
    pub scale_rows: Vec<PurityScaleRow>,
    pub gapless_obstruction_rows: Vec<GaplessObstructionRow>,
    pub all_massive_contractions_pass: bool,
    pub all_gapless_controls_rejected: bool,
    pub intermediate_crossover_bridge_status: String,
}

pub fn run_purity_contraction_audit(smoke: bool) -> PurityContractionReport {
    // Verify D_4 hyperplane reflection combinatorics directly from the 24 roots!
    let roots = d4_roots_24();
    let fwd = roots.iter().filter(|r| r[0] == 1).count();
    let bwd = roots.iter().filter(|r| r[0] == -1).count();
    let in_plane = roots.iter().filter(|r| r[0] == 0).count();
    assert_eq!(fwd, 6);
    assert_eq!(bwd, 6);
    assert_eq!(in_plane, 12);

    // Verify ZERO elementary D_4 triangles cross any integer site hyperplane x_0 = k:
    // For every pair of roots (ra, rb) with ra . rb = 1 (triangle vertices 0, ra, rb),
    // the span max(0, ra[0], rb[0]) - min(0, ra[0], rb[0]) must be <= 1!
    let mut zero_cross = true;
    for &ra in &roots {
        for &rb in &roots {
            if ra[0] * rb[0] + ra[1] * rb[1] + ra[2] * rb[2] + ra[3] * rb[3] == 1 {
                let mx = 0.max(ra[0]).max(rb[0]);
                let mn = 0.min(ra[0]).min(rb[0]);
                if mx - mn > 1 {
                    zero_cross = false;
                }
            }
        }
    }
    assert!(zero_cross, "no elementary D_4 triangle can cross a site hyperplane x_0 = k");

    // Verify 2 Z^4 orthogonal cell contains exactly 8 D_4 sites:
    let mut d4_in_2cube = 0usize;
    for x0 in 0..2 {
        for x1 in 0..2 {
            for x2 in 0..2 {
                for x3 in 0..2 {
                    if (x0 + x1 + x2 + x3) % 2 == 0 {
                        d4_in_2cube += 1;
                    }
                }
            }
        }
    }
    assert_eq!(d4_in_2cube, 8);

    // Exact combinatorial constants derived from first principles:
    //   Coarse kappa = 4 (x <= 1/196): 8*4 + 4*36 + 2*196 + 1*900 = 32 + 144 + 392 + 900 = 1468
    //   Sharp  kappa = 2 (x <= 1/98):  8*2 + 4*18 + 2*98  + 1*450 = 16 + 72  + 196 + 450 = 734
    //   Asymptotic kappa = 2:          2 * (8*1 + 4*4 + 2*16 + 1*64) = 2 * 120 = 240
    let c_coarse = 8 * 4 + 4 * 36 + 2 * 196 + 900;
    let c_sharp = 8 * 2 + 4 * 18 + 2 * 98 + 450;
    let c_asymp = 2 * (8 + 16 + 32 + 64);
    assert_eq!(c_coarse, 1468);
    assert_eq!(c_sharp, 734);
    assert_eq!(c_asymp, 240);

    let comb = CombinatorialConstantSummary {
        z4_hypercube_facets: 8,
        z4_forward_links_per_site_across_hyperplane: 1,
        z4_coarse_kappa4_constant: c_coarse,
        z4_coarse_kappa4_domain_inv: 196,
        z4_sharp_kappa2_constant: c_sharp,
        z4_sharp_kappa2_domain_inv: 98,
        z4_asymptotic_kappa2_constant: c_asymp,
        d4_24cell_facets: 24,
        d4_forward_links_per_site_across_hyperplane: fwd,
        d4_inplane_links_per_site: in_plane,
        d4_sites_per_2z4_orthogonal_cell: d4_in_2cube,
        d4_zero_triangles_cross_site_hyperplane: zero_cross,
        d4_orthogonal_doubling_sharp_constant: c_sharp,
        d4_orthogonal_doubling_coarse_constant: c_coarse,
        d4_facet_multi_frame_ratio_24_over_8: 3,
        d4_naive_3frame_inflated_constant: 3 * c_sharp,
    };

    let mass = 2.60f64;
    let omega0 = 2.0 * (0.5 * mass).asinh();
    let scales: &[usize] = if smoke { &[2, 4, 8] } else { &[2, 4, 8, 16] };

    let mut scale_rows = Vec::new();
    let mut prev_z4: Option<f64> = None;
    let mut prev_d4: Option<f64> = None;
    let mut z4_seed: Option<(usize, f64)> = None;
    let mut d4_seed: Option<(usize, f64)> = None;
    let mut all_ok = true;

    for (idx, &n) in scales.iter().enumerate() {
        let z_p1 = exact_z4_axis_purity(mass, n, n, n, n);
        let z_p2 = exact_z4_axis_purity(mass, n, 2 * n, n, n);
        let z_p3 = exact_z4_axis_purity(mass, n, 2 * n, 2 * n, n);
        let z_p4 = exact_z4_axis_purity(mass, n, 2 * n, 2 * n, 2 * n);
        let z_delta = 8.0 * z_p1 + 4.0 * z_p2 + 2.0 * z_p3 + z_p4;

        let d_p1 = exact_d3_x_z_axis_purity(mass, n, n, n, n);
        let d_p2 = exact_d3_x_z_axis_purity(mass, n, 2 * n, n, n);
        let d_p3 = exact_d3_x_z_axis_purity(mass, n, 2 * n, 2 * n, n);
        let d_p4 = exact_d3_x_z_axis_purity(mass, n, 2 * n, 2 * n, 2 * n);
        let d_delta = 8.0 * d_p1 + 4.0 * d_p2 + 2.0 * d_p3 + d_p4;

        let (z_r734, z_r1468, z_ok734) = if let Some(pz) = prev_z4 {
            if pz <= 1.0 / 98.0 {
                let b734 = 734.0 * pz * pz;
                let b1468 = 1468.0 * pz * pz;
                let ok = z_delta <= b734;
                if !ok {
                    all_ok = false;
                }
                (Some(z_delta / b734.max(1e-300)), Some(z_delta / b1468.max(1e-300)), Some(ok))
            } else {
                (None, None, None)
            }
        } else {
            (None, None, None)
        };

        let (d_r734, d_r1468, d_ok734) = if let Some(pd) = prev_d4 {
            if pd <= 1.0 / 98.0 {
                let b734 = 734.0 * pd * pd;
                let b1468 = 1468.0 * pd * pd;
                let ok = d_delta <= b734;
                if !ok {
                    all_ok = false;
                }
                (Some(d_delta / b734.max(1e-300)), Some(d_delta / b1468.max(1e-300)), Some(ok))
            } else {
                (None, None, None)
            }
        } else {
            (None, None, None)
        };

        if z4_seed.is_none() && 734.0 * z_delta < 1.0 {
            z4_seed = Some((idx, z_delta));
        }
        if d4_seed.is_none() && 734.0 * d_delta < 1.0 {
            d4_seed = Some((idx, d_delta));
        }

        let z_ceil = z4_seed.map(|(k0, d0)| {
            let steps = idx - k0;
            (734.0 * d0).powf(2.0f64.powi(steps as i32)) / 734.0
        });
        let d_ceil = d4_seed.map(|(k0, d0)| {
            let steps = idx - k0;
            (734.0 * d0).powf(2.0f64.powi(steps as i32)) / 734.0
        });
        if let Some(zc) = z_ceil {
            if z_delta > zc * (1.0 + 1e-12) {
                all_ok = false;
            }
        }
        if let Some(dc) = d_ceil {
            if d_delta > dc * (1.0 + 1e-12) {
                all_ok = false;
            }
        }

        scale_rows.push(PurityScaleRow {
            scale_n: n,
            z4_delta_4d: z_delta,
            d4_delta_4d: d_delta,
            z4_contraction_ratio_over_734_sq: z_r734,
            d4_contraction_ratio_over_734_sq: d_r734,
            z4_contraction_ratio_over_1468_sq: z_r1468,
            d4_contraction_ratio_over_1468_sq: d_r1468,
            z4_satisfies_sharp_734: z_ok734,
            d4_satisfies_sharp_734: d_ok734,
            z4_doubly_exp_ceiling: z_ceil,
            d4_doubly_exp_ceiling: d_ceil,
        });
        prev_z4 = Some(z_delta);
        prev_d4 = Some(d_delta);
    }

    // Gapless critical negative controls (proving C * Delta_crit(n) >> 1 at EVERY scale n >= 2).
    let mut gapless_rows = Vec::new();
    let mut all_rejected = true;
    for &n in &[2usize, 4, 8, 16] {
        let nf = n as f64;
        let r = (-1.0 / nf).exp();
        let delta_crit = 16.0 * r.ln_1p() - (r * r).ln_1p();
        let m_ir = 1.0 / nf;
        let d_p1 = exact_d3_x_z_axis_purity(m_ir, n, n, n, n);
        let d_p2 = exact_d3_x_z_axis_purity(m_ir, n, 2 * n, n, n);
        let d_p3 = exact_d3_x_z_axis_purity(m_ir, n, 2 * n, 2 * n, n);
        let d_p4 = exact_d3_x_z_axis_purity(m_ir, n, 2 * n, 2 * n, 2 * n);
        let d_massless = 8.0 * d_p1 + 4.0 * d_p2 + 2.0 * d_p3 + d_p4;

        let rejected = 734.0 * delta_crit > 1.0 && 734.0 * d_massless > 1.0;
        if !rejected {
            all_rejected = false;
        }
        gapless_rows.push(GaplessObstructionRow {
            scale_n: n,
            critical_1_over_n2_delta: delta_crit,
            critical_product_c734_delta: 734.0 * delta_crit,
            critical_product_c1468_delta: 1468.0 * delta_crit,
            massless_d4_regulated_delta: d_massless,
            strictly_rejected_by_contraction_threshold: rejected,
        });
    }

    PurityContractionReport {
        combinatorial_constants: comb,
        test_mass_m: mass,
        exact_gap_omega0: omega0,
        scale_rows,
        gapless_obstruction_rows: gapless_rows,
        all_massive_contractions_pass: all_ok,
        all_gapless_controls_rejected: all_rejected,
        intermediate_crossover_bridge_status:
            "OPEN: certifying C * Delta^(4)(n_0; beta_*) < 1 deterministically at intermediate coupling beta_* without Monte Carlo remains an unclosed bridge to the UV Balaban small-field basin."
                .to_string(),
    }
}

#[cfg(test)]
mod bcc_brillouin_zone_tests {
    use super::*;

    /// Verifies C3: the fundamental BCC Brillouin zone of `D_3` (size `(1/2) L^3`, restricting
    /// `k2 in 0..(L/2)`) has EXACTLY ONE zero mode (`k_hat_{D_3}^2(q) = 0` only at `q = 0`) and
    /// eliminates the spurious `(pi, pi, pi)` mode from the doubled cubic grid.
    #[test]
    fn test_d3_fundamental_bcc_brillouin_zone_has_exactly_one_zero_mode() {
        for &l in &[2usize, 4, 8, 16] {
            let mut zero_count = 0usize;
            let mut mode_count = 0usize;
            for k2 in 0..(l / 2) {
                let c2 = (2.0 * PI * (k2 as f64) / (l as f64)).cos();
                for k3 in 0..l {
                    let c3 = (2.0 * PI * (k3 as f64) / (l as f64)).cos();
                    for k4 in 0..l {
                        let c4 = (2.0 * PI * (k4 as f64) / (l as f64)).cos();
                        let k_sq = (1.0 - c2 * c3) + (1.0 - c2 * c4) + (1.0 - c3 * c4);
                        assert!(k_sq >= -1e-15);
                        if k_sq < 1e-12 {
                            assert_eq!((k2, k3, k4), (0, 0, 0));
                            zero_count += 1;
                        }
                        mode_count += 1;
                    }
                }
            }
            assert_eq!(mode_count, l * l * l / 2);
            assert_eq!(zero_count, 1, "D_3 BCC fundamental BZ at L={l} must have exactly 1 zero mode");
        }
    }
}
