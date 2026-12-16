#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic non-perturbative numerical engine for:
//! - Exact `Spin(7)` octonionic Majorana-Yukawa positivity (`det(M(m, phi)) = (m^2 + ||phi||^2)^4 >= 0`,
//!   with `det(M) = Pf(M)^2` at `m = 0`) and
//!   Hamming `[8, 4, 4]` Fano sign-symmetry Schur orthogonality forbidding all 28 Majorana bilinears,
//! - Sign-problem-free 4D `D_4` mirror-wall Symmetric Mass Generation (AFMC with exact rank-8
//!   Woodbury updates on `2^4` and `4 x 2^3` tori + Fermion-Bag MDQ Worm MC on `L = 2, 4` tori),
//! - Live `Q = +/-1` `SU(2) subset SU(5)` instantons on 4D `D_4` vs `Z^4` tori (`L = 2, 3, 4`)
//!   with exact clover `Q_geo`, exact Neuberger overlap Ginsparg-Wilson Dirac operator, and exact
//!   integer Atiyah-Singer index `ind(D_ov) = Q = +/-1`,
//! - Live closed-loop Lüscher measure holonomy and finite-spacing `10 + 5bar` Berry-curvature
//!   defect `delta_Phi(a)` comparison between `D_4` and `Z^4` (both exact `S(U(2) x U(1)^3)` block
//!   decomposition and full non-block-diagonal `SU(5)` cross-check).

pub mod instanton_overlap;
pub mod octonion_spin7;
pub mod smg_monte_carlo;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::instanton_overlap::{run_instanton_overlap_audit, InstantonOverlapReport};
use crate::octonion_spin7::{run_octonion_spin7_audit, OctonionSpin7Report};
use crate::smg_monte_carlo::{run_smg_monte_carlo, SmgMonteCarloReport};

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub kramers_octonionic_majorana_positivity_verified: bool,
    pub fano_all_28_bilinears_forbidden_verified: bool,
    pub sign_free_4d_d4_smg_afmc_and_mdq_gap_measured: bool,
    pub exact_q_plus_minus_1_overlap_index_d4_and_z4_verified: bool,
    pub live_q1_su5_luscher_loop_defect_d4_vs_z4_measured: bool,
    pub d4_suppresses_toron_defect_l2: bool,
    pub d4_suppresses_toron_defect_l3: bool,
    pub d4_suppresses_bpst_defect_l3: bool,
    pub full_dynamical_chiral_su5_gauge_mc_solved: bool,
    pub thermodynamic_l_to_infinity_smg_continuum_proved: bool,
    pub all_spacings_q_nonzero_luscher_integrability_proved: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignFreeSmgInstantonReportData {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_octonion_spin7: OctonionSpin7Report,
    pub pillar2_smg_monte_carlo: SmgMonteCarloReport,
    pub pillars345_instanton_overlap: InstantonOverlapReport,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedSignFreeSmgInstantonReport {
    pub payload_sha256: String,
    pub data: SignFreeSmgInstantonReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedSignFreeSmgInstantonReport {
    let p1 = run_octonion_spin7_audit();
    let p2 = run_smg_monte_carlo(smoke);
    let p345 = run_instanton_overlap_audit(smoke);

    let scope_honesty = ScopeHonestyFlags {
        kramers_octonionic_majorana_positivity_verified: p1.num_negative_determinants == 0
            && p1.max_det_identity_rel_error < 1e-11,
        fano_all_28_bilinears_forbidden_verified: p1.all_14_cayley_quartets_invariant
            && p1.all_28_bilinears_forbidden,
        sign_free_4d_d4_smg_afmc_and_mdq_gap_measured: p2.all_afmc_sign_exact_plus_one
            && p2.all_mdq_sign_exact_plus_one
            && p2.smg_gap_strictly_positive_strong_coupling,
        exact_q_plus_minus_1_overlap_index_d4_and_z4_verified: p345.all_q_plus_minus_1_exact
            && p345.max_gw_residual_checked < 1e-10,
        live_q1_su5_luscher_loop_defect_d4_vs_z4_measured: p345.toron_luscher_loop_rows.len() == 4
            && p345.bpst_luscher_loop_rows.len() == 2,
        d4_suppresses_toron_defect_l2: p345.d4_suppresses_toron_defect_l2,
        d4_suppresses_toron_defect_l3: p345.d4_suppresses_toron_defect_l3,
        d4_suppresses_bpst_defect_l3: p345.d4_suppresses_bpst_defect_l3,
        full_dynamical_chiral_su5_gauge_mc_solved: false,
        thermodynamic_l_to_infinity_smg_continuum_proved: false,
        all_spacings_q_nonzero_luscher_integrability_proved: false,
    };

    let data = SignFreeSmgInstantonReportData {
        crate_name: "d4-sign-free-spin7-smg-instanton-measure".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        pillar1_octonion_spin7: p1,
        pillar2_smg_monte_carlo: p2,
        pillars345_instanton_overlap: p345,
        scope_honesty,
    };

    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedSignFreeSmgInstantonReport {
        payload_sha256: digest,
        data,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let report = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&report).expect("deterministic JSON serialization");
    if let Some(out_path) = args.out {
        let p = Path::new(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(p, &json).expect("write JSON report");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instanton_overlap::{constant_flux_u1_phase, GaugeTorus};
    use crate::smg_monte_carlo::D4AnisoTorus;

    #[test]
    fn test_pillar1_octonion_clifford_positivity_and_28_bilinears() {
        let r = run_octonion_spin7_audit();
        assert_eq!(r.num_octonion_generators, 7);
        assert!(r.max_skew_symmetry_error < 1e-14);
        assert!(r.max_clifford_anticommutator_error < 1e-14);
        assert_eq!(r.num_negative_determinants, 0);
        assert!(r.max_det_identity_rel_error < 1e-11);
        assert!(r.min_sampled_determinant >= 0.0);
        assert_eq!(r.fano_symmetry_group_order, 16);
        assert_eq!(r.num_cayley_quartets, 14);
        assert!(r.all_14_cayley_quartets_invariant);
        assert_eq!(r.num_majorana_bilinears, 28);
        assert_eq!(r.max_bilinear_group_average_abs, 0);
        assert!(r.all_28_bilinears_forbidden);
    }

    #[test]
    fn test_d4_torus_coordination_and_skew_kinetic() {
        let t2 = D4AnisoTorus::new([2, 2, 2, 2]);
        let t4 = D4AnisoTorus::new([4, 4, 4, 4]);
        assert_eq!(t2.n_sites, 16);
        assert_eq!(t4.n_sites, 256);
        assert_eq!(t4.undirected_bonds.len(), 3072);
        for nbrs in &t4.neighbors_24 {
            assert_eq!(nbrs.len(), 24);
        }
        let k = t2.build_skew_kinetic();
        for r in 0..16 {
            for c in 0..16 {
                assert!((k[r * 16 + c] + k[c * 16 + r]).abs() < 1e-14);
            }
        }
    }

    #[test]
    fn test_d4_constant_flux_exact_triangle_covariance() {
        // On a D_4 torus L = 3, verify every closed elementary plaquette in the (0, 1) plane
        // has exact flux 2 pi / 9 and in the (2, 3) plane has exact flux -2 pi / 9.
        let l = 3i32;
        let torus = GaugeTorus::new(true, l);
        let expected_01 = 2.0 * std::f64::consts::PI / 9.0;
        let expected_23 = -2.0 * std::f64::consts::PI / 9.0;
        for &c in &torus.basis_coords {
            let mut c_p0 = c;
            c_p0[0] = (c_p0[0] + 1).rem_euclid(l);
            let mut c_p1 = c;
            c_p1[1] = (c_p1[1] + 1).rem_euclid(l);
            let p01 = constant_flux_u1_phase(l, c, [1, 0, 0, 0], 1, -1)
                + constant_flux_u1_phase(l, c_p0, [0, 1, 0, 0], 1, -1)
                - constant_flux_u1_phase(l, c_p1, [1, 0, 0, 0], 1, -1)
                - constant_flux_u1_phase(l, c, [0, 1, 0, 0], 1, -1);
            let diff01 = (p01 - expected_01).sin().abs();
            assert!(diff01 < 1e-13);

            let mut c_p2 = c;
            c_p2[2] = (c_p2[2] + 1).rem_euclid(l);
            let mut c_p3 = c;
            c_p3[3] = (c_p3[3] + 1).rem_euclid(l);
            let p23 = constant_flux_u1_phase(l, c, [0, 0, 1, 0], 1, -1)
                + constant_flux_u1_phase(l, c_p2, [0, 0, 0, 1], 1, -1)
                - constant_flux_u1_phase(l, c_p3, [0, 0, 1, 0], 1, -1)
                - constant_flux_u1_phase(l, c, [0, 0, 0, 1], 1, -1);
            let diff23 = (p23 - expected_23).sin().abs();
            assert!(diff23 < 1e-13);
        }
    }

    #[test]
    fn test_pillar2_sign_free_4d_d4_smg_afmc_and_mdq_worm() {
        let r = run_smg_monte_carlo(true);
        assert!(r.kinetic_l2_skew_err < 1e-14);
        assert!(r.kinetic_l2_min_abs_eig > 1e-3);
        assert!(r.kinetic_2x2x2x4_min_abs_eig > 1e-3);
        assert!(r.all_afmc_sign_exact_plus_one);
        assert!(r.all_mdq_sign_exact_plus_one);
        for row in &r.afmc_rows {
            assert!((row.mean_sign - 1.0).abs() < 1e-12);
            assert!(row.max_woodbury_residual < 1e-8);
        }
        for row in &r.mdq_rows {
            assert!((row.mean_sign - 1.0).abs() < 1e-12);
            assert!(
                (row.monomer_density + row.dimer_density - 1.0).abs() < 1e-14,
                "MDQ density conservation failed on {} g={}",
                row.lattice_label,
                row.coupling_g
            );
            if row.l_side == 4 && row.coupling_g >= 5.5 {
                assert!(row.monomer_density > 0.90);
                assert!(row.extracted_m_mirror > 0.5);
            }
        }
        assert!(r.smg_gap_strictly_positive_strong_coupling);
    }

    #[test]
    fn test_pillar2_deterministic_repeatability() {
        let a = to_pretty_json_deterministic(&run_smg_monte_carlo(true)).unwrap();
        let b = to_pretty_json_deterministic(&run_smg_monte_carlo(true)).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn test_pillars345_q_plus_minus_1_overlap_index_and_luscher_loop() {
        let r = run_instanton_overlap_audit(true);
        assert!(r.all_q_plus_minus_1_exact);
        assert!(r.max_gw_residual_checked < 1e-10);
        for row in &r.instanton_index_rows {
            assert_eq!(row.ind_d_ov, row.target_q);
            assert!(row.min_abs_hw > 1e-3);
            assert_eq!(
                row.q_geo_clover.signum() as i32,
                row.target_q,
                "clover Q_geo sign must match overlap index on {} {}",
                row.background_type,
                row.lattice_name
            );
        }
        assert_eq!(r.toron_luscher_loop_rows.len(), 4);
        assert_eq!(r.bpst_luscher_loop_rows.len(), 2);
        for row in r
            .toron_luscher_loop_rows
            .iter()
            .chain(r.bpst_luscher_loop_rows.iter())
        {
            assert_eq!(row.index_q_5bar, 1);
            assert_eq!(row.index_q_10, 3);
            assert!(row.min_abs_hw_along_loop > 1e-3);
        }
        for na in &r.nonabelian_l2_crosschecks {
            assert_eq!(na.index_q_5bar, 1);
            assert_eq!(na.index_q_10, 3);
            assert!(na.min_abs_hw > 1e-3);
        }
    }

    #[test]
    fn test_full_smoke_report_and_scope_honesty() {
        let a = run_full_audit(true);
        assert_eq!(a.payload_sha256.len(), 64);
        assert!(a.data.scope_honesty.kramers_octonionic_majorana_positivity_verified);
        assert!(a.data.scope_honesty.fano_all_28_bilinears_forbidden_verified);
        assert!(a.data.scope_honesty.sign_free_4d_d4_smg_afmc_and_mdq_gap_measured);
        assert!(a.data.scope_honesty.exact_q_plus_minus_1_overlap_index_d4_and_z4_verified);
        assert!(a.data.scope_honesty.live_q1_su5_luscher_loop_defect_d4_vs_z4_measured);
        assert!(!a.data.scope_honesty.full_dynamical_chiral_su5_gauge_mc_solved);
        assert!(!a.data.scope_honesty.thermodynamic_l_to_infinity_smg_continuum_proved);
        assert!(!a.data.scope_honesty.all_spacings_q_nonzero_luscher_integrability_proved);
    }
}
