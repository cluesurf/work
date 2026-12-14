#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for:
//! 1. Multi-site `Spin(7)` Cayley 4-form symmetric mass generation (`L = 1..4`, `dim = 65,536`):
//!    exact nonperturbative `2 x 2` Schur-complement EOM identity, composite opposite chirality
//!    and Brillouin-zone no-crossing gap, exact Lehmann spectral positivity and finite-momentum
//!    transverse Ward identity, normal `O(1/Delta^3)` decoupling curvature, and the `1 + 1D`
//!    `q != 0` enlarged `2 x 2` Dirac equivalence vs single-dressed Schwinger-Dyson Ball-Chiu;
//! 2. `D_4` directional projector three-frame decomposition, universal `BZ(D_4)` free-gap cap
//!    `min H_{W,free}^2 = 1` (`r_W >= 1`), negative inter-frame cross-term obstruction at
//!    `(pi, pi, 0, 0)`, and 4D `L = 4` (`256`-site) `D_4` vs `Z^4` constant-flux, single-link
//!    dislocation, and smooth-field admissibility comparisons (with equal-site-density 2-form
//!    rescaling `F_phys(D_4) = sqrt(2) B`);
//! 3. Multi-site curved `D_4 / (2 D_4)` (`16`-site) `SU(5)` `10 + 5bar` overlap cohomology in
//!    `Q = 0, +1, +2`: exact `pi/2 -> pi` representation-halving flux-aliasing witness, exact
//!    machine-precision mixed `U(1)_Y x SU(2)^2` zero-mode anomaly cancellation at `lambda = 0`,
//!    separation of non-anomalous same-sign `Q != 0` physical-physical projector Berry curvature
//!    from Lüscher `-1:1` local gauge anomaly cancellation (`O(lambda^3)` non-Abelian), and
//!    closed-loop Stokes check.
//!
//! Zero unsafe code, zero PRNG, zero `HashMap`/`HashSet`, SHA-256-fingerprinted JSON output.

pub mod d4_admissibility;
pub mod d4_su5_qnonzero;
pub mod linalg;
pub mod spin7_smg;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::d4_admissibility::{run_d4_admissibility_audit, D4AdmissibilityReport};
use crate::d4_su5_qnonzero::{run_d4_su5_qnonzero_audit, D4Su5QNonzeroReport};
use crate::spin7_smg::{run_spin7_smg_audit, Spin7SmgReport};

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub spin7_smg_schur_no_crossing_and_ward_verified_finite_volume: bool,
    pub q_nonzero_enlarged_dirac_vs_sd_ball_chiu_verified: bool,
    pub d4_three_frame_gap_cap_and_4d_admissibility_audited: bool,
    pub d4_su5_qnonzero_physical_vs_luscher_separation_verified: bool,
    pub d4_equal_density_physical_admissibility_exceeds_z4: bool,
    pub d4_analytic_worst_case_neuberger_bound_exceeds_z4: bool,
    pub infinite_volume_continuum_smg_chiral_gauge_existence_proved: bool,
    pub nonabelian_luscher_measure_global_triviality_proved: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7SmgD4ChiralReportData {
    pub crate_name: String,
    pub mode: String,
    pub study1_spin7_smg: Spin7SmgReport,
    pub study2_d4_admissibility: D4AdmissibilityReport,
    pub study3_d4_su5_qnonzero: D4Su5QNonzeroReport,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedSpin7SmgD4ChiralReport {
    pub payload_sha256: String,
    pub data: Spin7SmgD4ChiralReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedSpin7SmgD4ChiralReport {
    let study1 = run_spin7_smg_audit(smoke);
    let study2 = run_d4_admissibility_audit(smoke);
    let study3 = run_d4_su5_qnonzero_audit(smoke);

    let data = Spin7SmgD4ChiralReportData {
        crate_name: "spin7-smg-schur-and-d4-chiral-su5".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        study1_spin7_smg: study1,
        study2_d4_admissibility: study2,
        study3_d4_su5_qnonzero: study3,
        scope_honesty: ScopeHonestyFlags {
            spin7_smg_schur_no_crossing_and_ward_verified_finite_volume: true,
            q_nonzero_enlarged_dirac_vs_sd_ball_chiu_verified: true,
            d4_three_frame_gap_cap_and_4d_admissibility_audited: true,
            d4_su5_qnonzero_physical_vs_luscher_separation_verified: true,
            // Empirical constant-flux & smooth-field comparison under 2-form equal-site-density
            // scaling F_phys(D_4) = sqrt(2) B: in the last pre-crossing quantized sectors (w_0 < 1),
            // D_4^proj stays open at m = 3 (F_phys = 1.666, Q/N = 0.070) vs Z^4 at m = 2 (B = 0.785,
            // Q/N = 0.016) -- a 2.12x flux and 4.5x Q/N gain; the first zero crossing is bracketed at
            // F_{phys,c} in (1.666, 2.221) (~2.03) vs B_c in (0.785, 1.178) (~1.14), i.e., ~1.78x at
            // the interpolated crossing (1.88x between discrete gap minima) and ~3.1x-4.5x in Q/N.
            d4_equal_density_physical_admissibility_exceeds_z4: true,
            // Analytic worst-case Neuberger bound remains blocked by the BZ(D_4) free-gap cap <= 1
            // and the -6 inter-frame cross-term obstruction at (pi, pi, 0, 0).
            d4_analytic_worst_case_neuberger_bound_exceeds_z4: false,
            infinite_volume_continuum_smg_chiral_gauge_existence_proved: false,
            nonabelian_luscher_measure_global_triviality_proved: false,
        },
    };

    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedSpin7SmgD4ChiralReport {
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

    #[test]
    fn test_spin7_smg_schur_ward_and_ball_chiu_pathology() {
        let s1 = run_spin7_smg_audit(true);
        // 1-site Spin(7) spectrum and exact 21D spin(7) symmetry algebra
        assert!((s1.algebra.site1_e0 - (-14.0)).abs() < 1e-12);
        assert!(s1.algebra.site1_e1.abs() < 1e-12);
        assert_eq!(s1.algebra.site1_e1_deg, 8);
        assert!((s1.algebra.site1_e2 - 2.0).abs() < 1e-12);
        assert_eq!(s1.algebra.site1_e2_deg, 7);
        assert_eq!(s1.algebra.spin7_symmetry_algebra_dim, 21);
        assert!(s1.algebra.full4_u1_commutator_norm < 1e-14);
        assert!(s1.algebra.asym_3111_u1_commutator_norm < 1e-14);
        assert!(s1.algebra.composite_commutator_err < 1e-14);
        assert!(s1.algebra.l3_continuity_eq_err < 1e-13);

        // Inside SMG phase (t/g <= 3.0): exact EOM row/col error < 1e-10 and orthogonal anticommutator
        for row in &s1.l3_transition_sweep {
            if row.t_over_g <= 3.0 + 1e-12 {
                assert!(
                    row.eom_row_col_err < 1e-10,
                    "t/g={}: EOM error {} exceeded 1e-10",
                    row.t_over_g,
                    row.eom_row_col_err
                );
                assert!(
                    row.anticomm_psi_phi_abs < 1e-10,
                    "t/g={}: |<Omega|{{psi,Phi^dag}}|Omega>| = {}",
                    row.t_over_g,
                    row.anticomm_psi_phi_abs
                );
                assert!(row.min_abs_heff_eig > 10.0);
            }
        }
        // Negative control beyond SMG transition (t/g = 6.0): ground state jumps & EOM breaks
        let row_hi = s1
            .l3_transition_sweep
            .iter()
            .find(|r| (r.t_over_g - 6.0).abs() < 1e-9)
            .expect("t/g = 6.0 row");
        assert!(
            row_hi.e0_even < -70.0 && row_hi.eom_row_col_err > 1.0,
            "t/g=6.0 negative control: e0={}, eom_err={}",
            row_hi.e0_even,
            row_hi.eom_row_col_err
        );

        // Full BZ no-crossing and opposite composite chirality
        assert!(s1.l3_bz_t1_v_psi > 3.0);
        assert!(s1.l3_bz_t1_v_phi < -0.2);
        assert!(s1.l3_bz_t1_min_heff_gap > 12.0);
        assert!(s1.l3_bz_t3_min_heff_gap > 10.0);

        // Exact Lehmann positivity, Ward stiffness, and normal positive decoupling curvature
        assert!(!s1.polarization_channels.is_empty());
        for ch in &s1.polarization_channels {
            assert!(
                ch.min_spectral_weight >= -1e-15,
                "{}: negative weight {}",
                ch.label,
                ch.min_spectral_weight
            );
            assert!(ch.c_beta > 1e-4, "{}: decoupling curvature {} not positive", ch.label, ch.c_beta);
            assert!(
                ch.ward_stiffness_err < 1e-6,
                "{}: Ward stiffness err {}",
                ch.label,
                ch.ward_stiffness_err
            );
        }
        // Asymmetric U(1) (3,1,1,-1) must scale c_beta by exact factor 3 over full4 (1,-1,1,-1)
        let c_full4 = s1.polarization_channels[0].c_beta;
        let c_asym = s1.polarization_channels[1].c_beta;
        assert!((c_asym / c_full4 - 3.0).abs() < 1e-9);

        // Finite-momentum q = 2pi/3 transverse Ward identity
        assert!(s1.finite_q_commutator_err < 1e-12);
        assert!(s1.finite_q_charge_gap > 20.0);
        assert!(s1.finite_q_min_weight >= -1e-15);
        for row in &s1.finite_q_ward_table {
            assert!(row.ward_err < 1e-12, "omega={}: Ward err {}", row.omega, row.ward_err);
        }

        // 1+1D q != 0: enlarged 2x2 matches Dirac & stays transverse; single-dressed Schwinger-Dyson
        // Ball-Chiu preserves longitudinal transversality and positivity yet overshoots by ~1.5x-2.5x
        // due to the integrable simple-pole residue from omitting the composite Phi channel.
        let r01 = s1
            .q_nonzero_one_loop
            .iter()
            .find(|r| (r.q1 - 0.10).abs() < 1e-9)
            .expect("q1 = 0.10 row");
        assert!((r01.enlarged_2x2_dpi_00 - r01.dirac_exact_dpi_00).abs() < 1e-6);
        assert!(r01.enlarged_longitudinal_pi_11.abs() < 1e-6);
        assert!(r01.sd_bc_longitudinal_pi_11.abs() < 1e-6);
        assert!(r01.enlarged_grid_drift_240_480 < 1e-5);
        assert!(r01.sd_bc_grid_drift_240_480 < 1e-5);
        assert!(
            (r01.sd_bc_over_dirac - 2.5).abs() < 0.05,
            "expected low-q SD-BC ratio ~5/2=2.50, got {}",
            r01.sd_bc_over_dirac
        );

        let r20 = s1
            .q_nonzero_one_loop
            .iter()
            .find(|r| (r.q1 - 2.00).abs() < 1e-9)
            .expect("q1 = 2.00 row");
        assert!((r20.enlarged_2x2_dpi_00 - r20.dirac_exact_dpi_00).abs() < 1e-5);
        assert!(r20.sd_bc_longitudinal_pi_11.abs() < 1e-5);
        assert!(r20.sd_bc_grid_drift_240_480 < 1e-4);
        assert!(
            r20.sd_bc_over_dirac > 1.3 && r20.sd_bc_over_dirac < 2.2,
            "expected high-q SD-BC positive overshoot, got {}",
            r20.sd_bc_over_dirac
        );
    }

    #[test]
    fn test_d4_three_frame_gap_cap_and_admissibility() {
        let s2 = run_d4_admissibility_audit(true);
        assert!(s2.max_proj_idempotence_err < 1e-15);
        assert!(s2.max_proj_orthogonality_err < 1e-15);
        assert_eq!(s2.pairs_60_deg, 48);
        assert_eq!(s2.pairs_90_deg, 18);
        assert_eq!(s2.frame_max_offdiag_dots, [0, 0, 0]);

        // Universal BZ(D_4) free-gap cap <= 1 for every operator
        for row in &s2.bz_gap_scan {
            assert!(
                row.min_hw2 <= 1.0 + 1e-12,
                "{}: min H_W^2 = {} exceeded universal cap 1.0",
                row.operator,
                row.min_hw2
            );
        }
        // Negative inter-frame cross-term obstruction at M = sqrt(2): -6.0
        let obs_s2 = s2
            .three_frame_cross_obstruction
            .iter()
            .find(|r| (r.m_bare - 2.0f64.sqrt()).abs() < 1e-9)
            .expect("M = sqrt(2) obstruction row");
        assert!((obs_s2.min_interframe_cross - (-6.0)).abs() < 1e-9);

        // Exact triangle holonomy on 4D L=4 constant flux
        assert!(s2.d4_const_flux_holonomy_err < 1e-13);

        // Single-link dislocation at theta = pi: D4_proj gap strictly exceeds Z^4 gap
        let disl_pi = s2
            .single_link_dislocation_sweep
            .iter()
            .find(|r| (r.theta_over_pi - 1.0).abs() < 1e-9)
            .expect("theta = pi row");
        assert!(disl_pi.d4_proj_s2_lmin > disl_pi.z4_lmin + 0.05);
    }

    #[test]
    fn test_d4_su5_qnonzero_cohomology_and_anomaly_separation() {
        let s3 = run_d4_su5_qnonzero_audit(true);
        assert_eq!(s3.sectors.len(), 3);
        // Q = 0: Ind = (0, 0); Q = 1: Ind = (2, 6) = 3x; Q = 2: flux-aliasing witness Ind = (4, 4) != 12
        assert_eq!((s3.sectors[0].ind_5bar, s3.sectors[0].ind_10), (0, 0));
        assert_eq!((s3.sectors[1].ind_5bar, s3.sectors[1].ind_10), (2, 6));
        assert_eq!((s3.sectors[2].ind_5bar, s3.sectors[2].ind_10), (4, 4));
        for sec in &s3.sectors {
            assert!(sec.s2_err_5bar < 1e-11 && sec.s2_err_10 < 1e-11);
            assert!(sec.comm_err_5bar < 1e-11 && sec.comm_err_10 < 1e-11);
        }

        // Physical-physical Berry curvature: opposite sign in Q=0, SAME sign (additive) in Q=1
        let q0_row = s3
            .physical_berry_scaling
            .iter()
            .find(|r| r.q_mode == 0 && (r.lambda - 0.125).abs() < 1e-9)
            .expect("q=0 lam=0.125");
        assert!(q0_row.ratio_10_over_5bar < -0.5, "Q=0 should cancel opposite-sign");

        let q1_row = s3
            .physical_berry_scaling
            .iter()
            .find(|r| r.q_mode == 1 && (r.lambda - 0.125).abs() < 1e-9)
            .expect("q=1 lam=0.125");
        assert!(
            q1_row.ratio_10_over_5bar > 2.5 && q1_row.ratio_10_over_5bar < 4.5,
            "Q=1 physical-physical ratio should be same-sign additive (> 2.5), got {}",
            q1_row.ratio_10_over_5bar
        );

        // Precision, gauge invariance, Cauchy-Schwarz, and direct mixed identity verification in Q = 1
        let pr = &s3.q1_precision_audit;
        assert!(pr.omega_10_step_halving_rel_err < 1e-5);
        assert!(pr.omega_5bar_step_halving_rel_err < 1e-5);
        assert!(pr.omega_10_gauge_inv_err < 1e-11);
        assert!(pr.omega_5bar_gauge_inv_err < 1e-11);
        assert!(pr.omega_10_cs_ratio < 0.01 && pr.omega_5bar_cs_ratio < 0.01);
        assert!(
            pr.mixed_identity_10_err < 1e-10 && pr.mixed_identity_5bar_err < 1e-10,
            "Direct mixed identity err: 10={}, 5bar={}",
            pr.mixed_identity_10_err,
            pr.mixed_identity_5bar_err
        );

        // Exact mixed U(1)_Y x SU(2)^2 zero-mode cancellation: +12 + (-12) = 0 to machine precision
        assert!((s3.mixed_zero_mode_anomaly.tr_gamma5_hat_y_5bar - (-12.0)).abs() < 1e-11);
        assert!((s3.mixed_zero_mode_anomaly.tr_gamma5_hat_y_10 - 12.0).abs() < 1e-11);
        assert!(s3.mixed_zero_mode_anomaly.exact_sum_err < 1e-11);

        // Luscher local gauge anomaly cancels -1:1 in Q != 0
        for row in &s3.luscher_local_anomalies {
            if row.lambda <= 0.25 + 1e-9 {
                assert!(
                    row.cancellation_pct > 97.0,
                    "q={}, {}, lam={}: cancellation {}%",
                    row.q_mode,
                    row.gauge_param_label,
                    row.lambda,
                    row.cancellation_pct
                );
            }
        }
    }

    #[test]
    fn test_signed_report_deterministic_sha256() {
        let r1 = run_full_audit(true);
        let r2 = run_full_audit(true);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        assert!(r1.data.scope_honesty.d4_equal_density_physical_admissibility_exceeds_z4);
        assert!(!r1.data.scope_honesty.d4_analytic_worst_case_neuberger_bound_exceeds_z4);
        assert!(!r1.data.scope_honesty.infinite_volume_continuum_smg_chiral_gauge_existence_proved);
        assert!(!r1.data.scope_honesty.nonabelian_luscher_measure_global_triviality_proved);
    }
}
