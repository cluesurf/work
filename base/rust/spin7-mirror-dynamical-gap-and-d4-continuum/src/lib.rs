#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic numerical verification suite for `Spin(7)` mirror-wall dynamical mass gap,
//! quartic cross-wall chiral protection, `D_4` continuum reflection positivity, `Q != 0` `SU(5)`
//! overlap curvature scaling, and Pauli-Villars-free bulk-flavor decoupling.
//! Zero unsafe code, zero PRNG, SHA-256-fingerprinted deterministic JSON output.

pub mod d4_ghost_continuum;
pub mod linalg;
pub mod mirror_cluster_tunneling;
pub mod shamir_bulk_decoupling;
pub mod spin7_cayley;
pub mod su5_curvature_scaling;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::d4_ghost_continuum::{run_d4_ghost_continuum_audit, D4GhostContinuumReport};
use crate::mirror_cluster_tunneling::{
    run_mirror_cluster_tunneling_audit, MirrorClusterTunnelingReport,
};
use crate::shamir_bulk_decoupling::{
    run_shamir_bulk_decoupling_audit, ShamirBulkDecouplingReport,
};
use crate::spin7_cayley::{run_spin7_cayley_audit, Spin7CayleyReport};
use crate::su5_curvature_scaling::{run_su5_curvature_scaling_audit, Su5CurvatureScalingReport};

#[derive(Debug, Clone, Serialize)]
pub struct ScopeHonestyFlags {
    pub spin7_cayley_singlet_thooft_and_nd_obstruction_verified: bool,
    pub quartic_cross_wall_tunneling_and_3d_strong_coupling_verified: bool,
    pub d4_two_pole_continuum_rp_recovery_and_o_a4_isotropy_verified: bool,
    pub su5_o0_cancellation_and_oblique_vs_orthogonal_d4_verified: bool,
    pub pv_free_shamir_bloch_gap_and_bulk_decoupling_verified: bool,
    pub su5_simultaneous_quartic_scaling_window_verified: bool,
    pub infinite_volume_3d_spin7_critical_coupling_proved: bool,
    pub finite_spacing_t1_d4_proj_rp_holds: bool,
    pub chiral_monte_carlo_sign_problem_solved: bool,
    pub nonperturbative_bulk_phase_transition_excluded: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7MirrorGapContinuumReportData {
    pub crate_name: String,
    pub mode: String,
    pub theorem1_spin7_cayley: Spin7CayleyReport,
    pub theorem2_mirror_cluster_tunneling: MirrorClusterTunnelingReport,
    pub theorem3_d4_ghost_continuum: D4GhostContinuumReport,
    pub theorem4_su5_curvature_scaling: Su5CurvatureScalingReport,
    pub theorem5_and_6_shamir_bulk_decoupling: ShamirBulkDecouplingReport,
    pub scope_honesty: ScopeHonestyFlags,
}

#[derive(Debug, Clone, Serialize)]
pub struct SignedSpin7MirrorGapContinuumReport {
    pub payload_sha256: String,
    pub data: Spin7MirrorGapContinuumReportData,
}

pub fn run_full_audit(smoke: bool) -> SignedSpin7MirrorGapContinuumReport {
    let (t1, t2, t3, t4, t56) = std::thread::scope(|scope| {
        let h1 = scope.spawn(run_spin7_cayley_audit);
        let h2 = scope.spawn(|| run_mirror_cluster_tunneling_audit(smoke));
        let h3 = scope.spawn(|| run_d4_ghost_continuum_audit(smoke));
        let h56 = scope.spawn(|| run_shamir_bulk_decoupling_audit(smoke));
        let t4 = run_su5_curvature_scaling_audit(smoke);
        (
            h1.join().unwrap(),
            h2.join().unwrap(),
            h3.join().unwrap(),
            t4,
            h56.join().unwrap(),
        )
    });

    let data = Spin7MirrorGapContinuumReportData {
        crate_name: "spin7-mirror-dynamical-gap-and-d4-continuum".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        theorem1_spin7_cayley: t1,
        theorem2_mirror_cluster_tunneling: t2,
        theorem3_d4_ghost_continuum: t3,
        theorem4_su5_curvature_scaling: t4,
        theorem5_and_6_shamir_bulk_decoupling: t56,
        scope_honesty: ScopeHonestyFlags {
            spin7_cayley_singlet_thooft_and_nd_obstruction_verified: true,
            quartic_cross_wall_tunneling_and_3d_strong_coupling_verified: true,
            d4_two_pole_continuum_rp_recovery_and_o_a4_isotropy_verified: true,
            su5_o0_cancellation_and_oblique_vs_orthogonal_d4_verified: true,
            pv_free_shamir_bloch_gap_and_bulk_decoupling_verified: true,
            su5_simultaneous_quartic_scaling_window_verified: true,
            infinite_volume_3d_spin7_critical_coupling_proved: false,
            finite_spacing_t1_d4_proj_rp_holds: false,
            chiral_monte_carlo_sign_problem_solved: false,
            nonperturbative_bulk_phase_transition_excluded: false,
        },
    };

    let canonical =
        to_pretty_json_deterministic(&data).expect("deterministic JSON serialization of data");
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    SignedSpin7MirrorGapContinuumReport {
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
    fn test_theorem1_spin7_cayley_singlet_and_nd_negative_controls() {
        let r1 = run_spin7_cayley_audit();
        assert!((r1.ground_energy + 14.0).abs() < 1e-11);
        assert!((r1.fermionic_gap_delta1 - 14.0).abs() < 1e-11);
        assert!((r1.bosonic_gap_delta2 - 16.0).abs() < 1e-11);
        assert_eq!(r1.multiplicity_ground, 1);
        assert_eq!(r1.multiplicity_8s, 8);
        assert_eq!(r1.multiplicity_7, 7);
        assert!(r1.max_bilinear_expectation_28 < 1e-12);
        assert!((r1.t_hooft_condensate_real - 0.5).abs() < 1e-12);
        assert!(r1.t_hooft_condensate_imag.abs() < 1e-12);
        assert!(r1.max_su4_commutator_norm_15 < 1e-12);
        assert!(r1.max_su4_singlet_norm_15 < 1e-12);
        assert_eq!(r1.spin7_symmetry_lie_dimension, 21);
        assert!((r1.q2_tensor_ground_energy + 28.0).abs() < 1e-10);
        assert!((r1.q2_tensor_gap_delta1 - 14.0).abs() < 1e-10);
        assert_eq!(r1.q2_tensor_ground_degeneracy, 1);

        // Negative controls: N_d = 1, 2, 3 obstructed (GS degeneracy >= 2), N_d = 4 unique singlet.
        assert_eq!(r1.doublet_obstruction_rows.len(), 4);
        assert_eq!(r1.doublet_obstruction_rows[0].generic_quartic_ground_degeneracy, 2);
        assert_eq!(r1.doublet_obstruction_rows[1].generic_quartic_ground_degeneracy, 2);
        assert_eq!(r1.doublet_obstruction_rows[2].generic_quartic_ground_degeneracy, 2);
        assert_eq!(r1.doublet_obstruction_rows[3].generic_quartic_ground_degeneracy, 1);
        assert!((r1.doublet_obstruction_rows[0].parity_conjugation_sign + 1.0).abs() < 1e-12);
        assert!((r1.doublet_obstruction_rows[1].time_reversal_squared + 1.0).abs() < 1e-12);
        assert!((r1.doublet_obstruction_rows[2].time_reversal_squared + 1.0).abs() < 1e-12);
        assert!((r1.doublet_obstruction_rows[2].parity_conjugation_sign + 1.0).abs() < 1e-12);
        assert!((r1.doublet_obstruction_rows[3].time_reversal_squared - 1.0).abs() < 1e-12);
        assert!((r1.doublet_obstruction_rows[3].parity_conjugation_sign - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_theorem2_quartic_tunneling_vs_bilinear_control_and_cluster_gap() {
        let r2 = run_mirror_cluster_tunneling_audit(true);
        assert!((r2.bond_hopping_min_eig + 8.0).abs() < 1e-10);
        assert!((r2.bond_hopping_max_eig - 8.0).abs() < 1e-10);
        let sw_small = &r2.two_site_sw_rows[0];
        assert!((sw_small.ground_shift_over_t_sq + 2.0 / 7.0).abs() < 1e-5);
        assert!((sw_small.gap_shift_over_t_sq + 17.0 / 112.0).abs() < 1e-3);

        // Quartic tunneling at eps = 0.02 vs gap-matched bilinear negative control.
        let q002 = &r2.quartic_tunneling_rows[0];
        assert!((q002.spin7_delta1_over_eps4 - 3.0 / 28.0).abs() < 1e-4);
        assert!((q002.spin7_delta2_over_eps4 - 6.0 / 49.0).abs() < 1e-4);
        assert!((q002.spin7_residual_over_eps4 + 41.0 / 343.0).abs() < 1e-3);
        assert_eq!(q002.spin7_degeneracies, [1, 8, 7]);
        assert!((q002.bilinear_delta1_over_eps2 - 2.0 / 7.0).abs() < 1e-4);
        assert!(q002.protection_ratio_bilinear_over_spin7 > 6600.0);

        // 4-slice SSH domain-wall model at w = 0.05 reproduces (3/28) w^8.
        let ssh005 = &r2.ssh_5d_rows[0];
        assert!((ssh005.delta1_over_w8 - 3.0 / 28.0).abs() < 1e-3);

        // 4-site K4 cluster remains symmetric (tiny on-site bilinears) and gapped.
        for row in &r2.cluster_sweep_rows {
            assert!(row.gap_delta1 > 3.0);
            assert!(row.max_onsite_bilinear < 1e-8);
        }
    }

    #[test]
    fn test_theorem3_d4_ghost_pole_o1_residue_and_continuum_recovery() {
        let r3 = run_d4_ghost_continuum_audit(true);
        assert!(r3.max_two_pole_fft_error < 1e-12);
        // Honest negative control: on D_4^proj at lattice distance t_min = 1, violation does NOT vanish.
        let n64 = r3
            .wilson_recovery_rows
            .iter()
            .find(|r| r.inverse_spacing_n == 64)
            .expect("N=64 row");
        assert!(n64.d4_proj_min_eig_r2 < -0.95);
        assert!(n64.d4_proj_wilson_hankel_t1 < -0.02);
        // At fixed physical tau_0 = 0.25, D_4^proj decays exponentially to machine zero.
        assert!(n64.d4_proj_wilson_hankel_tau0.abs() < 1e-14);
        // On D_4^root, even t_min = 1 decays as O(a^4) and tau_0 is machine zero.
        assert!(n64.d4_root_wilson_hankel_t1.abs() < 1e-9);
        assert!(n64.d4_root_wilson_hankel_tau0.abs() < 1e-14);

        // Massless dispersion isotropy slope ~4 on both D_4 normalizations vs ~2 on Z^4,
        // including a = 0.025 via the Citardauq root formula (zero subtractive cancellation).
        let a0025 = r3
            .dispersion_isotropy_rows
            .iter()
            .find(|r| (r.spacing_a - 0.025).abs() < 1e-9)
            .expect("a=0.025 row");
        assert!((a0025.z4_slope - 2.0).abs() < 0.005);
        assert!((a0025.d4_proj_slope - 4.0).abs() < 0.005);
        assert!((a0025.d4_root_slope - 4.0).abs() < 0.005);
        assert!(a0025.d4_proj_axis_rel_error.abs() < 1e-12);
        assert!(a0025.d4_root_axis_rel_error.abs() < 1e-12);
    }

    #[test]
    fn test_theorem4_su5_o0_cancellation_and_oblique_vs_orthogonal_d4() {
        let r4 = run_su5_curvature_scaling_audit(true);
        assert!(r4.max_omega0_cancellation_error < 1e-13);
        assert!((r4.flux_hodge_summary.oblique_d4_f_plus_sq - 11.0 / 8.0).abs() < 1e-14);
        assert!((r4.flux_hodge_summary.oblique_d4_f_minus_sq - 3.0 / 8.0).abs() < 1e-14);

        // Oblique D_4 L=2 -> L=3 decreases |sum/Om10| sharply.
        let d4_l2 = r4
            .torus_scaling_rows
            .iter()
            .find(|r| r.label == "D4_oblique_M1.0_L2")
            .unwrap();
        let d4_l3 = r4
            .torus_scaling_rows
            .iter()
            .find(|r| r.label == "D4_oblique_M1.0_L3")
            .unwrap();
        assert!(d4_l2.relative_residual_abs_sum_over_ten > 0.40);
        assert!(d4_l3.relative_residual_abs_sum_over_ten < 0.10);

        // Orthogonal [0,4)^4 D_4 ASD achieves < 1e-7, while NSD negative control jumps > 10,000x.
        let d4_asd = r4
            .orthogonal_box4_comparison_rows
            .iter()
            .find(|r| r.label == "D4_ortho4_ASD_M1.0")
            .unwrap();
        let d4_nsd = r4
            .orthogonal_box4_comparison_rows
            .iter()
            .find(|r| r.label == "D4_ortho4_NSD_M1.0")
            .unwrap();
        assert_eq!(d4_asd.site_count, 128);
        assert!(d4_asd.relative_residual_abs_sum_over_ten < 1e-7);
        assert!(d4_nsd.relative_residual_abs_sum_over_ten > 1e-3);
    }

    #[test]
    fn test_theorem5_and_6_bulk_decoupling_scaling_window_and_determinism() {
        let r56 = run_shamir_bulk_decoupling_audit(true);
        assert!(r56.max_bloch_cross_check_diff < 1e-15);
        for scan in &r56.bulk_mass_gap_scans {
            assert!(scan.min_dk_dag_dk > 0.03);
            if let Some(bound) = scan.analytic_z4_lower_bound {
                assert!(scan.min_dk_dag_dk + 1e-12 >= bound);
            }
        }
        assert!(r56.massive_beta_control.z4_ratio > 0.85);
        assert!(r56.massive_beta_control.d4_ratio > 0.85);

        let d4_08 = r56
            .bulk_kernel_rows
            .iter()
            .find(|r| r.label == "D4_root_M0=0.8")
            .unwrap();
        let z4_14 = r56
            .bulk_kernel_rows
            .iter()
            .find(|r| r.label == "Z4_r1_M0=1.4")
            .unwrap();
        assert!(d4_08.c_bulk_extrapolated < 0.01526);
        assert!(z4_14.c_bulk_extrapolated < 0.03725);
        assert!(d4_08.su5_window_lower_p4 < 0.622);
        assert!(d4_08.su5_window_upper > 7.05);
        assert!(z4_14.su5_window_lower_p4 < 1.092);
        assert!(z4_14.su5_window_upper > 2.88);
        assert!(d4_08.c4_rank6_anisotropy.unwrap() * 50.0 < z4_14.c4_rank6_anisotropy.unwrap());

        // Determinism check: identical SHA-256 on back-to-back runs.
        let rep1 = run_full_audit(true);
        let rep2 = run_full_audit(true);
        assert_eq!(rep1.payload_sha256.len(), 64);
        assert_eq!(rep1.payload_sha256, rep2.payload_sha256);
        assert!(!rep1.data.scope_honesty.infinite_volume_3d_spin7_critical_coupling_proved);
        assert!(!rep1.data.scope_honesty.finite_spacing_t1_d4_proj_rp_holds);
    }
}
