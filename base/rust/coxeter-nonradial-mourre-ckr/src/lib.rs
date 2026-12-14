#![forbid(unsafe_code)]
#![deny(warnings)]

//! Three-pillar deterministic spectral geometry, contact scattering, and 4D simplicial `ℤ_2`
//! bosonization verification suite:
//! 1. Non-radial Allard-Froese Mourre positive-commutator analysis on `T_{24}` and `T_4`, plus
//!    non-radial shell-height and Busemann-horosphere commutator audits on unlumped `B_1, B_2` of `W(Γ_{24})`.
//! 2. Exact 1-body, 2-body, and 3-body Birman-Schwinger contact thresholds on `T_{24}` and `W(Γ_{24})`,
//!    Sherman-Morrison resolvent verification, and unitary `M_pair(ζ_{18})` lower-gap arc audits.
//! 3. Complete `96`-qubit CKR fermion bosonization algebra on `∂C_{24}` (`24/24` octahedral closures,
//!    rank `73`, Betti `[1, 0, 0, 1]`) and exact `4,096`-dimensional single-octahedron dynamical
//!    spontaneous plaquette-locking diagonalization across `h/J ∈ [0, 3.0]` with bosonic control.

pub mod ckr_24cell;
pub mod mourre_nonradial;
pub mod scattering_bs;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar1_nonradial_mourre: mourre_nonradial::NonRadialMourreReport,
    pub pillar2_scattering_bs: scattering_bs::ScatteringBSReport,
    pub pillar3_ckr_24cell: ckr_24cell::Ckr24CellReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

/// Runs all three deterministic verification pillars and embeds the SHA-256 hash of the payload.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "coxeter-nonradial-mourre-ckr".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        pillar1_nonradial_mourre: mourre_nonradial::run_nonradial_mourre_audit(),
        pillar2_scattering_bs: scattering_bs::run_scattering_bs_audit(),
        pillar3_ckr_24cell: ckr_24cell::run_ckr_24cell_audit(),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("deterministic payload serialization");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let digest = hasher.finalize();
    let payload_sha256 = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();

    FullAuditReport {
        payload_sha256,
        payload,
    }
}

/// CLI entrypoint supporting `--mode smoke|full`, `--smoke`, `--full`, and `--out <path>`.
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
        fs::write(p, &json).expect("write results JSON");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::DMatrix;

    #[test]
    fn test_busemann_conjugate_sign_on_1d_chain() {
        // 6-site 1D chain A_{i,i+1} = 1 with height β = diag(0, 1, 2, 3, 4, 5).
        // Under the positive outward drift convention B_β = (1/2)([β, A] β + β [β, A]),
        // B_β is skew-symmetric and bulk diagonal entries of [A, B_β] are strictly positive:
        // (+1, +2, +2, +2, +2) before the right boundary (-9).
        let n = 6usize;
        let mut a = DMatrix::zeros(n, n);
        let mut beta = DMatrix::zeros(n, n);
        for i in 0..n {
            beta[(i, i)] = i as f64;
            if i + 1 < n {
                a[(i, i + 1)] = 1.0;
                a[(i + 1, i)] = 1.0;
            }
        }
        let b_beta = mourre_nonradial::continuous_busemann_conjugate(&a, &beta);
        assert!((&b_beta + b_beta.transpose()).norm() < 1e-14);
        let comm = &a * &b_beta - &b_beta * &a;
        let expected_diag = [1.0, 2.0, 2.0, 2.0, 2.0, -9.0];
        for (i, &exp) in expected_diag.iter().enumerate() {
            assert!(
                (comm[(i, i)] - exp).abs() < 1e-13,
                "diagonal {i} got {} expected {exp}",
                comm[(i, i)]
            );
        }
    }

    #[test]
    fn test_pillar1_allard_froese_tree_and_nontautological_mourre() {
        let r = mourre_nonradial::run_nonradial_mourre_audit();

        // Exact T_{24} B_2 (577 sites): exact orthonormal block diagonalization, zero interior entries (all NR sz <= 2).
        assert_eq!(r.tree_t24_b2.total_vertices, 577);
        assert_eq!(r.tree_t24_b2.radial_dim, 3);
        assert_eq!(r.tree_t24_b2.nonradial_dim, 574);
        assert_eq!(r.tree_t24_b2.nontrivial_branch_count, 0);
        assert_eq!(r.tree_t24_b2.interior_entry_count, 0);
        assert!(r.tree_t24_b2.full_b1_interior_nonradial_defect_norm.is_none());
        assert!(r.tree_t24_b2.full_b1_nonradial_window_min_eig.is_none());
        assert!(r.tree_t24_b2.basis_orthonormality_err < 1e-12);
        assert!(r.tree_t24_b2.block_diagonalization_err < 1e-12);
        assert!(r.tree_t24_b2.shell_commutator_identity_err < 1e-10);

        // Exact T_4 B_5 (485 sites): strictly non-vacuous sz >= 3 branches (35 branches, dim 119, 83 interior entries).
        assert_eq!(r.tree_t4_b5.total_vertices, 485);
        assert_eq!(r.tree_t4_b5.nontrivial_branch_count, 35);
        assert_eq!(r.tree_t4_b5.nontrivial_nonradial_dim, 119);
        assert_eq!(r.tree_t4_b5.interior_entry_count, 83);
        assert!(r.tree_t4_b5.basis_orthonormality_err < 1e-12);
        assert!(r.tree_t4_b5.block_diagonalization_err < 1e-12);
        assert!(r.tree_t4_b5.full_b1_interior_nonradial_defect_norm.unwrap() < 1e-12);
        assert!(
            r.tree_t4_b5.full_b1_nonradial_window_min_eig.unwrap()
                >= r.tree_t4_b5.full_b1_nonradial_analytic_floor - 1e-10
        );

        // N = 60 non-tautological B_1 Mourre: ZERO K_left on non-radial fibers, rank-3 on radial!
        assert!(r.t24_n60_nonradial_zero_defect_tail_op_norm < 1e-12);
        assert!(r.t24_n60_radial_rank3_tail_op_norm < 1e-12);
        for w in &r.t24_n60_windows {
            assert!(w.lambda_min_nonradial_zero_kleft >= w.analytic_floor_c0 - 1e-10);
            assert!(w.lambda_min_radial_rank3_kleft >= w.analytic_floor_c0 - 1e-10);
        }

        // Anti-tautology negative control: bulk perturbation must destroy Mourre positivity!
        assert!(r.anti_tautology_perturbed_tail_op_norm > 5.0);
        assert!(r.anti_tautology_perturbed_min_eig < 0.0);

        // W(Γ_{24}) B_1 (25) and B_2 (481): exact bipartiteness, 96 four-cycles, exact [6, 12, 6],
        // exact Theorem 2 commutator identity, and exact zero [β, H_0^{cusp}].
        assert_eq!(r.coxeter_b1.vertices, 25);
        assert_eq!(r.coxeter_b2.vertices, 481);
        assert_eq!(r.coxeter_b2.shell_counts, vec![1, 24, 456]);
        assert_eq!(r.coxeter_b2.horizontal_shell_edges, 0);
        assert_eq!(r.coxeter_b2.four_cycle_shell2_vertices, 96);
        assert!(r.coxeter_b2.shell_commutator_identity_err < 1e-10);
        assert!(r.coxeter_b2.shell_dtd_min_eig >= -1e-12);
        assert_eq!(r.coxeter_b2.cusp_step_counts, [6, 12, 6]);
        assert!(r.coxeter_b2.cusp_h0_busemann_commutator_frob < 1e-13);
        // Naive global shell & Busemann conjugates have genuine negative non-radial obstruction on B_2!
        assert!(r.coxeter_b2.shell_commutator_min_eig < 0.0);
        assert!(r.coxeter_b2.busemann_commutator_min_eig < -100.0);
    }

    #[test]
    fn test_pillar2_birman_schwinger_bethe_and_multibody() {
        let r = scattering_bs::run_scattering_bs_audit();

        // Exact Bethe T_{24} 1-body and 2-body relative-distance (ℓ^∞) thresholds.
        assert!((r.bethe_t24_g_crit_1body - 22.0 / 23.0f64.sqrt()).abs() < 1e-13);
        assert!((r.bethe_t24_g_crit_2body_rel_linf - 44.0 / 23.0f64.sqrt()).abs() < 1e-13);
        assert!(r.bethe_t24_two_body_rel_n60_check_err < 1e-10);

        // Strict three-way non-amenable 2-body hierarchy on T_{24} and T_3:
        //   g_crit^{(2),rel} < g_crit^{(2),TI,ℓ^2} < g_crit^{(2),pin}.
        let h24 = &r.bethe_t24_two_body_hierarchy;
        assert!(h24.g_crit_rel_linf < h24.g_crit_ti_l2);
        assert!(h24.g_crit_ti_l2 < h24.g_crit_pinned);
        assert!((h24.g_crit_ti_l2 - 13.960882).abs() < 1e-4);
        assert!(h24.l2_spherical_conv_err < 1e-7);
        assert!(h24.linf_identity_check_err < 1e-11);

        let h3 = &r.bethe_t3_two_body_hierarchy;
        assert!(h3.g_crit_rel_linf < h3.g_crit_ti_l2);
        assert!(h3.g_crit_ti_l2 < h3.g_crit_pinned);
        assert!((h3.g_crit_ti_l2 - 1.9657).abs() < 2e-3);
        assert!(h3.l2_spherical_conv_err < 1e-6);
        assert!(h3.linf_identity_check_err < 1e-11);

        // g = 12.0 ∈ (9.1746, 13.9609) has zero ℓ^2 discrete spectrum; g = 15.0 > 13.9609 binds in ℓ^2!
        assert!(r.bethe_t24_two_body_g12_l2_bs_spectral_radius < 1.0);
        assert!(r.bethe_t24_two_body_g15_l2_bound_energy > 2.0 * r.bethe_t24_edge);

        // Coupling sweep: zero bound states for g <= 4.0, exact closed-form match for g >= 5.0!
        for row in &r.bethe_coupling_sweep {
            if !row.has_bound_state_exact {
                assert!(row.numerical_top_eig_n180 <= r.bethe_t24_edge + 1e-12);
            } else {
                assert!(row.bound_energy_err.unwrap() < 1e-12);
            }
        }

        // Exact Kesten-McKay quadrature moments and finite 2-/3-body thresholds with convergence.
        assert!(r.km_quadrature_norm_err < 1e-12);
        assert!(r.km_quadrature_m2_err < 1e-11);
        assert!(r.km_quadrature_m4_err < 1e-9);
        assert!(r.bethe_t24_g_crit_2body_pinned_conv_err < 1e-6);
        assert!(r.bethe_t24_g_crit_3body_pinned_conv_err < 1e-7);

        // Exact infinite-chain (N = ∞) Steinberg tail & spectral quadrature checks.
        assert!(r.steinberg_inf_g0_n60_vs_n120_err < 1e-13);
        assert!((r.steinberg_inf_g_crit_1body - 6.220545).abs() < 1e-4);
        assert!(r.steinberg_inf_quad_norm_err < 1e-10);
        assert!(r.steinberg_inf_quad_m2_err < 1e-9);
        assert!(r.steinberg_inf_quad_g0_err < 1e-10);
        assert!(r.steinberg_inf_g_crit_2body_pinned > r.bethe_t24_g_crit_2body_pinned);
        assert!(r.steinberg_inf_g_crit_3body_pinned > r.bethe_t24_g_crit_3body_pinned);

        // Exact Sherman-Morrison residual on B_2(W(Γ_24)) (481 × 481).
        assert!(r.sherman_morrison_b2_residual_frob < 1e-11);

        // Exact 325 × 325 bosonic 2-body diagonalization agrees with 25 × 25 Birman-Schwinger!
        assert_eq!(r.b1_exact_two_body_check.sym_two_body_dim, 325);
        assert!(r.b1_exact_two_body_check.discrepancy < 1e-10);

        // Unitary M_pair(ζ_18) scalar Cayley identity, 13× Bethe margin, and converged 2-body 1D pole!
        assert!(r.unitary_mpair_audit.cayley_scalar_identity_err < 1e-14);
        assert!(r.unitary_mpair_audit.ratio_gcrit_t24_to_zeta18_modulus > 13.0);
        assert!(r.unitary_mpair_audit.one_body_b1_pole_e > 0.09);
        assert!(r.unitary_mpair_audit.one_body_b1_pole_e < 0.12);
        assert!(r.unitary_mpair_audit.one_body_b2_pole_e > 0.11);
        assert!(r.unitary_mpair_audit.one_body_b2_pole_e < 0.14);
        assert!(r.unitary_mpair_audit.two_body_1d_pole_nk512_conv_err < 1e-5);
    }

    #[test]
    fn test_pillar3_ckr_24cell_and_octahedron_locking_with_bosonic_control() {
        let r = ckr_24cell::run_ckr_24cell_audit();

        // Exact ∂C_{24} topology and 96-qubit CKR stabilizer algebra.
        assert_eq!(r.cell24_f_vector, [24, 96, 96, 24]);
        assert_eq!(r.cell24_euler_characteristic, 0);
        assert_eq!(r.cell24_gf2_boundary_ranks, [23, 73, 23]);
        assert_eq!(r.cell24_z2_betti_numbers, [1, 0, 0, 1]);
        assert!(r.cell24_boundary_nilpotency_exact);
        assert!(r.cell24_all_involutions_exact);
        assert!(r.cell24_all_commutations_exact);
        assert_eq!(r.cell24_octahedral_closures_passed, 24);
        assert_eq!(r.cell24_bf_stabilizer_gf2_rank, 73);
        assert_eq!(r.cell24_even_fermion_fock_log2_dim, 23);
        assert_eq!(r.cell24_total_stabilizer_gf2_rank, 96);
        assert!(r.cell24_tjunction_fermionic_count > 0);
        assert_eq!(
            r.cell24_tjunction_fermionic_count,
            r.cell24_tjunction_bosonic_control_count
        );

        // Exact 4,096-dim single octahedron: -1 fermionic vs +1 bosonic control, dual-sector Lanczos!
        assert_eq!(r.oct_hilbert_dim, 4096);
        assert!((r.oct_tjunction_ckr_expectation - (-1.0)).abs() < 1e-14);
        assert!((r.oct_tjunction_bosonic_expectation - 1.0).abs() < 1e-14);
        assert!(r.oct_w6_operator_identity_max_err < 1e-14);
        assert!(r.oct_full_4096_lanczos_vac_max_err < 1e-10);
        assert!(r.oct_full_4096_lanczos_2f_max_err < 1e-10);
        // Matched 2-particle sector sign inversion: <W_6^{bos}>_{2f} = -<W_6^{dyn}>_{2f} across all h/J!
        assert!(r.oct_matched_2f_sign_inversion_max_err < 1e-12);
        // Vacuum CKR equals vacuum bosonic control across all h/J!
        assert!(r.oct_vac_ckr_vs_bos_max_err < 1e-12);

        // Locking regime (h/J = 0): CKR_2f = -1.0, bosonic_2f = +1.0, vac = +1.0!
        let row0 = &r.oct_locking_sweep[0];
        assert_eq!(row0.h_over_j, 0.0);
        assert!((row0.exp_w6_ckr_2f - (-1.0)).abs() < 1e-12);
        assert!((row0.exp_w6_bosonic_2f - 1.0).abs() < 1e-12);
        assert!((row0.exp_w6_vac - 1.0).abs() < 1e-12);
        assert!((row0.avg_plaquette_bf_2f - 1.0).abs() < 1e-12);

        // Paramagnetic melting regime (h/J = 3.0): matched 2f control tracks -CKR_2f, vac melts faster!
        let row_last = r.oct_locking_sweep.last().unwrap();
        assert_eq!(row_last.h_over_j, 3.0);
        assert!(row_last.exp_w6_ckr_2f.abs() < 0.06);
        assert!((row_last.exp_w6_bosonic_2f + row_last.exp_w6_ckr_2f).abs() < 1e-12);
        assert!(row_last.exp_w6_vac.abs() < 0.01);
        assert!(row_last.avg_plaquette_bf_2f < 0.35);
    }

    #[test]
    fn test_full_audit_deterministic_sha256() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
    }
}
