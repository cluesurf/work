#![forbid(unsafe_code)]
#![deny(warnings)]

use hyperbolic_autonomous_qec_and_state_boundaries::ballistic_and_qec::{
    exact_karlin_mcgregor_mfpt, run_ballistic_audit, run_pless_ternary_code_audit,
    run_thermal_persistence_audit, run_toom_ca_audit,
};
use hyperbolic_autonomous_qec_and_state_boundaries::boundaries_and_swap::{
    run_boundary_rg_audit, run_swap_test_audit,
};
use hyperbolic_autonomous_qec_and_state_boundaries::cosmology_and_sink::{
    run_entropy_sink_audit, run_log_periodic_cmb_audit, run_weinberg_unimodular_audit,
};
use hyperbolic_autonomous_qec_and_state_boundaries::run_full_audit;

#[test]
fn test_ballistic_dispersal_negative_control_vs_euclidean_z4() {
    let audit = run_ballistic_audit();
    assert_eq!(
        audit.shell_counts_depth_0_to_8[0..4],
        [1u128, 24, 456, 8376]
    );
    assert!(audit.hyperbolic_effective_rho_24 < audit.hyperbolic_rho_ceiling);
    assert!(audit.hyperbolic_effective_rho_24 < 0.38);
    let last = audit.return_comparison.last().unwrap();
    assert_eq!(last.step, 24);
    assert!(last.hyperbolic_return_probability < 1e-10);
    assert!(last.euclidean_z4_return_probability > 1e-3);
    assert!(last.euclidean_to_hyperbolic_ratio > 2e7);
    let q_t10 = audit
        .grover_quantum_walk_survival
        .iter()
        .find(|row| row.step == 10)
        .unwrap();
    assert!(q_t10.origin_survival_probability < 5e-3);
}

#[test]
fn test_karlin_mcgregor_exact_poisson_and_4d_vs_2d_separation() {
    let audit = run_thermal_persistence_audit();
    assert_eq!(audit.rows.len(), 18);
    assert!(audit.max_poisson_relative_residual < 1e-15);

    let b2_l16 = audit
        .rows
        .iter()
        .find(|r| r.linear_size == 16 && (r.inverse_temperature - 2.0).abs() < 1e-9)
        .unwrap();
    assert!(b2_l16.gamma_4d_ratio > 27.0);
    assert!(b2_l16.margin_b_int_minus_e_ext > 1.4);
    assert!(b2_l16.tau_4d_qldpc_active > 2.5e21);
    assert!(b2_l16.tau_4d_toric_active > 1.3e11);
    assert!(b2_l16.tau_2d_toric_control < 130.0);
    assert!(b2_l16.tau_supercritical_control < 32.0);
    assert!(b2_l16.tau_4d_qldpc_active / b2_l16.tau_2d_toric_control > 2e19);

    // Direct 2D toric closed-form identity check: M/lambda_0 + M*(M-1)/(2*r)
    let m = 12usize;
    let lam0 = 0.25f64;
    let r = 2.0f64;
    let mut lam = vec![r; m];
    let mut mu = vec![r; m];
    lam[0] = lam0;
    mu[0] = 0.0;
    let (tau, res) = exact_karlin_mcgregor_mfpt(&lam, &mu);
    let closed_form = (m as f64) / lam0 + (m as f64) * ((m - 1) as f64) / (2.0 * r);
    assert!((tau - closed_form).abs() < 1e-12);
    assert!(res < 1e-15);
}

#[test]
fn test_toom_nec_2d_erosion_vs_1d_majority_fixed_point_obstruction() {
    let audit = run_toom_ca_audit();
    assert_eq!(audit.two_dimensional_shapes.len(), 5);
    for shape in &audit.two_dimensional_shapes {
        assert!(shape.monotone_triangle_contraction);
        assert!(shape.steps_to_zero <= shape.initial_triangle_diameter + 1);
    }
    assert_eq!(audit.one_dimensional_fixed_points.len(), 4);
    for ctrl in &audit.one_dimensional_fixed_points {
        assert!(ctrl.strictly_fixed);
        assert_eq!(ctrl.weight_after_100_steps, ctrl.string_length);
    }
    for row in &audit.majority_contraction_margins {
        let exact = row.input_error_rate
            * (1.0 - row.input_error_rate)
            * (1.0 - 2.0 * row.input_error_rate);
        assert!((row.contraction_margin - exact).abs() < 1e-15);
    }
}

#[test]
fn test_pless_ternary_24_12_9_and_punctured_23_1_8_covering_radius_wall() {
    let audit = run_pless_ternary_code_audit();
    assert!(audit.self_dual_exact);
    assert_eq!(audit.total_codewords_enumerated, 531_441);
    assert_eq!(audit.min_distance_24_12, 9);
    assert!(audit.punctured_23_1_commutes);
    assert_eq!(audit.punctured_23_1_distance, 8);
    assert!(audit.coupled_24_1_commutes);
    assert_eq!(audit.coupled_24_1_dz, 9);
    assert_eq!(audit.coupled_24_1_dx, 6);
    assert!(audit.symmetric_24_2_commutes);
    assert_eq!(audit.symmetric_24_2_distance, 6);
    let total_counted: usize = audit.weight_enumerator.iter().map(|w| w.count).sum();
    assert_eq!(total_counted, 531_441);
    for row in &audit.weight_enumerator {
        assert_eq!(row.weight % 3, 0);
    }
}

#[test]
fn test_swap_test_epiphenomenality_and_missing_blanket_control() {
    let audit = run_swap_test_audit();
    assert!(audit.classical_global_bijection_ok);
    assert!(audit.classical_open_divergence_witness);
    assert!(audit.classical_blanket_swap_invariance_ok);
    assert!(audit.quantum_ab_match_trace_distance < 1e-15);
    assert!(audit.quantum_future_a_trace_distance_with_blanket < 1e-15);
    assert!(audit.quantum_bare_a_match_trace_distance < 1e-15);
    assert!(audit.quantum_future_a_trace_distance_without_blanket > 0.13);
}

#[test]
fn test_gomory_hu_cheeger_rg_stability_and_grain_failure_control() {
    let audit = run_boundary_rg_audit();
    assert_eq!(audit.rg_scales.len(), 4);
    assert!(audit.cheeger_rg_maximum_drift < 1e-15);
    assert!(audit.cut_rg_maximum_drift < 1e-15);
    for row in &audit.rg_scales {
        assert!(row.gomory_hu_recovers_exact_cluster);
        assert_eq!(row.submodularity_checks, 400);
        assert_eq!(row.submodularity_violations, 0);
        assert!((row.exact_cut_cluster - 2.0).abs() < 1e-12);
        assert!((row.exact_volume_cluster - 706.0).abs() < 1e-12);
    }
    assert_eq!(audit.grain_control_fine_submod_violations, 0);
    assert_eq!(audit.grain_control_coarse_submod_violations, 0);
    assert_eq!(audit.gaussian_submod_violations, 0);
    assert!(audit.naive_cardinality_fine_recovers_cluster);
    assert!(!audit.naive_cardinality_coarse_recovers_cluster);
    assert!((audit.naive_cardinality_fine_minimum - 1.5).abs() < 1e-12);
    assert!((audit.naive_cardinality_coarse_minimum - 2.2).abs() < 1e-12);
    assert!((audit.grain_control_cheeger_fine - 3.0 / 43.0).abs() < 1e-12);
    assert!((audit.grain_control_cheeger_coarse - 3.0 / 43.0).abs() < 1e-12);
    assert!(audit.gaussian_ssa_minimum_margin > 2e-5);
    assert!(audit.gaussian_gomory_hu_recovers_cluster);
}

#[test]
fn test_weinberg_nogo_and_unimodular_radiative_cancellation() {
    let audit = run_weinberg_unimodular_audit();
    assert!(audit.weinberg_pde_maximum_error < 1e-14);
    assert!(audit.weinberg_minimum_grad_nonzero_shift > 1e-6);
    assert!(audit.unimodular_shift_invariance_maximum_error < 1e-14);
    assert!(audit.unimodular_lambda_int_invariance_maximum_error < 1e-14);
    assert!(audit.kaloper_padilla_sequestering_residual < 1e-14);
}

#[test]
fn test_hyperbolic_3434_log_periodic_cmb_bounds_and_entropy_sink() {
    let cmb = run_log_periodic_cmb_audit();
    assert_eq!(cmb.facet_count_verified, 24);
    assert!(cmb.maximum_facet_inner_product_error < 1e-14);
    assert!((cmb.opposite_translation_trace - 37.0).abs() < 1e-12);
    assert!((cmb.lambda_geo_exact - (3.0 + 2.0 * 2.0f64.sqrt())).abs() < 1e-14);
    assert!(cmb.omega_log_fundamental > 3.564 && cmb.omega_log_fundamental < 3.565);
    assert!(cmb.cmb_limber_visibility_fundamental > 0.63 && cmb.cmb_limber_visibility_fundamental < 0.65);
    assert!(cmb.cmb_limber_visibility_half_step > 0.46 && cmb.cmb_limber_visibility_half_step < 0.47);
    assert!((cmb.planck_m_lat_over_h_p1 - 40.0).abs() < 1e-12);
    assert!((cmb.planck_m_lat_over_h_p2 - 40.0f64.sqrt()).abs() < 1e-12);
    assert!((cmb.cmbs4_m_lat_over_h_p1 - 250.0).abs() < 1e-12);
    assert!((cmb.cmbs4_m_lat_over_h_p2 - 250.0f64.sqrt()).abs() < 1e-12);

    let sink = run_entropy_sink_audit();
    assert_eq!(sink.rows.len(), 16);
    assert!(sink.lambda_vol_cubic_residual < 1e-11);
    assert!((sink.lambda_vol_exact - 18.278707774365984).abs() < 1e-12);
    assert!(sink.asymptotic_surface_to_volume > sink.floor_17_over_18);
    for row in &sink.rows {
        assert!(row.hyperbolic_surface_to_volume > 17.0 / 18.0);
        assert!(row.euclidean_z4_surface_to_volume <= 4.0 / (row.depth as f64) + 1e-12);
    }
    assert!(sink.kl_strictly_monotone);
    assert!(sink.kl_divergence_trace.last().unwrap().kl_divergence < 1e-3);
}

#[test]
fn test_exact_byte_for_byte_determinism() {
    let run_a = run_full_audit(false);
    let run_b = run_full_audit(false);
    assert_eq!(run_a.payload_sha256, run_b.payload_sha256);
    let json_a = base::json::to_pretty_json_deterministic(&run_a).unwrap();
    let json_b = base::json::to_pretty_json_deterministic(&run_b).unwrap();
    assert_eq!(json_a, json_b);
}
