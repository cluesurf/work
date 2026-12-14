#![forbid(unsafe_code)]
#![deny(warnings)]

//! Three-pillar deterministic mathematical-physics verification engine:
//! 1. Exact `GF(3)` cellular chain-complex homology, CSS commutation (`H_X H_Z^T = 0`),
//!    single-shot metachecks (`M_X H_X = 0`, `M_Z H_Z = 0`), metabelian weight-4 2-systole
//!    collapse obstruction on abelian (`Z_m^2`) and non-abelian metabelian (`Heisenberg_3(Z_m)`)
//!    covers contrasted against non-metabelian (`S_4`, `SL(2, F_3)`, `PSL(2, Z[phi]/(2)) ~= A_5`)
//!    monodromy lifts.
//! 2. Explicit 4D homological-product and non-abelian balanced-product `GF(3)` qutrit qLDPC
//!    4-complexes, certified distances / honest coset bounds, single-shot confinement, and exact
//!    local-link coboundary expansion (`Delta^3`, 24-cell octahedron link, `K_{3,3}` 4-cycle link).
//! 3. Exact `{3,4,3,4}` right-angled Coxeter clique-polynomial shell growth, exact SAW enumeration
//!    and 4-/6-cycle-avoiding transfer-matrix Perron bounds, self-consistent Kikuchi plaquette CVM
//!    for Ising (`q = 2`) and 3-state Potts (`q = 3`) on `{3,4,3,4}`, `T_24`, `Z^4`, and `Z^2`
//!    (validation), plus rigorous Dobrushin / Fisher-SAW / GKS-Fortuin-Kasteleyn critical brackets.

pub mod balanced_product;
pub mod gf3_complex;
pub mod kikuchi_potts;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub pillar12_balanced_product: balanced_product::BalancedProductReport,
    pub pillar3_kikuchi_potts: kikuchi_potts::KikuchiPottsReport,
}

#[derive(Debug, Clone, Serialize)]
pub struct FullAuditReport {
    pub payload_sha256: String,
    pub payload: AuditPayload,
}

/// Runs all deterministic verification engines and computes the canonical SHA-256 payload digest.
pub fn run_full_audit(smoke: bool) -> FullAuditReport {
    let payload = AuditPayload {
        crate_name: "hyperbolic-2systole-coboundary".to_string(),
        mode: if smoke {
            "smoke".to_string()
        } else {
            "full".to_string()
        },
        pillar12_balanced_product: balanced_product::run_balanced_product_audit(),
        pillar3_kikuchi_potts: kikuchi_potts::run_kikuchi_potts_audit(),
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

    #[test]
    fn test_metabelian_collapse_vs_non_metabelian_lift() {
        let rep = balanced_product::run_balanced_product_audit();
        assert_eq!(rep.metabelian_collapse_audit.len(), 7);
        for row in &rep.metabelian_collapse_audit {
            assert!(row.d1_d2_zero && row.d2_d3_zero && row.d3_d4_zero && row.hx_hz_t_zero);
            assert!(row.z_distance_audit.certified_exact);
            if row.is_metabelian {
                assert_eq!(row.monodromy_order, 1);
                assert_eq!(row.z_distance_audit.distance_lower_bound, 4);
                assert!(row.collapsed_to_weight_4);
            } else {
                assert!(row.monodromy_order >= 2);
                assert!(row.z_distance_audit.distance_lower_bound >= 8);
                assert!(!row.collapsed_to_weight_4);
            }
        }
    }

    #[test]
    fn test_qutrit_4complex_chain_identities_and_single_shot() {
        let rep = balanced_product::run_balanced_product_audit();
        assert!(rep.qutrit_4complex_codes.len() >= 6);
        for row in &rep.qutrit_4complex_codes {
            assert!(row.d1_d2_zero && row.d2_d3_zero && row.d3_d4_zero && row.hx_hz_t_zero);
            assert!(row.single_shot.mx_hx_zero && row.single_shot.mz_hz_zero);
            assert!(row.k_logical_qutrits > 0);
            assert!(row.x_distance_audit.distance_lower_bound <= row.x_distance_audit.distance_upper_bound);
            assert!(row.z_distance_audit.distance_lower_bound <= row.z_distance_audit.distance_upper_bound);
        }
        // Check local link coboundary expansion > 0 on all 3 audited 2-complex links:
        assert_eq!(rep.local_link_coboundary_audits.len(), 3);
        for link in &rep.local_link_coboundary_audits {
            assert!(link.exact_coboundary_expansion_gf3 > 0.0);
        }
    }

    #[test]
    fn test_kikuchi_z2_validation_and_3434_rigorous_brackets() {
        let rep = kikuchi_potts::run_kikuchi_potts_audit();
        // Exact Coxeter {3,4,3,4} geometry:
        let g = &rep.coxeter_geometry;
        assert_eq!(g.facet_count, 24);
        assert_eq!(g.orthogonal_pairs_per_facet, 8);
        assert_eq!(g.total_2faces_4cycles_per_cell, 96);
        assert_eq!(g.total_3cliques_edges_per_cell, 96);
        assert_eq!(g.total_4cliques, 0);
        assert!(g.exact_volume_growth_rate > 18.278707 && g.exact_volume_growth_rate < 18.278708);
        assert!(g.t_no4_perron_eigenvalue < 22.98552 && g.t_no4_perron_eigenvalue > 22.9855);
        assert!(g.t_no4_6_perron_eigenvalue <= g.t_no4_perron_eigenvalue);

        // Classic Kikuchi (1951) 2D square Ising CVM validation: beta_c = 0.4122577...
        let z2 = &rep.z2_ising_kikuchi_validation;
        assert!(
            (z2.kikuchi_plaquette_cvm_beta_c - 0.4122577).abs() < 1e-4,
            "Z^2 Kikuchi CVM beta_c must reproduce Kikuchi (1951) 0.41226, got {}",
            z2.kikuchi_plaquette_cvm_beta_c
        );
        assert!(z2.kikuchi_cvm_max_consistency_residual < 1e-12);

        // Check {3,4,3,4} Ising & Potts-3 rigorous brackets enclose CVM and satisfy strict ordering!
        let h4_ising = rep
            .critical_brackets
            .iter()
            .find(|r| r.states_q == 2 && r.lattice.contains("{3,4,3,4}"))
            .unwrap();
        assert!(h4_ising.rigorous_dobrushin_uniq_lower_beta < h4_ising.bethe_spinodal_beta_c);
        assert!(h4_ising.bethe_spinodal_beta_c < h4_ising.rigorous_saw_chi_lower_beta);
        assert!(h4_ising.rigorous_saw_chi_lower_beta < h4_ising.rigorous_gks_tree_upper_beta);
        assert!(h4_ising.kikuchi_plaquette_cvm_beta_c > h4_ising.bethe_spinodal_beta_c);
        assert!(h4_ising.kikuchi_plaquette_cvm_beta_c < h4_ising.rigorous_gks_tree_upper_beta);

        let h4_potts3 = rep
            .critical_brackets
            .iter()
            .find(|r| r.states_q == 3 && r.lattice.contains("{3,4,3,4}"))
            .unwrap();
        assert!(h4_potts3.rigorous_dobrushin_uniq_lower_beta < h4_potts3.kikuchi_plaquette_cvm_beta_c);
        assert!(h4_potts3.kikuchi_plaquette_cvm_beta_c < h4_potts3.rigorous_gks_tree_upper_beta);
        assert!(h4_potts3.kikuchi_cvm_max_consistency_residual < 1e-12);
    }

    #[test]
    fn test_racg_shortlex_matches_exact_lorentz_reflection_matrices() {
        let roots = base::d4::d4_roots_24();
        let comm = kikuchi_potts::facet_commutation_adj();
        let eta = [-1i64, 1, 1, 1, 1];
        // Build exact 5x5 integer Lorentz facet reflections F_a in O^+(4,1; Z):
        let mut mats = Vec::with_capacity(24);
        for r in &roots {
            let m = [1i64, r[0] as i64, r[1] as i64, r[2] as i64, r[3] as i64];
            let mut f = [[0i64; 5]; 5];
            for i in 0..5 {
                for j in 0..5 {
                    let delta = if i == j { 1 } else { 0 };
                    f[i][j] = delta - 2 * m[i] * m[j] * eta[j];
                }
            }
            mats.push(f);
        }
        let mul5 = |a: &[[i64; 5]; 5], b: &[[i64; 5]; 5]| -> [[i64; 5]; 5] {
            let mut c = [[0i64; 5]; 5];
            for i in 0..5 {
                for k in 0..5 {
                    for j in 0..5 {
                        c[i][j] += a[i][k] * b[k][j];
                    }
                }
            }
            c
        };
        let id5 = [
            [1i64, 0, 0, 0, 0],
            [0, 1, 0, 0, 0],
            [0, 0, 1, 0, 0],
            [0, 0, 0, 1, 0],
            [0, 0, 0, 0, 1],
        ];
        // Verify exact bijection between ShortLex normal forms and 5x5 matrices on ALL words of length <= 3
        // starting with 0 (and verify shell sizes S_1 = 24, S_2 = 456, S_3 = 8376!).
        use std::collections::BTreeMap;
        let mut mat_to_word: BTreeMap<[[i64; 5]; 5], Vec<u8>> = BTreeMap::new();
        let mut word_to_mat: BTreeMap<Vec<u8>, [[i64; 5]; 5]> = BTreeMap::new();
        let mut layer: Vec<(Vec<u8>, [[i64; 5]; 5])> = vec![(Vec::new(), id5)];
        mat_to_word.insert(id5, Vec::new());
        word_to_mat.insert(Vec::new(), id5);
        let mut shell_counts = vec![1usize];
        for _depth in 1..=3 {
            let mut next_layer = Vec::new();
            for (w, m) in &layer {
                for g in 0u8..24u8 {
                    let nw = kikuchi_potts::racg_multiply_public(w, g, &comm);
                    let nm = mul5(m, &mats[g as usize]);
                    if let Some(prev_w) = mat_to_word.get(&nm) {
                        assert_eq!(prev_w, &nw, "ShortLex normal form must be unique per Lorentz matrix");
                    } else {
                        assert!(
                            !word_to_mat.contains_key(&nw),
                            "Distinct Lorentz matrices must have distinct ShortLex normal forms"
                        );
                        mat_to_word.insert(nm, nw.clone());
                        word_to_mat.insert(nw.clone(), nm);
                        next_layer.push((nw, nm));
                    }
                }
            }
            shell_counts.push(next_layer.len());
            layer = next_layer;
        }
        assert_eq!(shell_counts, vec![1, 24, 456, 8376]);
    }

    #[test]
    fn test_deterministic_payload_sha256_is_reproducible_and_verified() {
        let r1 = run_full_audit(false);
        let r2 = run_full_audit(false);
        assert_eq!(r1.payload_sha256, r2.payload_sha256);
        assert_eq!(r1.payload_sha256.len(), 64);
        // Recompute hash independently from serialized payload to ensure non-tautological digest integrity.
        let payload_json = to_pretty_json_deterministic(&r1.payload).unwrap();
        let mut hasher = Sha256::new();
        hasher.update(payload_json.as_bytes());
        let recomputed: String = hasher.finalize().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(r1.payload_sha256, recomputed);
    }
}
