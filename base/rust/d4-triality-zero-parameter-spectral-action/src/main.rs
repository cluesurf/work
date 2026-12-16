use d4_triality_zero_parameter_spectral_action::{
    audit_flavor_pmns, audit_spin10_16l, cell24_spectral_moments, d4_dynkin_automorphisms,
    run_2loop_sm_rg,
};
use serde::Serialize;

#[derive(Serialize)]
struct FullAuditReport {
    d4_dynkin_aut_order: usize,
    fermion_16l: d4_triality_zero_parameter_spectral_action::FermionAudit,
    cell24_spectrum: d4_triality_zero_parameter_spectral_action::Cell24SpectralMoments,
    rg_2loop: d4_triality_zero_parameter_spectral_action::RgUnificationResult,
    flavor: d4_triality_zero_parameter_spectral_action::FlavorAudit,
}

fn main() {
    let report = FullAuditReport {
        d4_dynkin_aut_order: d4_dynkin_automorphisms().len(),
        fermion_16l: audit_spin10_16l(),
        cell24_spectrum: cell24_spectral_moments(),
        rg_2loop: run_2loop_sm_rg(),
        flavor: audit_flavor_pmns(),
    };
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
