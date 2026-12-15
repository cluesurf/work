#![forbid(unsafe_code)]
#![deny(warnings)]

//! Autonomous quantum memory persistence, parameter-free subsystem boundaries,
//! and discrete scale-invariance bounds on four-dimensional hyperbolic `{3,4,3,4}` honeycombs.
//!
//! Strictly deterministic (`zero PRNG`), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`.

pub mod ballistic_and_qec;
pub mod boundaries_and_swap;
pub mod cosmology_and_sink;

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::ballistic_and_qec::{
    run_ballistic_audit, run_pless_ternary_code_audit, run_thermal_persistence_audit,
    run_toom_ca_audit, BallisticAudit, PlessTernaryCodeAudit, ThermalPersistenceAudit, ToomAudit,
};
use crate::boundaries_and_swap::{
    run_boundary_rg_audit, run_swap_test_audit, BoundaryRgAudit, SwapTestAudit,
};
use crate::cosmology_and_sink::{
    run_entropy_sink_audit, run_log_periodic_cmb_audit, run_weinberg_unimodular_audit,
    EntropySinkAudit, LogPeriodicCmbAudit, WeinbergUnimodularAudit,
};

#[derive(Debug, Clone, Serialize)]
pub struct AuditPayload {
    pub crate_name: String,
    pub mode: String,
    pub ballistic: BallisticAudit,
    pub thermal_persistence: ThermalPersistenceAudit,
    pub toom_ca: ToomAudit,
    pub pless_ternary_code: PlessTernaryCodeAudit,
    pub swap_test: SwapTestAudit,
    pub boundaries_rg: BoundaryRgAudit,
    pub weinberg_unimodular: WeinbergUnimodularAudit,
    pub log_periodic_cmb: LogPeriodicCmbAudit,
    pub entropy_sink: EntropySinkAudit,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditEnvelope {
    pub payload: AuditPayload,
    pub payload_sha256: String,
}

pub fn run_full_audit(smoke: bool) -> AuditEnvelope {
    let payload = AuditPayload {
        crate_name: "hyperbolic-autonomous-qec-and-state-boundaries".to_string(),
        mode: if smoke { "smoke" } else { "full" }.to_string(),
        ballistic: run_ballistic_audit(),
        thermal_persistence: run_thermal_persistence_audit(),
        toom_ca: run_toom_ca_audit(),
        pless_ternary_code: run_pless_ternary_code_audit(),
        swap_test: run_swap_test_audit(),
        boundaries_rg: run_boundary_rg_audit(),
        weinberg_unimodular: run_weinberg_unimodular_audit(),
        log_periodic_cmb: run_log_periodic_cmb_audit(),
        entropy_sink: run_entropy_sink_audit(),
    };
    let payload_json =
        to_pretty_json_deterministic(&payload).expect("payload serializes deterministically");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    AuditEnvelope {
        payload,
        payload_sha256,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(false);
    let envelope = run_full_audit(smoke);
    let json = to_pretty_json_deterministic(&envelope).expect("envelope serializes");
    if let Some(out_path) = args.out {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create parent directory");
            }
        }
        fs::write(&out_path, &json).expect("write results.json");
        eprintln!(
            "wrote {} (mode={}, payload_sha256={})",
            out_path, envelope.payload.mode, envelope.payload_sha256
        );
    } else {
        print!("{json}");
    }
}
