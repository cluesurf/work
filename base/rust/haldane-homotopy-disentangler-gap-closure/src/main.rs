#![forbid(unsafe_code)]
#![deny(warnings)]

//! CLI entry point for deterministic verification of the Haldane-path homotopy,
//! center-grouped disentangler preconditioning, and unconditional spectral-gap
//! closure suite (`--smoke`, `--full`, `--out <path>`).

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use haldane_homotopy_disentangler_gap_closure::run_verification_suite;

fn main() {
    let args = RunArgs::parse();
    let smoke = args.is_smoke(true);
    let report = run_verification_suite(smoke);
    let json = to_pretty_json_deterministic(&report).expect("serialize deterministic report");

    if let Some(out_path) = args.out {
        let p = Path::new(&out_path);
        if let Some(parent) = p.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output directory");
            }
        }
        fs::write(p, &json).expect("write report JSON");
        eprintln!(
            "Wrote {} report to {} (payload_sha256={})",
            report.payload.mode, out_path, report.payload_sha256
        );
    } else {
        print!("{json}");
    }
}
