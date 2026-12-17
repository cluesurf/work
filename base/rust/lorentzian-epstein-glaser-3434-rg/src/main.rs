use lorentzian_epstein_glaser_3434_rg::run_full_audit;

fn main() {
    let report = run_full_audit();
    println!(
        "{}",
        serde_json::to_string_pretty(&report).expect("serialize audit report")
    );
}
