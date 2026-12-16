use coxeter3434_congruence_spectral_gap::{
    burger_sarnak_transfer_tiers, run_congruence_tower_audit,
};

fn main() {
    let tiers = burger_sarnak_transfer_tiers();
    let tower = run_congruence_tower_audit();
    let report = serde_json::json!({
        "transfer_tiers": tiers,
        "congruence_tower": tower,
    });
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
