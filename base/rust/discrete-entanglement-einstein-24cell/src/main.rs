use discrete_entanglement_einstein_24cell::run_full_verification;

fn main() {
    let report = run_full_verification();
    println!("{}", serde_json::to_string_pretty(&report).expect("serialize report"));
}
