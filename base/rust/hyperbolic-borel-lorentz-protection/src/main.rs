use hyperbolic_borel_lorentz_protection::{
    audit_invariants_4d_subspace, audit_invariants_5d, build_boost_system,
    coxeter3434_generators, enumerate_hyperbolic_shells, run_congruence_mixing_audit,
};
use serde::Serialize;

#[derive(Serialize)]
struct Report {
    invariants_5d: Vec<hyperbolic_borel_lorentz_protection::InvariantAudit>,
    invariants_4d_subspace: Vec<hyperbolic_borel_lorentz_protection::InvariantAudit>,
    congruence_mixing: hyperbolic_borel_lorentz_protection::CongruenceMixingAudit,
    hyperbolic_shells: Vec<hyperbolic_borel_lorentz_protection::HyperbolicShellRow>,
    crab_nebula_r35_bound: f64,
}

fn main() {
    let [r0, r1, r2, r3, r4] = coxeter3434_generators();
    let sys = build_boost_system();

    let wb4_gens = vec![
        sys.sign_flips[0],
        sys.sign_flips[1],
        sys.sign_flips[2],
        sys.sign_flips[3],
        sys.swap12,
        sys.swap23,
        sys.swap34,
    ];

    let report = Report {
        invariants_5d: vec![
            audit_invariants_5d("W(B4) [flat Z^4]", &wb4_gens),
            audit_invariants_5d("W(F4) [flat D4]", &[r0, r1, r2, r3]),
            audit_invariants_5d("Gamma = [3,4,3,4]", &[r0, r1, r2, r3, r4]),
        ],
        invariants_4d_subspace: vec![
            audit_invariants_4d_subspace(
                "W(B3) [flat Z^3]",
                &[
                    sys.sign_flips[0],
                    sys.sign_flips[1],
                    sys.sign_flips[2],
                    sys.swap12,
                    sys.swap23,
                ],
            ),
            audit_invariants_4d_subspace(
                "Gamma_{e4} [3+1D hyperbolic]",
                &[
                    sys.sign_flips[0],
                    sys.sign_flips[1],
                    sys.sign_flips[2],
                    sys.swap12,
                    sys.swap23,
                    sys.boosts[0],
                ],
            ),
        ],
        congruence_mixing: run_congruence_mixing_audit(8),
        hyperbolic_shells: enumerate_hyperbolic_shells(3),
        crab_nebula_r35_bound: (-35.0_f64).exp(),
    };

    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
