use reversible_nonamenable_quantum_reconstruction::{
    verify_kochen_specker_minimality, verify_local_tomography_dimensions,
    verify_lp_born_uniqueness, verify_nonamenable_pointer_scaling, verify_renou_2021_witness,
};
use serde::Serialize;

#[derive(Serialize)]
struct FullReport {
    lp_born_uniqueness: Vec<reversible_nonamenable_quantum_reconstruction::LpDefectEntry>,
    local_tomography: Vec<reversible_nonamenable_quantum_reconstruction::LocalTomographyRow>,
    renou_2021_witness: reversible_nonamenable_quantum_reconstruction::RenouWitnessReport,
    kochen_specker: reversible_nonamenable_quantum_reconstruction::KochenSpeckerReport,
    pointer_scaling: Vec<reversible_nonamenable_quantum_reconstruction::PointerScalingRow>,
    global_unitary_purity_drift: f64,
}

fn main() {
    let lp_born_uniqueness = verify_lp_born_uniqueness();
    let local_tomography = verify_local_tomography_dimensions(6);
    let renou_2021_witness = verify_renou_2021_witness();
    let kochen_specker = verify_kochen_specker_minimality();
    let (pointer_scaling, global_unitary_purity_drift) =
        verify_nonamenable_pointer_scaling(0.2, 6);

    let report = FullReport {
        lp_born_uniqueness,
        local_tomography,
        renou_2021_witness,
        kochen_specker,
        pointer_scaling,
        global_unitary_purity_drift,
    };

    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}
