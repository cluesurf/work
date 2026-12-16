#![forbid(unsafe_code)]
#![deny(warnings)]

use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct MultiStepCompoundingRow {
    pub steps_k: usize,
    pub d4_kappa_pow_k: f64,
    pub z4_kappa_pow_k: f64,
    pub per_step_ratio_5_pow_k: u64,
    pub matched_scale_length: u64,
    pub matched_scale_d4_kappa_pow_2k: f64,
    pub matched_scale_ratio_25_over_8_pow_k: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PolymerContractionRow {
    pub step_k: usize,
    pub d4_polymer_bound: f64,
    pub z4_polymer_bound: f64,
    pub d4_large_field_suppression_ratio_per_block: f64,
    pub cumulative_large_field_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BalabanMultiStepAudit {
    pub lambda_min_d4: f64,
    pub lambda_max_d4: f64,
    pub kappa_d4: f64,
    pub lambda_min_z4: f64,
    pub lambda_max_z4: f64,
    pub kappa_z4: f64,
    pub single_step_kappa_ratio: f64,
    pub matched_scale_kappa_ratio: f64,
    pub combes_thomas_gap_bandwidth_d4: f64,
    pub combes_thomas_gap_bandwidth_z4: f64,
    pub combes_thomas_ratio_35_over_3: f64,
    pub large_field_action_ratio_5_over_3: f64,
    pub kp_continuum_extension_ratio: f64,
    pub compounding_rows: Vec<MultiStepCompoundingRow>,
    pub polymer_contraction_rows: Vec<PolymerContractionRow>,
    pub d4_fixed_point_ceiling: f64,
    pub z4_fixed_point_ceiling: f64,
}

pub fn run_balaban_multistep_audit() -> BalabanMultiStepAudit {
    let lambda_min_d4: f64 = 10.0 / 3.0;
    let lambda_max_d4: f64 = 16.0 / 3.0;
    let kappa_d4: f64 = lambda_max_d4 / lambda_min_d4; // 8/5 = 1.6
    let lambda_min_z4: f64 = 2.0;
    let lambda_max_z4: f64 = 16.0;
    let kappa_z4: f64 = lambda_max_z4 / lambda_min_z4; // 8.0

    let single_step_kappa_ratio = kappa_z4 / kappa_d4; // 5.0
    let matched_scale_kappa_ratio = kappa_z4 / (kappa_d4 * kappa_d4); // 25/8 = 3.125

    let ct_d4 = 1.0 / (kappa_d4 - 1.0); // 5/3
    let ct_z4 = 1.0 / (kappa_z4 - 1.0); // 1/7
    let ct_ratio = ct_d4 / ct_z4; // 35/3

    let lf_action_ratio = lambda_min_d4 / lambda_min_z4; // 5/3

    // Kotecky-Preiss continuum extension ratio from Work.D4YMMassGapAndCrossoverBridge
    let kp_d4 = (0.636_f64)
        * (-((22.0 / (std::f64::consts::E * 21.0)) * 0.636_f64.powi(4) / (1.0 - 0.636))).exp()
        / (std::f64::consts::E * 21.0);
    let kp_z4_opt = {
        let mut best = 0.0_f64;
        for i in 1..20_000 {
            let r = (i as f64) / 20_001.0;
            let a = (21.0 / (std::f64::consts::E * 20.0)) * r.powi(6) / (1.0 - r);
            if a < 50.0 {
                let m = r * (-a).exp() / (std::f64::consts::E * 20.0);
                if m > best {
                    best = m;
                }
            }
        }
        best
    };
    let kp_continuum_extension_ratio = (2.0 * kp_d4) / kp_z4_opt;

    let mut compounding_rows = Vec::with_capacity(10);
    let mut pow5 = 1_u64;
    for k in 1..=10_usize {
        pow5 *= 5;
        let d4_k = kappa_d4.powi(k as i32);
        let z4_k = kappa_z4.powi(k as i32);
        let d4_2k = kappa_d4.powi((2 * k) as i32);
        compounding_rows.push(MultiStepCompoundingRow {
            steps_k: k,
            d4_kappa_pow_k: d4_k,
            z4_kappa_pow_k: z4_k,
            per_step_ratio_5_pow_k: pow5,
            matched_scale_length: 1_u64 << k,
            matched_scale_d4_kappa_pow_2k: d4_2k,
            matched_scale_ratio_25_over_8_pow_k: z4_k / d4_2k,
        });
    }

    // Benchmark small-field polymer contraction trajectory:
    // E_{k+1} <= rho * E_k + delta_RG with E_0 = 1.0, delta_RG = 0.01.
    // Contraction rate rho scales inversely with Combes-Thomas coercivity; take concrete
    // conservative benchmarks rho_D4 = 0.25, rho_Z4 = 0.75 and large-field parameter c_LF * p0^2 / g^2 = 1.5.
    let e0 = 1.0_f64;
    let delta_rg = 0.01_f64;
    let rho_d4 = 0.25_f64;
    let rho_z4 = 0.75_f64;
    let lf_param = 1.5_f64; // c_LF * p0^2 / g^2
    let per_block_lf_ratio = (-(lambda_min_d4 - lambda_min_z4) * lf_param).exp(); // exp(-4/3 * 1.5) = exp(-2)

    let mut polymer_contraction_rows = Vec::with_capacity(11);
    for k in 0..=10_usize {
        let e_d4 = rho_d4.powi(k as i32) * e0
            + ((1.0 - rho_d4.powi(k as i32)) / (1.0 - rho_d4)) * delta_rg;
        let e_z4 = rho_z4.powi(k as i32) * e0
            + ((1.0 - rho_z4.powi(k as i32)) / (1.0 - rho_z4)) * delta_rg;
        polymer_contraction_rows.push(PolymerContractionRow {
            step_k: k,
            d4_polymer_bound: e_d4,
            z4_polymer_bound: e_z4,
            d4_large_field_suppression_ratio_per_block: per_block_lf_ratio,
            cumulative_large_field_ratio: per_block_lf_ratio.powi(k as i32),
        });
    }

    BalabanMultiStepAudit {
        lambda_min_d4,
        lambda_max_d4,
        kappa_d4,
        lambda_min_z4,
        lambda_max_z4,
        kappa_z4,
        single_step_kappa_ratio,
        matched_scale_kappa_ratio,
        combes_thomas_gap_bandwidth_d4: ct_d4,
        combes_thomas_gap_bandwidth_z4: ct_z4,
        combes_thomas_ratio_35_over_3: ct_ratio,
        large_field_action_ratio_5_over_3: lf_action_ratio,
        kp_continuum_extension_ratio,
        compounding_rows,
        polymer_contraction_rows,
        d4_fixed_point_ceiling: delta_rg / (1.0 - rho_d4),
        z4_fixed_point_ceiling: delta_rg / (1.0 - rho_z4),
    }
}
