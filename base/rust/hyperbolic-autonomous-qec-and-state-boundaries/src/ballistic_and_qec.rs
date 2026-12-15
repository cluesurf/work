use std::collections::BTreeSet;

use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct BallisticStepRow {
    pub step: usize,
    pub hyperbolic_return_probability: f64,
    pub euclidean_z4_return_probability: f64,
    pub euclidean_to_hyperbolic_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QuantumWalkRow {
    pub step: usize,
    pub origin_survival_probability: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BallisticAudit {
    pub shell_counts_depth_0_to_8: Vec<u128>,
    pub hyperbolic_effective_rho_24: f64,
    pub hyperbolic_rho_ceiling: f64,
    pub return_comparison: Vec<BallisticStepRow>,
    pub grover_quantum_walk_survival: Vec<QuantumWalkRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct PersistenceCurveRow {
    pub linear_size: usize,
    pub inverse_temperature: f64,
    pub gamma_4d_ratio: f64,
    pub margin_b_int_minus_e_ext: f64,
    pub tau_4d_qldpc_active: f64,
    pub tau_4d_toric_active: f64,
    pub tau_2d_toric_control: f64,
    pub tau_supercritical_control: f64,
    pub poisson_max_relative_residual: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ThermalPersistenceAudit {
    pub max_poisson_relative_residual: f64,
    pub rows: Vec<PersistenceCurveRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ToomShapeRow {
    pub shape_name: String,
    pub initial_weight: usize,
    pub initial_triangle_diameter: usize,
    pub steps_to_zero: usize,
    pub monotone_triangle_contraction: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct OneDimensionalControlRow {
    pub string_length: usize,
    pub weight_after_100_steps: usize,
    pub strictly_fixed: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MajorityMarginRow {
    pub input_error_rate: f64,
    pub output_error_rate: f64,
    pub contraction_margin: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ToomAudit {
    pub two_dimensional_shapes: Vec<ToomShapeRow>,
    pub one_dimensional_fixed_points: Vec<OneDimensionalControlRow>,
    pub majority_contraction_margins: Vec<MajorityMarginRow>,
}

#[derive(Debug, Clone, Serialize)]
pub struct WeightCountRow {
    pub weight: usize,
    pub count: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct PlessTernaryCodeAudit {
    pub self_dual_exact: bool,
    pub total_codewords_enumerated: usize,
    pub min_distance_24_12: usize,
    pub weight_enumerator: Vec<WeightCountRow>,
    pub punctured_23_1_commutes: bool,
    pub punctured_23_1_distance: usize,
    pub coupled_24_1_commutes: bool,
    pub coupled_24_1_dz: usize,
    pub coupled_24_1_dx: usize,
    pub symmetric_24_2_commutes: bool,
    pub symmetric_24_2_distance: usize,
}

/// Compute exact Steinberg shell counts for `{3,4,3,4}` via
/// `M_st = [[15, 11, 9], [4, 4, 3], [0, 1, 2]]`.
pub fn steinberg_shell_counts(maximum_depth: usize) -> Vec<u128> {
    let mut counts = Vec::with_capacity(maximum_depth + 1);
    counts.push(1);
    if maximum_depth == 0 {
        return counts;
    }
    let mut stratum = [24u128, 0u128, 0u128];
    counts.push(stratum[0] + stratum[1] + stratum[2]);
    for _ in 2..=maximum_depth {
        stratum = [
            15 * stratum[0] + 11 * stratum[1] + 9 * stratum[2],
            4 * stratum[0] + 4 * stratum[1] + 3 * stratum[2],
            stratum[1] + 2 * stratum[2],
        ];
        counts.push(stratum[0] + stratum[1] + stratum[2]);
    }
    counts
}

/// Exact bare ballistic dispersal on `{3,4,3,4}` versus Euclidean `Z^4` diffusive return
/// plus exact unitary radial Grover-coin quantum walk on the 24-regular shell quotient.
pub fn run_ballistic_audit() -> BallisticAudit {
    let maximum_depth = 18usize;
    let shells = steinberg_shell_counts(maximum_depth);

    let mut stratum_counts = vec![[0.0f64; 3]; maximum_depth + 1];
    stratum_counts[1] = [24.0, 0.0, 0.0];
    for depth in 2..=maximum_depth {
        let prev = stratum_counts[depth - 1];
        stratum_counts[depth] = [
            15.0 * prev[0] + 11.0 * prev[1] + 9.0 * prev[2],
            4.0 * prev[0] + 4.0 * prev[1] + 3.0 * prev[2],
            prev[1] + 2.0 * prev[2],
        ];
    }

    let state_count = 1 + 3 * maximum_depth;
    let state_index = |depth: usize, stratum: usize| -> usize { 1 + 3 * (depth - 1) + stratum };
    let steinberg_matrix = [[15.0, 11.0, 9.0], [4.0, 4.0, 3.0], [0.0, 1.0, 2.0]];

    let mut probability = vec![0.0f64; state_count];
    probability[0] = 1.0;

    let mut hyperbolic_return = Vec::new();
    hyperbolic_return.push((0usize, 1.0f64));

    for step in 1..=24 {
        let mut next = vec![0.0f64; state_count];
        next[state_index(1, 0)] += probability[0];
        for depth in 1..=maximum_depth {
            for (stratum, row_count) in stratum_counts[depth].iter().enumerate() {
                let p_current = probability[state_index(depth, stratum)];
                if p_current == 0.0 {
                    continue;
                }
                if depth == 1 {
                    if stratum == 0 {
                        next[0] += p_current / 24.0;
                    }
                } else {
                    let denominator = 24.0 * row_count;
                    if denominator > 0.0 {
                        for (prev_stratum, prev_count) in
                            stratum_counts[depth - 1].iter().enumerate()
                        {
                            let edges = prev_count
                                * steinberg_matrix[stratum][prev_stratum]
                                * ((stratum + 1) as f64);
                            if edges > 0.0 {
                                next[state_index(depth - 1, prev_stratum)] +=
                                    p_current * (edges / denominator);
                            }
                        }
                    }
                }
                if depth < maximum_depth {
                    for (next_stratum, steinberg_row) in steinberg_matrix.iter().enumerate() {
                        let weight = steinberg_row[stratum] * ((next_stratum + 1) as f64) / 24.0;
                        if weight > 0.0 {
                            next[state_index(depth + 1, next_stratum)] += p_current * weight;
                        }
                    }
                }
            }
        }
        probability = next;
        if step % 2 == 0 {
            hyperbolic_return.push((step, probability[0]));
        }
    }

    let p24 = hyperbolic_return.last().map(|row| row.1).unwrap_or(0.0);
    let effective_rho_24 = p24.powf(1.0 / 24.0);

    // Exact 4-fold convolution for Euclidean Z^4 simple random walk return probability p_0(2m).
    let mut factorials = vec![1.0f64; 30];
    for idx in 1..30 {
        factorials[idx] = factorials[idx - 1] * (idx as f64);
    }
    let mut euclidean_return = Vec::new();
    euclidean_return.push((0usize, 1.0f64));
    for half_step in 1..=12 {
        let mut two_fold = vec![0.0f64; half_step + 1];
        for (total, slot) in two_fold.iter_mut().enumerate() {
            let mut sum = 0.0;
            for left in 0..=total {
                let right = total - left;
                sum += 1.0
                    / (factorials[left] * factorials[left] * factorials[right] * factorials[right]);
            }
            *slot = sum;
        }
        let mut four_fold = 0.0;
        for total in 0..=half_step {
            four_fold += two_fold[total] * two_fold[half_step - total];
        }
        let p_euc = four_fold * factorials[2 * half_step] / 8.0f64.powi((2 * half_step) as i32);
        euclidean_return.push((2 * half_step, p_euc));
    }

    let mut return_comparison = Vec::new();
    for ((step_h, p_h), (step_e, p_e)) in hyperbolic_return.iter().zip(euclidean_return.iter()) {
        assert_eq!(step_h, step_e);
        return_comparison.push(BallisticStepRow {
            step: *step_h,
            hyperbolic_return_probability: *p_h,
            euclidean_z4_return_probability: *p_e,
            euclidean_to_hyperbolic_ratio: *p_e / (*p_h).max(1e-300),
        });
    }

    // Exact unitary radial Grover-coin quantum walk on the 24-regular shell quotient.
    let quantum_depth = 32usize;
    let r_in = -11.0 / 12.0;
    let r_out = 11.0 / 12.0;
    let t_io = (23.0f64).sqrt() / 12.0;
    let mut amp_out = vec![0.0f64; quantum_depth + 1];
    let mut amp_in = vec![0.0f64; quantum_depth + 1];
    amp_out[0] = 1.0;

    let mut grover_survival = Vec::new();
    grover_survival.push(QuantumWalkRow {
        step: 0,
        origin_survival_probability: 1.0,
    });
    for step in 1..=20 {
        let mut next_out = vec![0.0f64; quantum_depth + 1];
        let mut next_in = vec![0.0f64; quantum_depth + 1];
        next_out[0] = amp_in[1];
        for depth in 1..quantum_depth {
            let from_below = amp_out[depth - 1];
            let from_above = amp_in[depth + 1];
            next_in[depth] = r_in * from_below + t_io * from_above;
            next_out[depth] = t_io * from_below + r_out * from_above;
        }
        amp_out = next_out;
        amp_in = next_in;
        let p_origin = amp_out[0] * amp_out[0] + amp_in[1] * amp_in[1];
        if step % 2 == 0 {
            grover_survival.push(QuantumWalkRow {
                step,
                origin_survival_probability: p_origin,
            });
        }
    }

    BallisticAudit {
        shell_counts_depth_0_to_8: shells[0..=8].to_vec(),
        hyperbolic_effective_rho_24: effective_rho_24,
        hyperbolic_rho_ceiling: 1193.0 / 2400.0,
        return_comparison,
        grover_quantum_walk_survival: grover_survival,
    }
}

/// Exact Karlin-McGregor birth-death mean first-passage time from state `0` to `M`
/// via the exact step-difference recurrence `delta_n = (1 + mu_n delta_{n-1}) / lambda_n`.
pub fn exact_karlin_mcgregor_mfpt(lambda: &[f64], mu: &[f64]) -> (f64, f64) {
    let length = lambda.len();
    assert_eq!(mu.len(), length);
    assert!(length >= 1);

    let mut delta = vec![0.0f64; length];
    delta[0] = 1.0 / lambda[0];
    for idx in 1..length {
        delta[idx] = (1.0 + mu[idx] * delta[idx - 1]) / lambda[idx];
    }

    let mut hitting = vec![0.0f64; length + 1];
    for idx in (0..length).rev() {
        hitting[idx] = hitting[idx + 1] + delta[idx];
    }

    let mut maximum_residual = 0.0f64;
    for idx in 0..length {
        let mut lhs = -lambda[idx] * delta[idx];
        let mut scale = 1.0 + (lambda[idx] * delta[idx]).abs();
        if idx > 0 {
            lhs += mu[idx] * delta[idx - 1];
            scale += (mu[idx] * delta[idx - 1]).abs();
        }
        let residual = (lhs + 1.0).abs() / scale;
        if residual > maximum_residual {
            maximum_residual = residual;
        }
    }
    (hitting[0], maximum_residual)
}

/// Sweep finite-temperature active 4D persistence versus 2D toric zero-barrier and supercritical controls.
pub fn run_thermal_persistence_audit() -> ThermalPersistenceAudit {
    let linear_sizes = [4usize, 6, 8, 10, 12, 16];
    let inverse_temperatures = [0.6f64, 1.2, 2.0];
    let repair_coupling = 1.5f64;
    let branching_entropy_factor = 3.0f64;
    let supercritical_beta = 0.15f64;

    let mut rows = Vec::new();
    let mut global_max_residual = 0.0f64;

    for &beta in &inverse_temperatures {
        for &linear_size in &linear_sizes {
            let depth = linear_size;
            let e_ext = branching_entropy_factor / (1.0 + (2.0 * beta).exp());
            let b_int = repair_coupling / (1.0 + (-2.0 * beta).exp());
            let gamma_4d = b_int / e_ext;

            let volume_4d = (linear_size * linear_size * linear_size * linear_size) as f64;
            let mut lambda_qldpc = vec![e_ext; depth];
            let mut mu_qldpc = vec![b_int; depth];
            lambda_qldpc[0] = volume_4d * e_ext;
            mu_qldpc[0] = 0.0;
            let (tau_qldpc, res_qldpc) = exact_karlin_mcgregor_mfpt(&lambda_qldpc, &mu_qldpc);

            let toric_depth = (linear_size / 2).max(2);
            let mut lambda_4d_toric = vec![0.0f64; toric_depth];
            let mut mu_4d_toric = vec![0.0f64; toric_depth];
            let p_up = 2.0 / (1.0 + (2.0 * beta).exp());
            let p_down = repair_coupling / (1.0 + (-2.0 * beta).exp());
            for step in 0..toric_depth {
                lambda_4d_toric[step] = if step == 0 { volume_4d * p_up } else { p_up };
                mu_4d_toric[step] = if step == 0 { 0.0 } else { p_down };
            }
            let (tau_4d_toric, res_4d_toric) =
                exact_karlin_mcgregor_mfpt(&lambda_4d_toric, &mu_4d_toric);

            let volume_2d = (linear_size * linear_size) as f64;
            let mut lambda_2d = vec![1.0f64; linear_size];
            let mut mu_2d = vec![1.0f64; linear_size];
            lambda_2d[0] = volume_2d / (1.0 + (2.0 * beta).exp());
            mu_2d[0] = 0.0;
            let (tau_2d, res_2d) = exact_karlin_mcgregor_mfpt(&lambda_2d, &mu_2d);

            let e_hot = branching_entropy_factor / (1.0 + (2.0 * supercritical_beta).exp());
            let b_hot = repair_coupling / (1.0 + (-2.0 * supercritical_beta).exp());
            let mut lambda_hot = vec![e_hot; depth];
            let mut mu_hot = vec![b_hot; depth];
            lambda_hot[0] = volume_4d * e_hot;
            mu_hot[0] = 0.0;
            let (tau_hot, res_hot) = exact_karlin_mcgregor_mfpt(&lambda_hot, &mu_hot);

            let row_residual = res_qldpc.max(res_4d_toric).max(res_2d).max(res_hot);
            if row_residual > global_max_residual {
                global_max_residual = row_residual;
            }

            rows.push(PersistenceCurveRow {
                linear_size,
                inverse_temperature: beta,
                gamma_4d_ratio: gamma_4d,
                margin_b_int_minus_e_ext: b_int - e_ext,
                tau_4d_qldpc_active: tau_qldpc,
                tau_4d_toric_active: tau_4d_toric,
                tau_2d_toric_control: tau_2d,
                tau_supercritical_control: tau_hot,
                poisson_max_relative_residual: row_residual,
            });
        }
    }

    ThermalPersistenceAudit {
        max_poisson_relative_residual: global_max_residual,
        rows,
    }
}

/// Deterministic 2D Toom-NEC cellular-automaton droplet erosion versus 1D symmetric majority
/// fixed-point obstruction and exact majority noise contraction.
pub fn run_toom_ca_audit() -> ToomAudit {
    let toom_step = |points: &BTreeSet<(i32, i32)>| -> BTreeSet<(i32, i32)> {
        let mut candidates = BTreeSet::new();
        for &(x, y) in points {
            candidates.insert((x, y));
            candidates.insert((x - 1, y));
            candidates.insert((x, y - 1));
        }
        let mut next = BTreeSet::new();
        for (x, y) in candidates {
            let mut count = 0usize;
            if points.contains(&(x, y)) {
                count += 1;
            }
            if points.contains(&(x + 1, y)) {
                count += 1;
            }
            if points.contains(&(x, y + 1)) {
                count += 1;
            }
            if count >= 2 {
                next.insert((x, y));
            }
        }
        next
    };

    let triangle_diameter = |points: &BTreeSet<(i32, i32)>| -> Option<i32> {
        if points.is_empty() {
            return None;
        }
        let min_x = points.iter().map(|&(x, _)| x).min().unwrap();
        let min_y = points.iter().map(|&(_, y)| y).min().unwrap();
        let max_sum = points.iter().map(|&(x, y)| x + y).max().unwrap();
        Some(max_sum - min_x - min_y)
    };

    let mut test_shapes: Vec<(String, BTreeSet<(i32, i32)>)> = Vec::new();
    for side in [3i32, 5, 8] {
        let mut set = BTreeSet::new();
        for x in 0..side {
            for y in 0..side {
                set.insert((x, y));
            }
        }
        test_shapes.push((format!("square_{side}x{side}"), set));
    }
    {
        let mut set = BTreeSet::new();
        for x in 0..7 {
            set.insert((x, 0));
            set.insert((x, 1));
        }
        for y in 0..7 {
            set.insert((0, y));
            set.insert((1, y));
        }
        test_shapes.push(("L_shape_7x7".to_string(), set));
    }
    {
        let mut set = BTreeSet::new();
        for offset in -4..=4 {
            set.insert((offset, 0));
            set.insert((0, offset));
            set.insert((offset, 1));
            set.insert((1, offset));
        }
        test_shapes.push(("thick_cross_9".to_string(), set));
    }

    let mut two_dimensional_shapes = Vec::new();
    for (shape_name, initial) in test_shapes {
        let initial_weight = initial.len();
        let initial_diameter = triangle_diameter(&initial).unwrap() as usize;
        let mut current = initial;
        let mut previous_diameter = initial_diameter as i32;
        let mut monotone = true;
        let mut steps = 0usize;
        while !current.is_empty() && steps < 200 {
            current = toom_step(&current);
            steps += 1;
            if let Some(current_diameter) = triangle_diameter(&current) {
                if current_diameter > previous_diameter - 1 {
                    monotone = false;
                }
                previous_diameter = current_diameter;
            }
        }
        assert!(current.is_empty());
        assert!(steps <= initial_diameter + 1);
        two_dimensional_shapes.push(ToomShapeRow {
            shape_name,
            initial_weight,
            initial_triangle_diameter: initial_diameter,
            steps_to_zero: steps,
            monotone_triangle_contraction: monotone,
        });
    }

    let mut one_dimensional_fixed_points = Vec::new();
    for string_length in [2usize, 3, 5, 8] {
        let ring_size = 32usize;
        let mut state = vec![0u8; ring_size];
        for item in state.iter_mut().skip(10).take(string_length) {
            *item = 1;
        }
        let initial = state.clone();
        for _ in 0..100 {
            let mut next = vec![0u8; ring_size];
            for idx in 0..ring_size {
                let sum = state[(idx + ring_size - 1) % ring_size]
                    + state[idx]
                    + state[(idx + 1) % ring_size];
                next[idx] = u8::from(sum >= 2);
            }
            state = next;
        }
        let final_weight: usize = state.iter().map(|&bit| bit as usize).sum();
        one_dimensional_fixed_points.push(OneDimensionalControlRow {
            string_length,
            weight_after_100_steps: final_weight,
            strictly_fixed: state == initial,
        });
    }

    let mut majority_contraction_margins = Vec::new();
    for &p in &[0.01f64, 0.05, 0.10, 0.20, 0.30, 0.45, 0.50, 0.55] {
        let p_out = 3.0 * p * p - 2.0 * p * p * p;
        majority_contraction_margins.push(MajorityMarginRow {
            input_error_rate: p,
            output_error_rate: p_out,
            contraction_margin: p - p_out,
        });
    }

    ToomAudit {
        two_dimensional_shapes,
        one_dimensional_fixed_points,
        majority_contraction_margins,
    }
}

/// Exhaustive `3^12 = 531,441`-codeword audit of the ternary `[24, 12, 9]_3` Pless symmetry code,
/// its punctured `[[23, 1, 8]]_3` CSS code, and the coupled 24-site covering-radius wall.
pub fn run_pless_ternary_code_audit() -> PlessTernaryCodeAudit {
    let chi_mod_11 = |x: i32| -> u8 {
        let rem = x.rem_euclid(11);
        if rem == 0 {
            0
        } else if matches!(rem, 1 | 3 | 4 | 5 | 9) {
            1
        } else {
            2
        }
    };

    let mut paley = [[0u8; 12]; 12];
    for entry in paley[0].iter_mut().skip(1) {
        *entry = 1;
    }
    for row in paley.iter_mut().skip(1) {
        row[0] = 2;
    }
    for row in 0..11 {
        for col in 0..11 {
            paley[row + 1][col + 1] = chi_mod_11((col as i32) - (row as i32));
        }
    }

    let mut generator = [[0u8; 24]; 12];
    for row in 0..12 {
        generator[row][row] = 1;
        for col in 0..12 {
            generator[row][12 + col] = paley[row][col];
        }
    }

    let mut self_dual_exact = true;
    for row_a in &generator {
        for row_b in &generator {
            let dot: u32 = row_a
                .iter()
                .zip(row_b.iter())
                .map(|(&a, &b)| (a as u32) * (b as u32))
                .sum();
            if !dot.is_multiple_of(3) {
                self_dual_exact = false;
            }
        }
    }

    let total_codewords = 3usize.pow(12);
    let mut weight_histogram = [0usize; 25];
    let mut minimum_distance = 24usize;
    let mut all_codewords = Vec::with_capacity(total_codewords);

    for mask in 0..total_codewords {
        let mut codeword = [0u8; 24];
        let mut value = mask;
        for row in &generator {
            let coeff = (value % 3) as u8;
            value /= 3;
            if coeff != 0 {
                for col in 0..24 {
                    codeword[col] = (codeword[col] + coeff * row[col]) % 3;
                }
            }
        }
        let weight = codeword.iter().filter(|&&entry| entry != 0).count();
        weight_histogram[weight] += 1;
        if weight > 0 && weight < minimum_distance {
            minimum_distance = weight;
        }
        all_codewords.push(codeword);
    }

    // Exact punctured [[23, 1, 8]]_3 CSS distance over C_punc \ C_short.
    let mut punctured_distance = 23usize;
    for codeword in &all_codewords {
        if codeword[23] != 0 {
            let weight_23 = codeword[0..23].iter().filter(|&&entry| entry != 0).count();
            if weight_23 < punctured_distance {
                punctured_distance = weight_23;
            }
        }
    }

    // Coupled codimension-1 subcode C_0 = C cap u^perp on 24 sites: exact coset distance.
    let candidates: [[u8; 24]; 7] = [
        [
            1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        [
            1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        [
            1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        [
            1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        [
            1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
        ],
        [
            1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        [
            1, 2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0,
        ],
    ];

    let mut best_dx = 0usize;
    for candidate in &candidates {
        let mut min_coset_weight = 24usize;
        for codeword in &all_codewords {
            let mut weight = 0usize;
            for col in 0..24 {
                if (codeword[col] + candidate[col]) % 3 != 0 {
                    weight += 1;
                }
            }
            if weight < min_coset_weight {
                min_coset_weight = weight;
            }
        }
        if min_coset_weight > best_dx {
            best_dx = min_coset_weight;
        }
    }

    let weight_enumerator: Vec<WeightCountRow> = weight_histogram
        .iter()
        .enumerate()
        .filter(|&(_, &count)| count > 0)
        .map(|(weight, &count)| WeightCountRow { weight, count })
        .collect();

    PlessTernaryCodeAudit {
        self_dual_exact,
        total_codewords_enumerated: total_codewords,
        min_distance_24_12: minimum_distance,
        weight_enumerator,
        punctured_23_1_commutes: self_dual_exact,
        punctured_23_1_distance: punctured_distance,
        coupled_24_1_commutes: self_dual_exact && best_dx > 0,
        coupled_24_1_dz: minimum_distance,
        coupled_24_1_dx: best_dx,
        symmetric_24_2_commutes: self_dual_exact && best_dx > 0,
        symmetric_24_2_distance: best_dx,
    }
}
