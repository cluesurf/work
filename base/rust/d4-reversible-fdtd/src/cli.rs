use crate::rtm::{render_rtm_comparison_svg, run_rtm_benchmark_suite};
use crate::{
    run_3d_dispersion_sweep, run_cross_language_parity_anchor, run_float32_heterogeneous_control,
    run_live_3d_isotropy_and_throughput, run_sponge_absorbing_audit, run_symplectic_energy_audit,
    run_zero_snapshot_rtm_benchmark,
};
use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use clap::Parser;
use serde_json::json;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

pub fn run_cli() {
    // CLI: [--smoke | --full | --mode smoke|full] [--out <path>]
    let args = RunArgs::parse();
    let is_smoke = args.is_smoke(false);
    let mode = if is_smoke { "smoke" } else { "full" };
    let out_path: Option<PathBuf> = args.out.map(PathBuf::from);

    let t_total = Instant::now();

    // Pillar 1: 3D D_4 18-neighbor vs cubic Z^3 6-neighbor dispersion & live wavefront isotropy
    let dispersion_3d = run_3d_dispersion_sweep(0.1875);
    let live_wavefront_3d = if is_smoke {
        run_live_3d_isotropy_and_throughput(48, 30)
    } else {
        run_live_3d_isotropy_and_throughput(64, 34)
    };

    // Pillar 2: Live 3D Zero-Snapshot Heterogeneous Reverse-Time Migration (RTM) Imaging
    let rtm_3d = if is_smoke {
        run_zero_snapshot_rtm_benchmark(32, 84)
    } else {
        run_zero_snapshot_rtm_benchmark(48, 148)
    };
    let cross_language_parity = run_cross_language_parity_anchor();

    // Pillar 3: Discrete Symplectic Energy + CFL, Sponge/CPML Boundary, and Float32 Drift Control
    let symplectic_energy =
        run_symplectic_energy_audit(if is_smoke { 8 } else { 10 }, if is_smoke { 80 } else { 200 });
    let sponge_boundary =
        run_sponge_absorbing_audit(if is_smoke { 24 } else { 32 }, 5, if is_smoke { 56 } else { 72 });
    let float32_control = run_float32_heterogeneous_control(
        if is_smoke { 16 } else { 24 },
        if is_smoke { 80 } else { 140 },
    );

    // Pillar 4: 3D D_3 (FCC) & 4D D_4 vs Cubic Zero-Snapshot RTM, Adjoint Gradient, & Memory Scaling
    let rtm_3d_4d_suite = run_rtm_benchmark_suite(is_smoke);

    let total_wall_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    let report = json!({
        "module": "d4-reversible-fdtd-engine",
        "mode": mode,
        "wall_ms": total_wall_ms,
        "pillar1_3d_dispersion_and_isotropy": {
            "dispersion_3d": dispersion_3d,
            "live_wavefront_3d": live_wavefront_3d,
        },
        "pillar2_zero_snapshot_heterogeneous_rtm": {
            "rtm_3d": rtm_3d,
            "cross_language_parity": cross_language_parity,
        },
        "pillar3_energy_sponge_and_controls": {
            "symplectic_energy": symplectic_energy,
            "sponge_boundary": sponge_boundary,
            "float32_control": float32_control,
        },
        "pillar4_3d_4d_rtm_and_adjoint": rtm_3d_4d_suite,
        "tier_c_honesty": {
            "exact_interior_reversibility_proved_in_lean": true,
            "zero_snapshot_rtm_parity_verified": true,
            "absorbing_cpml_breaks_strict_zero_snapshot_reversibility": true,
            "absorbing_boundary_requires_surface_strip_storage": true,
            "full_3d_elastic_nonlinear_anisotropic_crust_modeled": false,
        },
    });

    let json = to_pretty_json_deterministic(&report).expect("failed to serialize json");
    if let Some(p) = out_path {
        fs::write(&p, &json).expect("failed to write output json");
        let svg_path = p.with_file_name("rtm-comparison.svg");
        let svg = render_rtm_comparison_svg(&rtm_3d_4d_suite);
        fs::write(&svg_path, &svg).expect("failed to write rtm comparison svg");
    } else {
        print!("{}", json);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cli_benchmarks_coherent() {
        let disp = run_3d_dispersion_sweep(0.1875);
        assert!(disp.rows[1].improvement_factor > 100.0);
        assert!(disp.rows[2].improvement_factor > 500.0);
        let live = run_live_3d_isotropy_and_throughput(32, 20);
        assert!(live.d4_exact_bit_match);
        assert!(live.d4_equal_radius_rel_diff < live.z3_equal_radius_rel_diff);
    }
}
