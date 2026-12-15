use num_complex::Complex64;
use serde::Serialize;
use std::f64::consts::PI;

/// Exact 12 positive roots `e_mu +/- e_nu` (`0 <= mu < nu <= 3`) of the 4D `D_4` lattice.
pub const D4_POSITIVE_ROOTS: [[f64; 4]; 12] = [
    [1.0, 1.0, 0.0, 0.0],
    [1.0, -1.0, 0.0, 0.0],
    [1.0, 0.0, 1.0, 0.0],
    [1.0, 0.0, -1.0, 0.0],
    [1.0, 0.0, 0.0, 1.0],
    [1.0, 0.0, 0.0, -1.0],
    [0.0, 1.0, 1.0, 0.0],
    [0.0, 1.0, -1.0, 0.0],
    [0.0, 1.0, 0.0, 1.0],
    [0.0, 1.0, 0.0, -1.0],
    [0.0, 0.0, 1.0, 1.0],
    [0.0, 0.0, 1.0, -1.0],
];

/// Normalized 4D `D_4` Brillouin-zone Laplacian symbol.
pub fn k_hat_d4(k: [f64; 4], spacing: f64) -> f64 {
    let mut sum = 0.0;
    for root in &D4_POSITIVE_ROOTS {
        let dot = root[0] * k[0] + root[1] * k[1] + root[2] * k[2] + root[3] * k[3];
        sum += 1.0 - (spacing * dot).cos();
    }
    sum / (3.0 * spacing * spacing)
}

/// Normalized 4D hypercubic `Z^4` Brillouin-zone Laplacian symbol (anisotropy negative control).
pub fn k_hat_z4(k: [f64; 4], spacing: f64) -> f64 {
    let mut sum = 0.0;
    for &ki in &k {
        sum += 1.0 - (spacing * ki).cos();
    }
    (2.0 / (spacing * spacing)) * sum
}

/// High-precision deterministic `erf(x)` via composite Simpson quadrature of `(2/sqrt(pi)) exp(-t^2)`.
pub fn erf_deterministic(x: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    let sign = x.signum();
    let ax = x.abs();
    if ax >= 6.5 {
        return sign;
    }
    let panels = 400usize;
    let h = ax / (panels as f64);
    let mut sum = 1.0 + (-ax * ax).exp();
    for i in 1..panels {
        let t = (i as f64) * h;
        let weight = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += weight * (-t * t).exp();
    }
    sign * (2.0 / PI.sqrt()) * (h / 3.0) * sum
}

/// Deterministic `Gamma(1/4) = 4 * int_0^infty exp(-t^4) dt` via composite Simpson quadrature.
pub fn gamma_quarter_deterministic() -> f64 {
    let tmax = 4.0;
    let panels = 800usize;
    let h = tmax / (panels as f64);
    let mut sum = 1.0 + (-(tmax.powi(4))).exp();
    for i in 1..panels {
        let t = (i as f64) * h;
        let weight = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += weight * (-(t.powi(4))).exp();
    }
    4.0 * (h / 3.0) * sum
}

#[derive(Debug, Clone, Serialize)]
pub struct DirectionIsotropyCheck {
    pub direction: [f64; 4],
    pub quartic_root_moment: f64,
    pub d4_isotropic_deviation: f64,
    pub z4_isotropic_deviation: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiskArgumentAudit {
    pub radius: f64,
    pub stelle_zeros: f64,
    pub idg1_zeros: f64,
    pub idg2_zeros: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct StaticPotentialSample {
    pub radius: f64,
    pub newtonian: Option<f64>,
    pub idg1_analytic: f64,
    pub idg1_quadrature: f64,
    pub idg1_quadrature_error: f64,
    pub idg2_quadrature: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct D4NonlocalGravityAudit {
    pub quadratic_moment_max_error: f64,
    pub isotropy_momentum_norm: f64,
    pub direction_checks: Vec<DirectionIsotropyCheck>,
    pub d4_anisotropy_spread: f64,
    pub z4_anisotropy_spread: f64,
    pub anisotropy_suppression_ratio: f64,
    pub bz_grid_size: usize,
    pub bz_zero_count: usize,
    pub bz_min_nonzero: f64,
    pub bz_max_value: f64,
    pub bz_exact_max_error: f64,
    pub stelle_mass: f64,
    pub nonlocal_scale: f64,
    pub stelle_residue_zero: f64,
    pub stelle_residue_ghost: f64,
    pub idg1_residue_zero: f64,
    pub idg2_residue_zero: f64,
    pub argument_principle_disks: Vec<DiskArgumentAudit>,
    pub idg1_spacelike_uv_10: f64,
    pub idg1_timelike_uv_minus10: f64,
    pub idg2_spacelike_uv_10: f64,
    pub idg2_timelike_uv_minus10: f64,
    pub phi_idg1_center_exact: f64,
    pub phi_idg2_center_exact: f64,
    pub static_potential_samples: Vec<StaticPotentialSample>,
    pub lattice_3d_side: usize,
    pub lattice_3d_zero_count: usize,
    pub lattice_3d_phi_idg1_center_m1: f64,
    pub lattice_3d_phi_idg2_center_m1: f64,
    pub lattice_3d_phi_idg1_center_m05: f64,
}

fn contour_residue<F: Fn(Complex64) -> Complex64>(f: F, z0: Complex64, radius: f64, n: usize) -> Complex64 {
    let mut acc = Complex64::new(0.0, 0.0);
    let dtheta = 2.0 * PI / (n as f64);
    for j in 0..n {
        let theta = (j as f64) * dtheta;
        let phase = Complex64::from_polar(radius, theta);
        let z = z0 + phase;
        let dz = Complex64::new(0.0, 1.0) * phase * dtheta;
        acc += f(z) * dz;
    }
    acc / Complex64::new(0.0, 2.0 * PI)
}

pub fn run_d4_nonlocal_gravity_audit(smoke: bool) -> D4NonlocalGravityAudit {
    // 1. Quadratic moment sum_j v_j[mu] v_j[nu] == 6 delta_{mu, nu}
    let mut quadratic_moment_max_error = 0.0f64;
    for mu in 0..4 {
        for nu in 0..4 {
            let sum: f64 = D4_POSITIVE_ROOTS.iter().map(|v| v[mu] * v[nu]).sum();
            let target = if mu == nu { 6.0 } else { 0.0 };
            quadratic_moment_max_error = quadratic_moment_max_error.max((sum - target).abs());
        }
    }

    // 2. Quartic W(F_4) isotropy vs Z^4 anisotropy at |k| = 0.05
    let raw_dirs: [[f64; 4]; 5] = [
        [1.0, 0.0, 0.0, 0.0],
        [1.0, 1.0, 0.0, 0.0],
        [1.0, 1.0, 1.0, 0.0],
        [1.0, 1.0, 1.0, 1.0],
        [1.0, 2.0, 3.0, 5.0],
    ];
    let eps = 0.05f64;
    let pred_iso = eps * eps - eps.powi(4) / 12.0;
    let mut direction_checks = Vec::with_capacity(raw_dirs.len());
    let mut d4_vals = Vec::with_capacity(raw_dirs.len());
    let mut z4_vals = Vec::with_capacity(raw_dirs.len());

    for raw in raw_dirs {
        let norm = raw.iter().map(|x| x * x).sum::<f64>().sqrt();
        let unit = [raw[0] / norm, raw[1] / norm, raw[2] / norm, raw[3] / norm];
        let quartic_root_moment: f64 = D4_POSITIVE_ROOTS
            .iter()
            .map(|v| {
                let d = v[0] * unit[0] + v[1] * unit[1] + v[2] * unit[2] + v[3] * unit[3];
                d.powi(4)
            })
            .sum();
        let k = [eps * unit[0], eps * unit[1], eps * unit[2], eps * unit[3]];
        let kd4 = k_hat_d4(k, 1.0);
        let kz4 = k_hat_z4(k, 1.0);
        d4_vals.push(kd4);
        z4_vals.push(kz4);
        direction_checks.push(DirectionIsotropyCheck {
            direction: unit,
            quartic_root_moment,
            d4_isotropic_deviation: (kd4 - pred_iso).abs(),
            z4_isotropic_deviation: (kz4 - eps * eps).abs(),
        });
    }

    let d4_min = d4_vals.iter().copied().fold(f64::INFINITY, f64::min);
    let d4_max = d4_vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let z4_min = z4_vals.iter().copied().fold(f64::INFINITY, f64::min);
    let z4_max = z4_vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let d4_anisotropy_spread = d4_max - d4_min;
    let z4_anisotropy_spread = z4_max - z4_min;
    let anisotropy_suppression_ratio = z4_anisotropy_spread / d4_anisotropy_spread;

    // 3. Dense 4D Brillouin-zone grid scan over [0, 2pi)^4
    let bz_grid_size = if smoke { 8 } else { 12 };
    let step = 2.0 * PI / (bz_grid_size as f64);
    let mut bz_zero_count = 0usize;
    let mut bz_min_nonzero = f64::INFINITY;
    let mut bz_max_value = f64::NEG_INFINITY;
    for i0 in 0..bz_grid_size {
        let k0 = (i0 as f64) * step;
        for i1 in 0..bz_grid_size {
            let k1 = (i1 as f64) * step;
            for i2 in 0..bz_grid_size {
                let k2 = (i2 as f64) * step;
                for i3 in 0..bz_grid_size {
                    let k3 = (i3 as f64) * step;
                    let val = k_hat_d4([k0, k1, k2, k3], 1.0);
                    if val < 1e-12 {
                        bz_zero_count += 1;
                    } else if val < bz_min_nonzero {
                        bz_min_nonzero = val;
                    }
                    if val > bz_max_value {
                        bz_max_value = val;
                    }
                }
            }
        }
    }
    let bz_exact_max_error = (bz_max_value - 16.0 / 3.0).abs();

    // 4. Stelle negative control vs IDG1/IDG2 contour residues & argument principle
    let m2 = 0.5;
    let ms = 1.0;
    let m2_sq = Complex64::new(m2 * m2, 0.0);
    let ms_sq = Complex64::new(ms * ms, 0.0);
    let ms_4 = Complex64::new(ms.powi(4), 0.0);

    let g_stelle = |z: Complex64| Complex64::new(1.0, 0.0) / (z * (Complex64::new(1.0, 0.0) - z / m2_sq));
    let g_idg1 = |z: Complex64| (-z / ms_sq).exp() / z;
    let g_idg2 = |z: Complex64| (-(z * z) / ms_4).exp() / z;

    let stelle_residue_zero = contour_residue(g_stelle, Complex64::new(0.0, 0.0), 1e-3, 256).re;
    let stelle_residue_ghost = contour_residue(g_stelle, m2_sq, 1e-3, 256).re;
    let idg1_residue_zero = contour_residue(g_idg1, Complex64::new(0.0, 0.0), 1e-3, 256).re;
    let idg2_residue_zero = contour_residue(g_idg2, Complex64::new(0.0, 0.0), 1e-3, 256).re;

    let mut argument_principle_disks = Vec::new();
    for radius in [0.5, 1.5, 3.0, 5.0] {
        let n_int = 1024usize;
        let dtheta = 2.0 * PI / (n_int as f64);
        let mut n_st = Complex64::new(0.0, 0.0);
        let mut n_1 = Complex64::new(0.0, 0.0);
        let mut n_2 = Complex64::new(0.0, 0.0);
        for j in 0..n_int {
            let theta = (j as f64) * dtheta;
            let z = Complex64::from_polar(radius, theta);
            let dz = Complex64::new(0.0, 1.0) * z * dtheta;
            let one = Complex64::new(1.0, 0.0);
            n_st += (one / z - one / (m2_sq - z)) * dz;
            n_1 += (one / z + one / ms_sq) * dz;
            n_2 += (one / z + Complex64::new(2.0, 0.0) * z / ms_4) * dz;
        }
        let two_pi_i = Complex64::new(0.0, 2.0 * PI);
        argument_principle_disks.push(DiskArgumentAudit {
            radius,
            stelle_zeros: (n_st / two_pi_i).re,
            idg1_zeros: (n_1 / two_pi_i).re,
            idg2_zeros: (n_2 / two_pi_i).re,
        });
    }

    let idg1_spacelike_uv_10 = (Complex64::new(10.0, 0.0) * g_idg1(Complex64::new(10.0, 0.0))).norm();
    let idg1_timelike_uv_minus10 =
        (Complex64::new(-10.0, 0.0) * g_idg1(Complex64::new(-10.0, 0.0))).norm();
    let idg2_spacelike_uv_10 = (Complex64::new(10.0, 0.0) * g_idg2(Complex64::new(10.0, 0.0))).norm();
    let idg2_timelike_uv_minus10 =
        (Complex64::new(-10.0, 0.0) * g_idg2(Complex64::new(-10.0, 0.0))).norm();

    // 5. Continuum 3D static potential Phi(r) (units G m = 1, M_s = 1)
    let phi_idg1_center_exact = -ms / PI.sqrt();
    let phi_idg2_center_exact = -(ms / (2.0 * PI)) * gamma_quarter_deterministic();
    let nk = if smoke { 2000usize } else { 4000usize };
    let kmax = 12.0;
    let dk = kmax / (nk as f64);
    let mut static_potential_samples = Vec::new();
    for radius in [0.0, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0] {
        let mut s1 = 0.0;
        let mut s2 = 0.0;
        for i in 0..nk {
            let k = ((i as f64) + 0.5) * dk;
            let sinc = if radius == 0.0 {
                1.0
            } else {
                (k * radius).sin() / (k * radius)
            };
            s1 += sinc * (-(k * k) / (ms * ms)).exp() * dk;
            s2 += sinc * (-(k.powi(4)) / (ms.powi(4))).exp() * dk;
        }
        let idg1_quadrature = -(2.0 / PI) * s1;
        let idg2_quadrature = -(2.0 / PI) * s2;
        let idg1_analytic = if radius == 0.0 {
            phi_idg1_center_exact
        } else {
            -erf_deterministic(ms * radius / 2.0) / radius
        };
        static_potential_samples.push(StaticPotentialSample {
            radius,
            newtonian: if radius == 0.0 { None } else { Some(-1.0 / radius) },
            idg1_analytic,
            idg1_quadrature,
            idg1_quadrature_error: (idg1_quadrature - idg1_analytic).abs(),
            idg2_quadrature,
        });
    }

    // 6. Discrete 3D spatial D_4-slice (k0 = 0) static potential at x = 0
    let lattice_3d_side = if smoke { 16usize } else { 24usize };
    let step3 = 2.0 * PI / (lattice_3d_side as f64);
    let mut lattice_3d_zero_count = 0usize;
    let mut sum_idg1_m1 = 0.0;
    let mut sum_idg2_m1 = 0.0;
    let mut sum_idg1_m05 = 0.0;
    for ix in 0..lattice_3d_side {
        let kx = (ix as f64) * step3;
        for iy in 0..lattice_3d_side {
            let ky = (iy as f64) * step3;
            for iz in 0..lattice_3d_side {
                let kz = (iz as f64) * step3;
                let val = k_hat_d4([0.0, kx, ky, kz], 1.0);
                if val < 1e-12 {
                    lattice_3d_zero_count += 1;
                } else {
                    sum_idg1_m1 += (-val).exp() / val;
                    sum_idg2_m1 += (-(val * val)).exp() / val;
                    sum_idg1_m05 += (-val / 0.25).exp() / val;
                }
            }
        }
    }
    let vol = (lattice_3d_side * lattice_3d_side * lattice_3d_side) as f64;
    let lattice_3d_phi_idg1_center_m1 = -4.0 * PI * sum_idg1_m1 / vol;
    let lattice_3d_phi_idg2_center_m1 = -4.0 * PI * sum_idg2_m1 / vol;
    let lattice_3d_phi_idg1_center_m05 = -4.0 * PI * sum_idg1_m05 / vol;

    D4NonlocalGravityAudit {
        quadratic_moment_max_error,
        isotropy_momentum_norm: eps,
        direction_checks,
        d4_anisotropy_spread,
        z4_anisotropy_spread,
        anisotropy_suppression_ratio,
        bz_grid_size,
        bz_zero_count,
        bz_min_nonzero,
        bz_max_value,
        bz_exact_max_error,
        stelle_mass: m2,
        nonlocal_scale: ms,
        stelle_residue_zero,
        stelle_residue_ghost,
        idg1_residue_zero,
        idg2_residue_zero,
        argument_principle_disks,
        idg1_spacelike_uv_10,
        idg1_timelike_uv_minus10,
        idg2_spacelike_uv_10,
        idg2_timelike_uv_minus10,
        phi_idg1_center_exact,
        phi_idg2_center_exact,
        static_potential_samples,
        lattice_3d_side,
        lattice_3d_zero_count,
        lattice_3d_phi_idg1_center_m1,
        lattice_3d_phi_idg2_center_m1,
        lattice_3d_phi_idg1_center_m05,
    }
}
