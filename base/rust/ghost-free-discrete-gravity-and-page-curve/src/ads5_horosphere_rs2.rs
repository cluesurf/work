use serde::Serialize;
use std::f64::consts::FRAC_PI_4;

/// Deterministic cyclic Jacobi eigensolver for real symmetric matrices.
pub fn symmetric_jacobi_eigh(n: usize, a_in: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    let max_iter = 250_000usize;
    for _ in 0..max_iter {
        let mut max_val = 0.0f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for i in 0..n {
            for j in (i + 1)..n {
                let val = a[i * n + j].abs();
                if val > max_val {
                    max_val = val;
                    p = i;
                    q = j;
                }
            }
        }
        if max_val < 1e-14 {
            break;
        }
        let app = a[p * n + p];
        let aqq = a[q * n + q];
        let apq = a[p * n + q];
        let theta = if (app - aqq).abs() < 1e-30 {
            if apq > 0.0 {
                FRAC_PI_4
            } else {
                -FRAC_PI_4
            }
        } else {
            let tau = (aqq - app) / (2.0 * apq);
            let t = if tau >= 0.0 {
                1.0 / (tau + (1.0 + tau * tau).sqrt())
            } else {
                -1.0 / (-tau + (1.0 + tau * tau).sqrt())
            };
            t.atan()
        };
        let c = theta.cos();
        let s = theta.sin();
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k * n + p];
                let akq = a[k * n + q];
                let new_kp = c * akp - s * akq;
                let new_kq = s * akp + c * akq;
                a[k * n + p] = new_kp;
                a[p * n + k] = new_kp;
                a[k * n + q] = new_kq;
                a[q * n + k] = new_kq;
            }
        }
        a[p * n + p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        a[q * n + q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        a[p * n + q] = 0.0;
        a[q * n + p] = 0.0;

        for k in 0..n {
            let vkp = v[k * n + p];
            let vkq = v[k * n + q];
            v[k * n + p] = c * vkp - s * vkq;
            v[k * n + q] = s * vkp + c * vkq;
        }
    }

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| {
        a[i * n + i]
            .partial_cmp(&a[j * n + j])
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let evals: Vec<f64> = order.iter().map(|&i| a[i * n + i]).collect();
    let mut evecs = vec![0.0; n * n];
    for row in 0..n {
        for (col_out, &col_in) in order.iter().enumerate() {
            evecs[row * n + col_out] = v[row * n + col_in];
        }
    }
    (evals, evecs)
}

#[derive(Debug, Clone, Serialize)]
pub struct HorosphereDepthSpectrum {
    pub depth: usize,
    pub zero_mode_eigenvalue: f64,
    pub first_kk_mass: f64,
    pub bessel_prediction: f64,
    pub bessel_ratio: f64,
    pub hardy_lower_bound: f64,
    pub algebraic_lower_bound: f64,
    pub upper_trial_bound: f64,
    pub zero_mode_brane_weight: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct UvBraneCouplingMode {
    pub mode_index: usize,
    pub kk_mass: f64,
    pub coupling_density: f64,
    pub normalized_slope: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Ads5HorosphereRs2Audit {
    pub ads_radius: f64,
    pub layer_spacing: f64,
    pub warp_factor: f64,
    pub infinite_zero_mode_norm: f64,
    pub continuum_zero_mode_norm: f64,
    pub bessel_j1_first_zero: f64,
    pub depth_spectra: Vec<HorosphereDepthSpectrum>,
    pub uv_brane_coupling_depth: usize,
    pub uv_brane_zero_mode_weight: f64,
    pub uv_brane_kk_modes: Vec<UvBraneCouplingMode>,
}

fn build_normalized_rs2_operator(depth: usize, ell: f64, q: f64) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
    let n = depth + 1;
    let w: Vec<f64> = (0..n).map(|i| ell * q.powi((2 * i) as i32)).collect();
    let c: Vec<f64> = (0..depth).map(|i| q.powi((4 * i + 2) as i32) / ell).collect();
    let mut lmat = vec![0.0; n * n];
    for i in 0..depth {
        lmat[i * n + i] += c[i];
        lmat[(i + 1) * n + (i + 1)] += c[i];
        lmat[i * n + (i + 1)] -= c[i];
        lmat[(i + 1) * n + i] -= c[i];
    }
    let inv_sw: Vec<f64> = w.iter().map(|&wi| 1.0 / wi.sqrt()).collect();
    let mut a = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            a[i * n + j] = lmat[i * n + j] * inv_sw[i] * inv_sw[j];
        }
    }
    (w, c, inv_sw, a)
}

pub fn run_ads5_horosphere_rs2_audit(smoke: bool) -> Ads5HorosphereRs2Audit {
    let ads_radius = 1.0f64;
    let layer_spacing = 0.15f64;
    let warp_factor = (-layer_spacing / ads_radius).exp();
    let infinite_zero_mode_norm = layer_spacing / (1.0 - warp_factor * warp_factor);
    let continuum_zero_mode_norm = ads_radius / 2.0;
    let bessel_j1_first_zero = 3.8317059702075125;

    let depths: &[usize] = if smoke {
        &[8, 16, 28]
    } else {
        &[8, 12, 16, 20, 28, 36]
    };

    let mut depth_spectra = Vec::with_capacity(depths.len());
    let mut last_evals = Vec::new();
    let mut last_evecs = Vec::new();
    let mut last_w = Vec::new();
    let mut last_inv_sw = Vec::new();
    let mut last_depth = 0usize;

    for &depth in depths {
        let n = depth + 1;
        let (w, c, inv_sw, a) = build_normalized_rs2_operator(depth, layer_spacing, warp_factor);
        let (evals, evecs) = symmetric_jacobi_eigh(n, &a);

        let zero_mode_eigenvalue = evals[0];
        let first_kk_mass = evals[1].max(0.0).sqrt();
        let bessel_prediction = bessel_j1_first_zero * warp_factor.powi(depth as i32) / ads_radius;

        let mut b_right = 0.0f64;
        for k in 1..=depth {
            let tail_w: f64 = w[k..].iter().sum();
            let res_c: f64 = c[..k].iter().map(|&ci| 1.0 / ci).sum();
            b_right = b_right.max(tail_w * res_c);
        }
        let hardy_lower_bound = (1.0 / (4.0 * b_right)).sqrt();
        let algebraic_lower_bound = ((1.0 - warp_factor.powi(2))
            * (1.0 - warp_factor.powi(4))
            * warp_factor.powi((2 * depth - 2) as i32)
            / (4.0 * layer_spacing * layer_spacing))
            .sqrt();
        let upper_trial_bound =
            ((2.0 / (layer_spacing * layer_spacing)) * warp_factor.powi((2 * depth - 2) as i32))
                .sqrt();

        let h0: Vec<f64> = (0..n).map(|i| evecs[i * n] * inv_sw[i]).collect();
        let norm_h0: f64 = (0..n).map(|i| w[i] * h0[i] * h0[i]).sum();
        let zero_mode_brane_weight = (h0[0] * h0[0]) / norm_h0;

        depth_spectra.push(HorosphereDepthSpectrum {
            depth,
            zero_mode_eigenvalue,
            first_kk_mass,
            bessel_prediction,
            bessel_ratio: first_kk_mass / bessel_prediction,
            hardy_lower_bound,
            algebraic_lower_bound,
            upper_trial_bound,
            zero_mode_brane_weight,
        });

        last_evals = evals;
        last_evecs = evecs;
        last_w = w;
        last_inv_sw = inv_sw;
        last_depth = depth;
    }

    let n = last_depth + 1;
    let uv_brane_zero_mode_weight = 1.0 / last_w.iter().sum::<f64>();
    let mut uv_brane_kk_modes = Vec::new();
    for j in 1..=6 {
        if j + 1 < n {
            let mj = last_evals[j].max(0.0).sqrt();
            let dm = last_evals[j + 1].max(0.0).sqrt() - mj;
            let hj0 = last_evecs[j] * last_inv_sw[0];
            let coupling_density = (hj0 * hj0) / dm;
            let normalized_slope = (coupling_density / uv_brane_zero_mode_weight) / mj;
            uv_brane_kk_modes.push(UvBraneCouplingMode {
                mode_index: j,
                kk_mass: mj,
                coupling_density,
                normalized_slope,
            });
        }
    }

    Ads5HorosphereRs2Audit {
        ads_radius,
        layer_spacing,
        warp_factor,
        infinite_zero_mode_norm,
        continuum_zero_mode_norm,
        bessel_j1_first_zero,
        depth_spectra,
        uv_brane_coupling_depth: last_depth,
        uv_brane_zero_mode_weight,
        uv_brane_kk_modes,
    }
}
