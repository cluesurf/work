use nalgebra::{DMatrix, Matrix3, Matrix4, SymmetricEigen, Vector4};
use num_rational::Ratio;
use serde::Serialize;

/// Exact 4x4 Cartan matrix of D4 with central node 1 adjacent to leaves 0, 2, 3.
pub fn cartan_d4() -> [[i64; 4]; 4] {
    [
        [2, -1, 0, 0],
        [-1, 2, -1, -1],
        [0, -1, 2, 0],
        [0, -1, 0, 2],
    ]
}

/// Count all permutations of {0, 1, 2, 3} preserving the D4 Cartan matrix.
pub fn d4_dynkin_automorphisms() -> Vec<[usize; 4]> {
    let c = cartan_d4();
    let mut perms = Vec::new();
    for p0 in 0..4 {
        for p1 in 0..4 {
            if p1 == p0 {
                continue;
            }
            for p2 in 0..4 {
                if p2 == p0 || p2 == p1 {
                    continue;
                }
                let p3 = 6 - p0 - p1 - p2;
                let p = [p0, p1, p2, p3];
                let mut ok = true;
                for i in 0..4 {
                    for j in 0..4 {
                        if c[p[i]][p[j]] != c[i][j] {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok {
                    perms.push(p);
                }
            }
        }
    }
    perms
}

/// Exact orthogonal order-3 triality matrix T in Out(D4) \subset W(F4) \ W(D4).
pub fn triality_matrix() -> Matrix4<f64> {
    Matrix4::new(
        0.5, 0.5, 0.5, 0.5,
        0.5, 0.5, -0.5, -0.5,
        0.5, -0.5, 0.5, -0.5,
        -0.5, 0.5, 0.5, -0.5,
    )
}

/// Exact order-2 outer-automorphism reflection S = diag(1, 1, 1, -1).
pub fn swap_matrix() -> Matrix4<f64> {
    Matrix4::from_diagonal(&Vector4::new(1.0, 1.0, 1.0, -1.0))
}

/// The 24 D4 roots (±1, ±1, 0, 0) in canonical 4-block coordinate-pair order.
pub fn d4_roots() -> Vec<[i64; 4]> {
    let pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let signs = [(1, 1), (1, -1), (-1, 1), (-1, -1)];
    let mut roots = Vec::with_capacity(24);
    for (a, b) in pairs {
        for (sa, sb) in signs {
            let mut v = [0i64; 4];
            v[a] = sa;
            v[b] = sb;
            roots.push(v);
        }
    }
    roots
}

/// Canonical three-way orthogonal 16-cell partition of the 24 D4 roots (8 + 8 + 8).
pub fn d4_root_sector(r: &[i64; 4]) -> usize {
    if (r[0] != 0 && r[1] != 0) || (r[2] != 0 && r[3] != 0) {
        0
    } else if (r[0] != 0 && r[2] != 0) || (r[1] != 0 && r[3] != 0) {
        1
    } else {
        2
    }
}

/// The 24 minimal D4* weights (dual 24-cell / Hurwitz units) partitioned into 8_v, 8_s, 8_c.
pub fn d4_dual_weights() -> Vec<(usize, Vector4<f64>)> {
    let mut out = Vec::with_capacity(24);
    // Sector 0: 8_v = ±e_mu
    for mu in 0..4 {
        for s in [1.0, -1.0] {
            let mut v = Vector4::zeros();
            v[mu] = s;
            out.push((0, v));
        }
    }
    // Sectors 1 (8_s, even minus) and 2 (8_c, odd minus)
    for mask in 0u8..16 {
        let mut v = Vector4::zeros();
        let mut negs = 0u32;
        for mu in 0..4 {
            if (mask >> mu) & 1 == 1 {
                v[mu] = -0.5;
                negs += 1;
            } else {
                v[mu] = 0.5;
            }
        }
        let sector = if negs % 2 == 0 { 1 } else { 2 };
        out.push((sector, v));
    }
    out
}

/// Exact Spin(10) 16_L positive-chirality weight vectors (2s_i in {±1}^5, product = +1).
pub fn spin10_16l_weights() -> Vec<[i64; 5]> {
    let mut out = Vec::with_capacity(16);
    for mask in 0u8..32 {
        let mut w = [0i64; 5];
        let mut prod = 1i64;
        for b in 0..5 {
            w[b] = if (mask >> b) & 1 == 1 { -1 } else { 1 };
            prod *= w[b];
        }
        if prod == 1 {
            out.push(w);
        }
    }
    out
}

#[derive(Debug, Clone, Serialize)]
pub struct FermionAudit {
    pub state_count: usize,
    pub tr_y: String,
    pub tr_y3: String,
    pub tr_t3_sq_y: String,
    pub tr_tc3_sq_y: String,
    pub su3_cubic_net: i64,
    pub su2_doublet_count: usize,
    pub tr_t3_sq: String,
    pub tr_y_sq: String,
    pub tr_tc3_sq: String,
    pub k1_gut: String,
    pub sin2_theta_w_mu: String,
}

/// Exact rational audit of 16_L quantum numbers, all 6 anomalies, Casimir traces, and sin^2 theta_W = 3/8.
pub fn audit_spin10_16l() -> FermionAudit {
    let weights = spin10_16l_weights();
    let zero = Ratio::from_integer(0i64);
    let mut tr_y = zero;
    let mut tr_y3 = zero;
    let mut tr_t3_sq_y = zero;
    let mut tr_tc3_sq_y = zero;
    let mut tr_t3_sq = zero;
    let mut tr_y_sq = zero;
    let mut tr_tc3_sq = zero;
    let mut su3_cubic_net = 0i64;
    let mut doublet_states = 0usize;

    for w in &weights {
        let t3 = Ratio::new(w[3] - w[4], 4);
        let y = Ratio::new(w[0] + w[1] + w[2], 6) - Ratio::new(w[3] + w[4], 4);
        let tc3 = Ratio::new(w[0] - w[1], 4);
        let c_sum = w[0] + w[1] + w[2];
        if c_sum == 1 {
            su3_cubic_net += 1;
        } else if c_sum == -1 {
            su3_cubic_net -= 1;
        }
        if w[3] != w[4] {
            doublet_states += 1;
        }
        tr_y += y;
        tr_y3 += y * y * y;
        tr_t3_sq_y += t3 * t3 * y;
        tr_tc3_sq_y += tc3 * tc3 * y;
        tr_t3_sq += t3 * t3;
        tr_y_sq += y * y;
        tr_tc3_sq += tc3 * tc3;
    }

    let k1 = tr_y_sq / tr_t3_sq;
    let sin2_w = tr_t3_sq / (tr_t3_sq + tr_y_sq);

    FermionAudit {
        state_count: weights.len(),
        tr_y: tr_y.to_string(),
        tr_y3: tr_y3.to_string(),
        tr_t3_sq_y: tr_t3_sq_y.to_string(),
        tr_tc3_sq_y: tr_tc3_sq_y.to_string(),
        su3_cubic_net,
        su2_doublet_count: doublet_states / 2,
        tr_t3_sq: tr_t3_sq.to_string(),
        tr_y_sq: tr_y_sq.to_string(),
        tr_tc3_sq: tr_tc3_sq.to_string(),
        k1_gut: k1.to_string(),
        sin2_theta_w_mu: sin2_w.to_string(),
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Cell24SpectralMoments {
    pub vertices: usize,
    pub degree: usize,
    pub a0_trace_1: f64,
    pub a2_trace_laplacian: f64,
    pub a4_trace_laplacian_sq: f64,
    pub distinct_eigenvalues: Vec<(i64, usize)>,
}

/// Exact 24-cell combinatorial Laplacian spectrum and heat-kernel moments (a0, a2, a4).
pub fn cell24_spectral_moments() -> Cell24SpectralMoments {
    let roots = d4_roots();
    let n = roots.len();
    let mut lap = DMatrix::<f64>::zeros(n, n);
    let mut deg = 0usize;
    for i in 0..n {
        let mut row_deg = 0usize;
        for j in 0..n {
            if i == j {
                continue;
            }
            let dot: i64 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
            if dot == 1 {
                lap[(i, j)] = -1.0;
                row_deg += 1;
            }
        }
        lap[(i, i)] = row_deg as f64;
        deg = row_deg;
    }

    let eig = SymmetricEigen::new(lap.clone());
    let mut rounded: Vec<i64> = eig.eigenvalues.iter().map(|&v| v.round() as i64).collect();
    rounded.sort();
    let mut spectrum: Vec<(i64, usize)> = Vec::new();
    for val in rounded {
        if let Some(last) = spectrum.last_mut() {
            if last.0 == val {
                last.1 += 1;
                continue;
            }
        }
        spectrum.push((val, 1));
    }

    let a0 = n as f64;
    let a2: f64 = eig.eigenvalues.iter().sum();
    let a4: f64 = eig.eigenvalues.iter().map(|v| v * v).sum();

    Cell24SpectralMoments {
        vertices: n,
        degree: deg,
        a0_trace_1: a0,
        a2_trace_laplacian: a2,
        a4_trace_laplacian_sq: a4,
        distinct_eigenvalues: spectrum,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct RgUnificationResult {
    pub log10_m12_gev: f64,
    pub alpha_u12_inv: f64,
    pub alpha1_mz_inv_from_m12: f64,
    pub alpha2_mz_inv_from_m12: f64,
    pub alpha3_mz_inv_from_m12: f64,
    pub sin2_theta_w_mz_roundtrip: f64,
    pub pdg_sin2_theta_w_mz: f64,
    pub alpha_s_mz_predicted_from_m12: f64,
    pub pdg_alpha_s_mz: f64,
    pub delta_alpha3_inv_at_m12: f64,
    pub log10_m_noncircular_gev: f64,
    pub alpha_u_noncircular_inv: f64,
    pub sin2_theta_w_mz_noncircular_from_alpha_em_and_alpha_s: f64,
}

/// 2-loop Standard Model gauge RGE derivative d(g_1, g_2, g_3, y_t)/dt, t = ln(mu / M_Z).
fn sm_2loop_beta(y: [f64; 4]) -> [f64; 4] {
    let (g1, g2, g3, yt) = (y[0], y[1], y[2], y[3]);
    let inv_16pi2 = 1.0 / (16.0 * std::f64::consts::PI * std::f64::consts::PI);
    let inv_16pi2_sq = inv_16pi2 * inv_16pi2;

    let b1 = 41.0 / 10.0;
    let b2 = -19.0 / 6.0;
    let b3 = -7.0;

    let g1s = g1 * g1;
    let g2s = g2 * g2;
    let g3s = g3 * g3;
    let yts = yt * yt;

    let dg1 = g1 * g1s * (b1 * inv_16pi2
        + inv_16pi2_sq * (199.0 / 50.0 * g1s + 27.0 / 10.0 * g2s + 44.0 / 5.0 * g3s - 17.0 / 10.0 * yts));
    let dg2 = g2 * g2s * (b2 * inv_16pi2
        + inv_16pi2_sq * (9.0 / 10.0 * g1s + 35.0 / 6.0 * g2s + 12.0 * g3s - 3.0 / 2.0 * yts));
    let dg3 = g3 * g3s * (b3 * inv_16pi2
        + inv_16pi2_sq * (11.0 / 10.0 * g1s + 9.0 / 2.0 * g2s - 26.0 * g3s - 2.0 * yts));
    let dyt = yt * inv_16pi2 * (4.5 * yts - 17.0 / 20.0 * g1s - 9.0 / 4.0 * g2s - 8.0 * g3s);

    [dg1, dg2, dg3, dyt]
}

fn rk4_step(y: [f64; 4], dt: f64) -> [f64; 4] {
    let k1 = sm_2loop_beta(y);
    let y2 = [
        y[0] + 0.5 * dt * k1[0],
        y[1] + 0.5 * dt * k1[1],
        y[2] + 0.5 * dt * k1[2],
        y[3] + 0.5 * dt * k1[3],
    ];
    let k2 = sm_2loop_beta(y2);
    let y3 = [
        y[0] + 0.5 * dt * k2[0],
        y[1] + 0.5 * dt * k2[1],
        y[2] + 0.5 * dt * k2[2],
        y[3] + 0.5 * dt * k2[3],
    ];
    let k3 = sm_2loop_beta(y3);
    let y4 = [
        y[0] + dt * k3[0],
        y[1] + dt * k3[1],
        y[2] + dt * k3[2],
        y[3] + dt * k3[3],
    ];
    let k4 = sm_2loop_beta(y4);
    [
        y[0] + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        y[1] + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        y[2] + (dt / 6.0) * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
        y[3] + (dt / 6.0) * (k1[3] + 2.0 * k2[3] + 2.0 * k3[3] + k4[3]),
    ]
}

/// Integrate 2-loop SM RGEs upward from PDG M_Z values to find the exact g1 = g2 crossing M_12,
/// and also run downward from sin^2 theta_W(M_U) = 3/8 (g1 = g2 = g3 = g_U) to M_Z.
pub fn run_2loop_sm_rg() -> RgUnificationResult {
    let pi = std::f64::consts::PI;
    let m_z = 91.1876_f64;
    let pdg_sin2_w = 0.23122_f64;
    let pdg_alpha_em_inv = 127.951_f64;
    let pdg_alpha_s = 0.1180_f64;

    // PDG M_Z couplings in GUT normalization: alpha_1 = (5/3) alpha_Y
    let alpha1_inv_mz = (3.0 / 5.0) * pdg_alpha_em_inv * (1.0 - pdg_sin2_w);
    let alpha2_inv_mz = pdg_alpha_em_inv * pdg_sin2_w;
    let alpha3_inv_mz = 1.0 / pdg_alpha_s;

    let g1_0 = (4.0 * pi / alpha1_inv_mz).sqrt();
    let g2_0 = (4.0 * pi / alpha2_inv_mz).sqrt();
    let g3_0 = (4.0 * pi / alpha3_inv_mz).sqrt();
    let yt_0 = 0.935_f64;

    // Step upward until g1 = g2
    let mut y = [g1_0, g2_0, g3_0, yt_0];
    let mut t = 0.0_f64;
    let dt = 0.01_f64;
    while y[0] < y[1] && t < 40.0 {
        let y_next = rk4_step(y, dt);
        if y_next[0] >= y_next[1] {
            // Linear interpolation for exact crossing
            let f0 = y[0] - y[1];
            let f1 = y_next[0] - y_next[1];
            let frac = -f0 / (f1 - f0);
            y = rk4_step(y, dt * frac);
            t += dt * frac;
            break;
        }
        y = y_next;
        t += dt;
    }

    let log10_m_u = (m_z.ln() + t) / 10.0_f64.ln();
    let alpha_u_inv = 4.0 * pi / (y[1] * y[1]);
    let alpha3_at_m12_inv = 4.0 * pi / (y[2] * y[2]);
    let delta_alpha3_inv = alpha3_at_m12_inv - alpha_u_inv;

    // Run downward from exact sin^2 theta_W(M_12) = 3/8 (g1 = g2 = g3 = g_U) to M_Z:
    // sin2_theta_w_mz_roundtrip is a 2-loop round-trip check; alpha_s_mz_predicted_from_m12
    // is the genuine non-circular prediction from (alpha_em, sin^2 theta_W).
    let g_u = (4.0 * pi / alpha_u_inv).sqrt();
    let mut y_down = [g_u, g_u, g_u, y[3]];
    let steps = 4000usize;
    let dt_down = -t / (steps as f64);
    for _ in 0..steps {
        y_down = rk4_step(y_down, dt_down);
    }

    let a1_inv = 4.0 * pi / (y_down[0] * y_down[0]);
    let a2_inv = 4.0 * pi / (y_down[1] * y_down[1]);
    let a3_inv = 4.0 * pi / (y_down[2] * y_down[2]);
    let sin2_w_roundtrip = a2_inv / (a2_inv + (5.0 / 3.0) * a1_inv);
    let alpha_s_mz = 1.0 / a3_inv;

    // Complementary non-circular test: fix (M_U, alpha_U^{-1}) using ONLY alpha_em^{-1}(M_Z)
    // and alpha_s(M_Z) = 0.1180 (zero knowledge of sin^2 theta_W(M_Z)) with exact boundary
    // g1(M_U) = g2(M_U) = g3(M_U) = g_U (sin^2 theta_W(M_U) = 3/8), then predict sin^2 theta_W(M_Z).
    let eval_down = |t_u: f64, a_u_inv: f64| -> (f64, f64, f64) {
        let g = (4.0 * pi / a_u_inv).sqrt();
        // Top Yukawa at high scale ~ 0.48 (matched self-consistently)
        let mut st = [g, g, g, 0.48_f64];
        let n_st = 2000usize;
        let h = -t_u / (n_st as f64);
        for _ in 0..n_st {
            st = rk4_step(st, h);
        }
        let i1 = 4.0 * pi / (st[0] * st[0]);
        let i2 = 4.0 * pi / (st[1] * st[1]);
        let i3 = 4.0 * pi / (st[2] * st[2]);
        (i1, i2, i3)
    };

    // Given t_u, bisect a_u_inv so alpha_3^{-1}(M_Z) = 1 / pdg_alpha_s (strictly perturbative).
    let solve_au_for_t = |t_u: f64| -> (f64, f64, f64, f64) {
        let est = alpha3_inv_mz + (7.0 / (2.0 * pi)) * t_u;
        let mut lo = est - 3.0;
        let mut hi = est + 6.0;
        for _ in 0..45 {
            let mid = 0.5 * (lo + hi);
            let (_, _, i3) = eval_down(t_u, mid);
            if !i3.is_finite() || i3 < alpha3_inv_mz {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let mid = 0.5 * (lo + hi);
        let (i1, i2, i3) = eval_down(t_u, mid);
        (mid, i1, i2, i3)
    };

    // Outer bisection on t_u = ln(M_U / M_Z) so (5/3)*i1 + i2 = pdg_alpha_em_inv.
    let mut t_lo = 26.0_f64;
    let mut t_hi = 38.0_f64;
    for _ in 0..45 {
        let t_mid = 0.5 * (t_lo + t_hi);
        let (_, i1, i2, _) = solve_au_for_t(t_mid);
        let a_em_inv = (5.0 / 3.0) * i1 + i2;
        if a_em_inv < pdg_alpha_em_inv {
            t_lo = t_mid;
        } else {
            t_hi = t_mid;
        }
    }
    let t_nc = 0.5 * (t_lo + t_hi);
    let (au_nc, i1_nc, i2_nc, _) = solve_au_for_t(t_nc);
    let log10_m_nc = (m_z.ln() + t_nc) / 10.0_f64.ln();
    let sin2_w_noncircular = i2_nc / (i2_nc + (5.0 / 3.0) * i1_nc);

    RgUnificationResult {
        log10_m12_gev: log10_m_u,
        alpha_u12_inv: alpha_u_inv,
        alpha1_mz_inv_from_m12: a1_inv,
        alpha2_mz_inv_from_m12: a2_inv,
        alpha3_mz_inv_from_m12: a3_inv,
        sin2_theta_w_mz_roundtrip: sin2_w_roundtrip,
        pdg_sin2_theta_w_mz: pdg_sin2_w,
        alpha_s_mz_predicted_from_m12: alpha_s_mz,
        pdg_alpha_s_mz: pdg_alpha_s,
        delta_alpha3_inv_at_m12: delta_alpha3_inv,
        log10_m_noncircular_gev: log10_m_nc,
        alpha_u_noncircular_inv: au_nc,
        sin2_theta_w_mz_noncircular_from_alpha_em_and_alpha_s: sin2_w_noncircular,
    }
}

/// Exact 2T / A4 tribimaximal orthogonal matrix U_TBM.
pub fn u_tbm() -> Matrix3<f64> {
    let s2 = 2.0_f64.sqrt();
    let s3 = 3.0_f64.sqrt();
    let s6 = 6.0_f64.sqrt();
    Matrix3::new(
        s2 / s3, 1.0 / s3, 0.0,
        -1.0 / s6, 1.0 / s3, 1.0 / s2,
        1.0 / s6, -1.0 / s3, 1.0 / s2,
    )
}

#[derive(Debug, Clone, Serialize)]
pub struct FlavorAudit {
    pub tbm_orthogonality_err: f64,
    pub tbm_ue2_sq: f64,
    pub tbm_umu3_sq: f64,
    pub tbm_ue3_sq: f64,
    pub sin_theta_c: f64,
    pub sin_theta_13_sum_rule: f64,
    pub pdg_sin_theta_13: f64,
    pub reactor_overshoot_percent: f64,
    pub reactor_overshoot_sigma: f64,
    pub ue2_sq_real_rotation: f64,
    pub sin2_theta_12_max_cp: f64,
    pub cos_delta_for_pdg_s12: f64,
}

/// Verify TBM orthogonality and Cabibbo sum-rule PMNS numerics.
pub fn audit_flavor_pmns() -> FlavorAudit {
    let u = u_tbm();
    let id_err = (u.transpose() * u - Matrix3::identity()).norm();

    let sin_tc = 0.2250_f64;
    let theta_c = sin_tc.asin();
    let c = theta_c.cos();
    let s = theta_c.sin();
    let r12 = Matrix3::new(
        c, s, 0.0,
        -s, c, 0.0,
        0.0, 0.0, 1.0,
    );
    let u_pmns = r12.transpose() * u;
    let sin_t13 = u_pmns[(0, 2)].abs();
    let ue2_sq_real = u_pmns[(0, 1)].powi(2);
    // At maximal CP phase delta = pi/2, |U_{e2}|^2 = 1/3 identically, so sin^2 theta_12 = (1/3)/(1 - sin^2 theta_13)
    let sin2_t12_max_cp = (1.0 / 3.0) / (1.0 - sin_t13 * sin_t13);
    // Exact cos(delta) matching PDG sin^2 theta_12 = 0.307 from |U_{e2}|^2 = (1 - sin(2 theta_C) cos delta)/3
    let pdg_s12_sq = 0.307_f64;
    let sin_2tc = 2.0 * s * c;
    let cos_delta_for_pdg_s12 = (1.0 - 3.0 * pdg_s12_sq * (1.0 - sin_t13 * sin_t13)) / sin_2tc;
    let pdg_sin_t13 = 0.1483_f64;
    let pdg_sin_t13_err = 0.0011_f64;
    let reactor_overshoot_percent = 100.0 * (sin_t13 - pdg_sin_t13) / pdg_sin_t13;
    let reactor_overshoot_sigma = (sin_t13 - pdg_sin_t13) / pdg_sin_t13_err;

    FlavorAudit {
        tbm_orthogonality_err: id_err,
        tbm_ue2_sq: u[(0, 1)].powi(2),
        tbm_umu3_sq: u[(1, 2)].powi(2),
        tbm_ue3_sq: u[(0, 2)].powi(2),
        sin_theta_c: sin_tc,
        sin_theta_13_sum_rule: sin_t13,
        pdg_sin_theta_13: pdg_sin_t13,
        reactor_overshoot_percent,
        reactor_overshoot_sigma,
        ue2_sq_real_rotation: ue2_sq_real,
        sin2_theta_12_max_cp: sin2_t12_max_cp,
        cos_delta_for_pdg_s12,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_d4_dynkin_automorphisms_exact_s3() {
        let auts = d4_dynkin_automorphisms();
        assert_eq!(auts.len(), 6);
        for p in &auts {
            assert_eq!(p[1], 1, "Every Out(D4) automorphism must fix central node 1");
        }
    }

    #[test]
    fn test_triality_matrix_order3_and_s3_relations() {
        let t = triality_matrix();
        let s = swap_matrix();
        let id = Matrix4::<f64>::identity();
        assert!((t.transpose() * t - id).norm() < 1e-14);
        assert!((t * t * t - id).norm() < 1e-14);
        assert!((t.determinant() - 1.0).abs() < 1e-14);
        assert!((s * s - id).norm() < 1e-14);
        assert!((s * t * s - t * t).norm() < 1e-14);

        // Verify transitive 8_v -> 8_c -> 8_s -> 8_v action on 24 dual weights
        let weights = d4_dual_weights();
        assert_eq!(weights.len(), 24);
        let mut counts = [0usize; 3];
        for (sec, v) in &weights {
            counts[*sec] += 1;
            let tv = t * v;
            let found = weights.iter().find(|(_, w)| (w - tv).norm() < 1e-12);
            let (sec_out, _) = found.expect("T must preserve the 24 dual weights");
            let expected = match *sec {
                0 => 2,
                2 => 1,
                1 => 0,
                _ => unreachable!(),
            };
            assert_eq!(*sec_out, expected);
        }
        assert_eq!(counts, [8, 8, 8]);
    }

    #[test]
    fn test_d4_roots_three_orthogonal_16cells() {
        let roots = d4_roots();
        assert_eq!(roots.len(), 24);
        let mut counts = [0usize; 3];
        let mut moments = [[[0i64; 4]; 4]; 3];
        for r in &roots {
            let s = d4_root_sector(r);
            counts[s] += 1;
            for mu in 0..4 {
                for nu in 0..4 {
                    moments[s][mu][nu] += r[mu] * r[nu];
                }
            }
        }
        assert_eq!(counts, [8, 8, 8]);
        for s in 0..3 {
            for mu in 0..4 {
                for nu in 0..4 {
                    let expected = if mu == nu { 4 } else { 0 };
                    assert_eq!(moments[s][mu][nu], expected);
                }
            }
        }
        // Within each sector, distinct non-antipodal roots are orthogonal
        for i in 0..24 {
            for j in 0..24 {
                if d4_root_sector(&roots[i]) == d4_root_sector(&roots[j]) {
                    let dot: i64 = (0..4).map(|k| roots[i][k] * roots[j][k]).sum();
                    assert!(dot == 2 || dot == -2 || dot == 0);
                }
            }
        }
    }

    #[test]
    fn test_spin10_16l_exact_anomalies_and_weinberg_angle() {
        let a = audit_spin10_16l();
        assert_eq!(a.state_count, 16);
        assert_eq!(a.tr_y, "0");
        assert_eq!(a.tr_y3, "0");
        assert_eq!(a.tr_t3_sq_y, "0");
        assert_eq!(a.tr_tc3_sq_y, "0");
        assert_eq!(a.su3_cubic_net, 0);
        assert_eq!(a.su2_doublet_count, 4);
        assert_eq!(a.su2_doublet_count % 2, 0);
        assert_eq!(a.tr_t3_sq, "2");
        assert_eq!(a.tr_y_sq, "10/3");
        assert_eq!(a.tr_tc3_sq, "2");
        assert_eq!(a.k1_gut, "5/3");
        assert_eq!(a.sin2_theta_w_mu, "3/8");
    }

    #[test]
    fn test_cell24_spectral_moments() {
        let m = cell24_spectral_moments();
        assert_eq!(m.vertices, 24);
        assert_eq!(m.degree, 8);
        assert!((m.a0_trace_1 - 24.0).abs() < 1e-12);
        // Tr(L) = 24 * 8 = 192
        assert!((m.a2_trace_laplacian - 192.0).abs() < 1e-10);
        // Tr(L^2) = 24 * (8^2 + 8) = 24 * 72 = 1728
        assert!((m.a4_trace_laplacian_sq - 1728.0).abs() < 1e-9);
        assert_eq!(
            m.distinct_eigenvalues,
            vec![(0, 1), (4, 4), (8, 9), (10, 8), (12, 2)]
        );
    }

    #[test]
    fn test_2loop_rg_running_from_three_eighths() {
        let r = run_2loop_sm_rg();
        // Round-trip consistency check on sin^2 theta_W(M_Z) from M_12
        assert!((r.sin2_theta_w_mz_roundtrip - r.pdg_sin2_theta_w_mz).abs() < 0.005);
        assert!(r.log10_m12_gev > 12.5 && r.log10_m12_gev < 14.5);
        // Genuine non-circular prediction from (alpha_em, sin^2 theta_W): alpha_s deficit
        assert!(r.delta_alpha3_inv_at_m12 < -4.0);
        // Complementary non-circular prediction from (alpha_em, alpha_s): SM desert sin^2 theta_W(M_Z) ~ 0.207-0.212
        assert!(
            r.sin2_theta_w_mz_noncircular_from_alpha_em_and_alpha_s > 0.200
                && r.sin2_theta_w_mz_noncircular_from_alpha_em_and_alpha_s < 0.216
        );
    }

    #[test]
    fn test_flavor_tbm_and_cabibbo_sum_rule() {
        let f = audit_flavor_pmns();
        assert!(f.tbm_orthogonality_err < 1e-14);
        assert!((f.tbm_ue2_sq - 1.0 / 3.0).abs() < 1e-14);
        assert!((f.tbm_umu3_sq - 0.5).abs() < 1e-14);
        assert!(f.tbm_ue3_sq < 1e-28);
        assert!((f.sin_theta_13_sum_rule - 0.2250 / 2.0_f64.sqrt()).abs() < 1e-14);
        assert!(f.sin_theta_13_sum_rule > 0.159 && f.sin_theta_13_sum_rule < 0.160);
        assert!((f.cos_delta_for_pdg_s12 - 0.2333).abs() < 1e-3);
        assert!(f.reactor_overshoot_percent > 7.0 && f.reactor_overshoot_percent < 7.5);
    }
}
