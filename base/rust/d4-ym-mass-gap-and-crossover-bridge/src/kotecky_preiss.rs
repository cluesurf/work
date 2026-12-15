use std::f64::consts::{E, PI};

use serde::Serialize;

use crate::d4_rp::{clean_zero, d4_roots, dot4};

#[derive(Debug, Clone, Serialize)]
pub struct HoneycombComplexSummary {
    pub roots_at_origin: usize,
    pub edges_per_site: usize,
    pub triangles_at_origin: usize,
    pub triangles_per_site: usize,
    pub tetrahedra_at_origin: usize,
    pub tetrahedra_per_site: usize,
    pub tetrahedra_per_triangle: usize,
    pub sixteen_cells_per_site: usize,
    pub euler_characteristic: i64,
    pub flux_squared_density_per_plane: [f64; 6],
    pub flux_isotropy_max_error: f64,
    pub continuum_coupling_factor_d4_to_z4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct KoteckyPreissRow {
    pub group: String,
    pub lattice: String,
    pub adjacency_degree_delta_p: usize,
    pub minimal_polymer_faces_f_min: usize,
    pub optimal_r: f64,
    pub optimal_a: f64,
    pub m_kp_threshold: f64,
    pub beta_kp: f64,
    pub matched_continuum_coupling: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MonopoleRatioRow {
    pub beta_f_z4: f64,
    pub beta_a_z4: f64,
    pub beta_f_d4: f64,
    pub beta_a_d4: f64,
    pub rho_monopole_z4: f64,
    pub rho_monopole_d4: f64,
    pub ratio_d4_over_z4: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct VariationalTransitionRow {
    pub scheme: String,
    pub lattice: String,
    pub pure_fundamental_beta_c: f64,
    pub pure_fundamental_continuum_c: f64,
    pub pure_adjoint_beta_c: f64,
    pub pure_adjoint_continuum_c: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct KoteckyPreissAndMonopoleAudit {
    pub honeycomb: HoneycombComplexSummary,
    pub su2_sup_norm_identity_max_error: f64,
    pub su3_haar_normalization_error: f64,
    pub kotecky_preiss_rows: Vec<KoteckyPreissRow>,
    pub su2_continuum_extension_ratio: f64,
    pub su3_continuum_extension_ratio: f64,
    pub monopole_ratio_rows: Vec<MonopoleRatioRow>,
    pub variational_transition_rows: Vec<VariationalTransitionRow>,
}

pub fn bessel_i(order: usize, x: f64) -> f64 {
    let half = 0.5 * x;
    let mut acc = 0.0_f64;
    let mut fact_k = 1.0_f64;
    let mut fact_kn = 1.0_f64;
    for j in 1..=order {
        fact_kn *= j as f64;
    }
    let mut half_pow = half.powi(order as i32);
    let half_sq = half * half;
    for k in 0..60 {
        if k > 0 {
            fact_k *= k as f64;
            fact_kn *= (k + order) as f64;
            half_pow *= half_sq;
        }
        let term = half_pow / (fact_k * fact_kn);
        acc += term;
        if term < 1e-18 * (acc + 1e-300) {
            break;
        }
    }
    acc
}

pub fn su2_sup_norm_m(beta: f64) -> f64 {
    if beta < 1e-12 {
        return 0.0;
    }
    beta * beta.exp() / (2.0 * bessel_i(1, beta)) - 1.0
}

fn solve_kp_m_threshold(delta_p: usize, f_min: usize) -> (f64, f64, f64) {
    let dp = delta_p as f64;
    let mut best_m = 0.0_f64;
    let mut best_r = 0.0_f64;
    let mut best_a = 0.0_f64;
    let steps = 40_000_usize;
    for i in 1..steps {
        let r = (i as f64) / ((steps + 1) as f64);
        let a = ((dp + 1.0) / (E * dp)) * r.powi(f_min as i32) / (1.0 - r);
        if a > 50.0 {
            continue;
        }
        let m = r * (-a).exp() / (E * dp);
        if m > best_m {
            best_m = m;
            best_r = r;
            best_a = a;
        }
    }
    (best_m, best_r, best_a)
}

fn invert_monotone<F: Fn(f64) -> f64>(func: F, target: f64, mut lo: f64, mut hi: f64) -> f64 {
    for _ in 0..90 {
        let mid = 0.5 * (lo + hi);
        if func(mid) < target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

pub struct Su3WeylGrid {
    pub weights: Vec<f64>,
    pub re_tr_over_3: Vec<f64>,
}

pub fn build_su3_weyl_grid(n_side: usize) -> Su3WeylGrid {
    let h = 2.0 * PI / (n_side as f64);
    let mut weights = Vec::with_capacity(n_side * n_side);
    let mut re_tr_over_3 = Vec::with_capacity(n_side * n_side);
    let denom = (n_side * n_side) as f64;
    for i in 0..n_side {
        let t1 = -PI + (i as f64 + 0.5) * h;
        for j in 0..n_side {
            let t2 = -PI + (j as f64 + 0.5) * h;
            let t3 = -(t1 + t2);
            let d12 = (0.5 * (t1 - t2)).sin();
            let d23 = (0.5 * (t2 - t3)).sin();
            let d31 = (0.5 * (t3 - t1)).sin();
            let w = (64.0 / 6.0) * (d12 * d12 * d23 * d23 * d31 * d31) / denom;
            weights.push(w);
            re_tr_over_3.push((t1.cos() + t2.cos() + t3.cos()) / 3.0);
        }
    }
    Su3WeylGrid {
        weights,
        re_tr_over_3,
    }
}

impl Su3WeylGrid {
    pub fn log_z1(&self, beta: f64) -> f64 {
        let z: f64 = self
            .weights
            .iter()
            .zip(self.re_tr_over_3.iter())
            .map(|(&w, &r)| w * (beta * r - beta).exp())
            .sum();
        z.ln() + beta
    }

    pub fn sup_norm_m(&self, beta: f64) -> f64 {
        let z: f64 = self
            .weights
            .iter()
            .zip(self.re_tr_over_3.iter())
            .map(|(&w, &r)| w * (beta * r).exp())
            .sum();
        beta.exp() / z - 1.0
    }
}

fn su2_c_mixed(bf: f64, ba: f64, n_max: usize, quad_n: usize) -> Vec<f64> {
    let h = PI / (quad_n as f64);
    let mut thetas = Vec::with_capacity(quad_n);
    let mut sins = Vec::with_capacity(quad_n);
    let mut s_vals = Vec::with_capacity(quad_n);
    let mut s_max = f64::NEG_INFINITY;
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        let c = th.cos();
        let s = bf * c + ba * (4.0 * c * c - 1.0) / 3.0;
        s_max = s_max.max(s);
        thetas.push(th);
        sins.push(th.sin());
        s_vals.push(s);
    }
    let ws: Vec<f64> = s_vals
        .iter()
        .zip(sins.iter())
        .map(|(&sv, &sn)| (sv - s_max).exp() * sn)
        .collect();
    let c0 = (2.0 / PI)
        * h
        * ws.iter()
            .zip(sins.iter())
            .map(|(&w, &sn)| w * sn)
            .sum::<f64>();
    let mut cs = Vec::with_capacity(n_max + 1);
    cs.push(1.0);
    for n in 1..=n_max {
        let cn = (2.0 / PI)
            * h
            * ws.iter()
                .zip(thetas.iter())
                .map(|(&w, &th)| w * (((n + 1) as f64) * th).sin())
                .sum::<f64>()
            / (((n + 1) as f64) * c0);
        cs.push(cn);
    }
    cs
}

fn monopole_ratio(faces: i32, bf: f64, ba: f64, quad_n: usize) -> f64 {
    let cs = su2_c_mixed(bf, ba, 36, quad_n);
    let mut z_even = 0.0_f64;
    let mut z_odd = 0.0_f64;
    for (n, &c) in cs.iter().enumerate() {
        let term = ((n + 1) as f64).powi(2) * c.powi(faces);
        if n % 2 == 0 {
            z_even += term;
        } else {
            z_odd += term;
        }
    }
    (z_even - z_odd) / (z_even + z_odd)
}

fn link_moments(h_f: f64, h_a: f64, quad_n: usize) -> (f64, f64, f64) {
    let h = PI / (quad_n as f64);
    let mut s_vals = Vec::with_capacity(quad_n);
    let mut cos_vals = Vec::with_capacity(quad_n);
    let mut adj_vals = Vec::with_capacity(quad_n);
    let mut sin2_vals = Vec::with_capacity(quad_n);
    let mut s_max = f64::NEG_INFINITY;
    for k in 0..quad_n {
        let th = (k as f64 + 0.5) * h;
        let c = th.cos();
        let a = (4.0 * c * c - 1.0) / 3.0;
        let s = h_f * c + h_a * a;
        s_max = s_max.max(s);
        s_vals.push(s);
        cos_vals.push(c);
        adj_vals.push(a);
        sin2_vals.push(th.sin().powi(2));
    }
    let ws: Vec<f64> = s_vals
        .iter()
        .zip(sin2_vals.iter())
        .map(|(&s, &s2)| (s - s_max).exp() * s2)
        .collect();
    let z_shift = (2.0 / PI) * h * ws.iter().sum::<f64>();
    let ln_z = z_shift.ln() + s_max;
    let v_f = (2.0 / PI)
        * h
        * ws.iter()
            .zip(cos_vals.iter())
            .map(|(&w, &c)| w * c)
            .sum::<f64>()
        / z_shift;
    let v_a = (2.0 / PI)
        * h
        * ws.iter()
            .zip(adj_vals.iter())
            .map(|(&w, &a)| w * a)
            .sum::<f64>()
        / z_shift;
    (ln_z, v_f, v_a)
}

fn solve_variational_best_v(
    beta_f: f64,
    beta_a: f64,
    c2: f64,
    c_high: f64,
    p_high: i32,
    quad_n: usize,
) -> (f64, f64) {
    let seeds = [
        (0.0_f64, 0.0_f64),
        (0.05, 0.0),
        (0.0, 0.05),
        (0.5, 0.5),
        (2.0, 0.0),
        (0.0, 2.0),
        (5.0, 5.0),
        (15.0, 0.0),
        (0.0, 15.0),
    ];
    let mut best_f = f64::NEG_INFINITY;
    let mut best_vf = 0.0_f64;
    let mut best_va = 0.0_f64;
    for &(mut hf, mut ha) in &seeds {
        for _ in 0..350 {
            let (_, vf, va) = link_moments(hf, ha, quad_n);
            let nhf = beta_f * (2.0 * c2 * vf + (p_high as f64) * c_high * vf.powi(p_high - 1));
            let nha = beta_a * (2.0 * c2 * va + (p_high as f64) * c_high * va.powi(p_high - 1));
            let hf_new = 0.5 * hf + 0.5 * nhf;
            let ha_new = 0.5 * ha + 0.5 * nha;
            if (hf_new - hf).abs() + (ha_new - ha).abs() < 1e-11 {
                hf = hf_new;
                ha = ha_new;
                break;
            }
            hf = hf_new;
            ha = ha_new;
        }
        let (ln_z, vf, va) = link_moments(hf, ha, quad_n);
        let res = (hf
            - beta_f * (2.0 * c2 * vf + (p_high as f64) * c_high * vf.powi(p_high - 1)))
        .abs()
            + (ha - beta_a * (2.0 * c2 * va + (p_high as f64) * c_high * va.powi(p_high - 1)))
                .abs();
        if res < 1e-6 {
            let f_val = ln_z - hf * vf - ha * va
                + c2 * (beta_f * vf * vf + beta_a * va * va)
                + c_high * (beta_f * vf.powi(p_high) + beta_a * va.powi(p_high));
            if f_val > best_f {
                best_f = f_val;
                best_vf = vf;
                best_va = va;
            }
        }
    }
    (best_vf, best_va)
}

fn find_variational_transition(
    fundamental: bool,
    c2: f64,
    c_high: f64,
    p_high: i32,
    quad_n: usize,
) -> f64 {
    let mut lo = 0.1_f64;
    let mut hi = 8.0_f64;
    for _ in 0..38 {
        let mid = 0.5 * (lo + hi);
        let (vf, va) = if fundamental {
            solve_variational_best_v(mid, 0.0, c2, c_high, p_high, quad_n)
        } else {
            solve_variational_best_v(0.0, mid, c2, c_high, p_high, quad_n)
        };
        let order_param = if fundamental { vf } else { va };
        if order_param < 0.05 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

pub fn run_kotecky_preiss_and_monopole_audit(smoke: bool) -> KoteckyPreissAndMonopoleAudit {
    let roots = d4_roots();

    let mut tri_pairs = Vec::new();
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if dot4(roots[i], roots[j]) == 1 {
                tri_pairs.push((i, j));
            }
        }
    }

    let mut tets = Vec::new();
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if dot4(roots[i], roots[j]) != 1 {
                continue;
            }
            for k in (j + 1)..roots.len() {
                if dot4(roots[i], roots[k]) == 1 && dot4(roots[j], roots[k]) == 1 {
                    tets.push((i, j, k));
                }
            }
        }
    }

    let (t0_i, t0_j) = tri_pairs[0];
    let tets_per_tri = tets
        .iter()
        .filter(|&&(a, b, c)| {
            (a == t0_i || b == t0_i || c == t0_i) && (a == t0_j || b == t0_j || c == t0_j)
        })
        .count();

    let mut densities = [0.0_f64; 6];
    let mut plane_idx = 0_usize;
    for mu in 0..4 {
        for nu in (mu + 1)..4 {
            let mut sum_sq = 0.0_f64;
            for &(i, j) in &tri_pairs {
                let area =
                    0.5 * ((roots[i][mu] * roots[j][nu] - roots[i][nu] * roots[j][mu]) as f64);
                sum_sq += area * area;
            }
            densities[plane_idx] = clean_zero((sum_sq / 3.0) / 2.0);
            plane_idx += 1;
        }
    }
    let iso_err = densities
        .iter()
        .map(|&d| (d - 2.0).abs())
        .fold(0.0_f64, f64::max);

    let honeycomb = HoneycombComplexSummary {
        roots_at_origin: roots.len(),
        edges_per_site: roots.len() / 2,
        triangles_at_origin: tri_pairs.len(),
        triangles_per_site: tri_pairs.len() / 3,
        tetrahedra_at_origin: tets.len(),
        tetrahedra_per_site: tets.len() / 4,
        tetrahedra_per_triangle: tets_per_tri,
        sixteen_cells_per_site: 3,
        euler_characteristic: 1 - 12 + 32 - 24 + 3,
        flux_squared_density_per_plane: densities,
        flux_isotropy_max_error: clean_zero(iso_err),
        continuum_coupling_factor_d4_to_z4: 2.0,
    };

    // Verify SU(2) sup-norm closed form sum_{n>=1} (n+1)^2 I_{n+1}(beta)/I_1(beta) = beta e^beta / (2 I_1(beta)) - 1.
    let mut sup_err = 0.0_f64;
    for &b in &[0.1_f64, 0.5, 1.0] {
        let i1 = bessel_i(1, b);
        let m_sum: f64 = (1..=32)
            .map(|n| ((n + 1) as f64).powi(2) * (bessel_i(n + 1, b) / i1))
            .sum();
        let m_closed = su2_sup_norm_m(b);
        sup_err = sup_err.max((m_sum - m_closed).abs());
    }

    let (m_kp_d4, r_d4, a_d4) = solve_kp_m_threshold(21, 4);
    let (m_kp_z4, r_z4, a_z4) = solve_kp_m_threshold(20, 6);

    let b2_d4 = invert_monotone(su2_sup_norm_m, m_kp_d4, 0.0, 2.0);
    let b2_z4 = invert_monotone(su2_sup_norm_m, m_kp_z4, 0.0, 2.0);

    let n3 = if smoke { 48 } else { 80 };
    let su3_grid = build_su3_weyl_grid(n3);
    let haar_sum: f64 = su3_grid.weights.iter().sum();
    let su3_haar_err = (haar_sum - 1.0).abs();

    let b3_d4 = invert_monotone(|b| su3_grid.sup_norm_m(b), m_kp_d4, 0.0, 2.0);
    let b3_z4 = invert_monotone(|b| su3_grid.sup_norm_m(b), m_kp_z4, 0.0, 2.0);

    let kotecky_preiss_rows = vec![
        KoteckyPreissRow {
            group: "SU(2)".to_string(),
            lattice: "D4".to_string(),
            adjacency_degree_delta_p: 21,
            minimal_polymer_faces_f_min: 4,
            optimal_r: clean_zero(r_d4),
            optimal_a: clean_zero(a_d4),
            m_kp_threshold: clean_zero(m_kp_d4),
            beta_kp: clean_zero(b2_d4),
            matched_continuum_coupling: clean_zero(2.0 * b2_d4),
        },
        KoteckyPreissRow {
            group: "SU(2)".to_string(),
            lattice: "Z4".to_string(),
            adjacency_degree_delta_p: 20,
            minimal_polymer_faces_f_min: 6,
            optimal_r: clean_zero(r_z4),
            optimal_a: clean_zero(a_z4),
            m_kp_threshold: clean_zero(m_kp_z4),
            beta_kp: clean_zero(b2_z4),
            matched_continuum_coupling: clean_zero(b2_z4),
        },
        KoteckyPreissRow {
            group: "SU(3)".to_string(),
            lattice: "D4".to_string(),
            adjacency_degree_delta_p: 21,
            minimal_polymer_faces_f_min: 4,
            optimal_r: clean_zero(r_d4),
            optimal_a: clean_zero(a_d4),
            m_kp_threshold: clean_zero(m_kp_d4),
            beta_kp: clean_zero(b3_d4),
            matched_continuum_coupling: clean_zero(2.0 * b3_d4),
        },
        KoteckyPreissRow {
            group: "SU(3)".to_string(),
            lattice: "Z4".to_string(),
            adjacency_degree_delta_p: 20,
            minimal_polymer_faces_f_min: 6,
            optimal_r: clean_zero(r_z4),
            optimal_a: clean_zero(a_z4),
            m_kp_threshold: clean_zero(m_kp_z4),
            beta_kp: clean_zero(b3_z4),
            matched_continuum_coupling: clean_zero(b3_z4),
        },
    ];

    let mon_quad = if smoke { 200 } else { 400 };
    let mon_specs = [
        (0.5_f64, 0.0_f64),
        (1.0, 0.0),
        (2.0, 0.0),
        (2.2, 0.0),
        (1.5, 0.9),
        (1.0, 1.5),
        (0.5, 2.0),
        (0.0, 2.0),
    ];
    let monopole_ratio_rows = mon_specs
        .iter()
        .map(|&(bf_z, ba_z)| {
            let rho_z = monopole_ratio(6, bf_z, ba_z, mon_quad);
            let rho_d = monopole_ratio(4, 0.5 * bf_z, 0.5 * ba_z, mon_quad);
            MonopoleRatioRow {
                beta_f_z4: clean_zero(bf_z),
                beta_a_z4: clean_zero(ba_z),
                beta_f_d4: clean_zero(0.5 * bf_z),
                beta_a_d4: clean_zero(0.5 * ba_z),
                rho_monopole_z4: clean_zero(rho_z),
                rho_monopole_d4: clean_zero(rho_d),
                ratio_d4_over_z4: clean_zero(rho_d / rho_z),
            }
        })
        .collect();

    let mf_quad = if smoke { 120 } else { 200 };
    let var_specs = [
        ("single_link_mf", "Z4", 0.0_f64, 1.5_f64, 4_i32, 1.0_f64),
        ("single_link_mf", "D4", 0.0, 8.0 / 3.0, 3, 2.0),
        ("axial_gauge_mf", "Z4", 1.0, 1.0, 4, 1.0),
        ("axial_gauge_mf", "D4", 8.0 / 11.0, 24.0 / 11.0, 3, 2.0),
    ];
    let variational_transition_rows = var_specs
        .iter()
        .map(|&(scheme, lattice, c2, ch, ph, mult)| {
            let bf_c = find_variational_transition(true, c2, ch, ph, mf_quad);
            let ba_c = find_variational_transition(false, c2, ch, ph, mf_quad);
            VariationalTransitionRow {
                scheme: scheme.to_string(),
                lattice: lattice.to_string(),
                pure_fundamental_beta_c: clean_zero(bf_c),
                pure_fundamental_continuum_c: clean_zero(mult * bf_c),
                pure_adjoint_beta_c: clean_zero(ba_c),
                pure_adjoint_continuum_c: clean_zero(mult * (8.0 / 3.0) * ba_c),
            }
        })
        .collect();

    KoteckyPreissAndMonopoleAudit {
        honeycomb,
        su2_sup_norm_identity_max_error: clean_zero(sup_err),
        su3_haar_normalization_error: clean_zero(su3_haar_err),
        kotecky_preiss_rows,
        su2_continuum_extension_ratio: clean_zero((2.0 * b2_d4) / b2_z4),
        su3_continuum_extension_ratio: clean_zero((2.0 * b3_d4) / b3_z4),
        monopole_ratio_rows,
        variational_transition_rows,
    }
}
