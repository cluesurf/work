//! Pillar 2: Multi-link product `SU(2)` Haar Weyl integration (`k = 1, 2, 3, 4`), exact character
//! expansion partition functions for the coupled `D_4` tetrahedron (`4` triangles, `3` independent
//! gauge-fixed links) versus the `Z^4` 3-cube (`6` squares, `5` independent gauge-fixed links),
//! deterministic 3-link `SU(2)` Haar quadrature cross-check, and exact rational Dobrushin/polymer
//! contraction envelopes at matched continuum coupling.

use base::d4::{d4_roots_24, dot4_i32};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use std::collections::BTreeSet;
use std::f64::consts::PI;

pub fn big_rat(n: i128, d: i128) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

pub fn big_rat_to_f64(r: &BigRational) -> f64 {
    r.to_f64().unwrap_or_else(|| {
        let b_num = r.numer().bits() as i32;
        let b_den = r.denom().bits() as i32;
        let shift = (b_num.max(b_den) - 900).max(0) as u32;
        let n = (r.numer() >> shift).to_f64().unwrap_or(0.0);
        let d = (r.denom() >> shift).to_f64().unwrap_or(1.0);
        n / d
    })
}

pub fn format_big_rat(r: &BigRational) -> String {
    if r.denom().is_one() {
        format!("{}", r.numer())
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

/// Strictly outward-rounded 5-decimal string for a rational lower bound (floored).
pub fn outward_lower_5dp(r: &BigRational) -> (f64, String) {
    let scale = BigInt::from(100_000i64);
    let scaled = (r * BigRational::from_integer(scale.clone())).floor().to_integer();
    let floored_rat = BigRational::new(scaled.clone(), scale);
    assert!(floored_rat <= *r, "outward lower rounding must satisfy lower_printed <= lower_exact");
    let v = big_rat_to_f64(&floored_rat);
    (v, format_scaled_5dp(&scaled))
}

/// Strictly outward-rounded 5-decimal string for a rational upper bound (ceiled).
pub fn outward_upper_5dp(r: &BigRational) -> (f64, String) {
    let scale = BigInt::from(100_000i64);
    let scaled = (r * BigRational::from_integer(scale.clone())).ceil().to_integer();
    let ceiled_rat = BigRational::new(scaled.clone(), scale);
    assert!(*r <= ceiled_rat, "outward upper rounding must satisfy upper_exact <= upper_printed");
    let v = big_rat_to_f64(&ceiled_rat);
    (v, format_scaled_5dp(&scaled))
}

fn format_scaled_5dp(scaled: &BigInt) -> String {
    let neg = scaled < &BigInt::zero();
    let mag = if neg { -scaled } else { scaled.clone() };
    let scale = BigInt::from(100_000i64);
    let int_part = &mag / &scale;
    let frac_part = (&mag % &scale).to_u64().unwrap();
    if neg {
        format!("-{int_part}.{frac_part:05}")
    } else {
        format!("{int_part}.{frac_part:05}")
    }
}

fn big_factorial(n: usize) -> BigInt {
    let mut acc = BigInt::one();
    for k in 2..=n {
        acc *= BigInt::from(k);
    }
    acc
}

fn pow_big_rat(base: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    let mut b = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc *= &b;
        }
        e >>= 1;
        if e > 0 {
            b = &b * &b;
        }
    }
    acc
}

/// Evaluates the spin-`n/2` irreducible character `chi_{n/2}(theta) = U_n(cos theta)` of `SU(2)`.
pub fn su2_char(n: usize, theta: f64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let c = 2.0 * theta.cos();
    if n == 1 {
        return c;
    }
    let mut u_prev = 1.0;
    let mut u_curr = c;
    for _ in 2..=n {
        let u_next = c * u_curr - u_prev;
        u_prev = u_curr;
        u_curr = u_next;
    }
    u_curr
}

/// Exact `k`-th term of the modified Bessel series `I_order(beta)`.
pub fn bessel_term_rat(order: usize, k: usize, beta: &BigRational) -> BigRational {
    let half_beta = beta / BigRational::from_integer(BigInt::from(2));
    let num_pow = pow_big_rat(&half_beta, 2 * k + order);
    let denom = big_factorial(k) * big_factorial(k + order);
    num_pow / BigRational::from_integer(denom)
}

/// Rigorous rational enclosure `[lower, upper]` for `I_order(beta)` (`beta > 0`) with exact
/// geometric tail bound whenever `(beta / 2)^2 / ((K + 1)(K + 1 + order)) < 1`.
pub fn bessel_enclosure_rat(
    order: usize,
    beta: &BigRational,
    k_terms: usize,
) -> (BigRational, BigRational) {
    let mut partial = BigRational::zero();
    for k in 0..k_terms {
        partial += bessel_term_rat(order, k, beta);
    }
    let half_beta = beta / BigRational::from_integer(BigInt::from(2));
    let ratio_q = (&half_beta * &half_beta)
        / BigRational::from_integer(BigInt::from((k_terms + 1) * (k_terms + 1 + order)));
    assert!(
        ratio_q < BigRational::one(),
        "geometric tail ratio q must be strictly below 1 (order={order}, k={k_terms})"
    );
    let tail_lead = bessel_term_rat(order, k_terms, beta);
    let tail_upper = tail_lead / (BigRational::one() - ratio_q);
    let upper = &partial + &tail_upper;
    (partial, upper)
}

/// Rigorous rational enclosure `[u_lo, u_hi]` for `u_n(beta) = I_{n+1}(beta) / I_1(beta)` (`beta > 0`).
pub fn character_ratio_enclosure_rat(
    n: usize,
    beta: &BigRational,
    k_terms: usize,
) -> (BigRational, BigRational) {
    if n == 0 {
        return (BigRational::one(), BigRational::one());
    }
    let (i1_lo, i1_hi) = bessel_enclosure_rat(1, beta, k_terms);
    let (in1_lo, in1_hi) = bessel_enclosure_rat(n + 1, beta, k_terms);
    assert!(i1_lo > BigRational::zero());
    (&in1_lo / &i1_hi, &in1_hi / &i1_lo)
}

/// Rigorous rational enclosure for `c_0(beta) = (2 / beta) I_1(beta)`.
pub fn c0_enclosure_rat(beta: &BigRational, k_terms: usize) -> (BigRational, BigRational) {
    let (i1_lo, i1_hi) = bessel_enclosure_rat(1, beta, k_terms);
    let factor = BigRational::from_integer(BigInt::from(2)) / beta;
    (&factor * &i1_lo, &factor * &i1_hi)
}

/// Rigorous rational enclosure for the normalized closed-surface `SU(2)` partition function
/// `Z_F(beta) / c_0(beta)^F = 1 + sum_{n >= 1} (n + 1)^2 u_n(beta)^F`
/// (`F = 4` for the `D_4` tetrahedron, `F = 6` for the `Z^4` 3-cube).
/// Tail bound uses the exact global inequality `u_n(beta) <= (beta / 2)^n / (n + 1)!`,
/// so for `n >= N_cut` with `r_tail = (beta / 2)^F / (N_cut + 2)^F * ((N_cut + 2)/(N_cut + 1))^2 < 1`,
/// the tail is strictly bounded by a geometric series.
pub fn cluster_excess_enclosure_rat(
    faces: usize,
    beta: &BigRational,
    n_cut: usize,
    k_bessel: usize,
) -> (BigRational, BigRational) {
    let mut sum_lo = BigRational::zero();
    let mut sum_hi = BigRational::zero();
    for n in 1..n_cut {
        let (u_lo, u_hi) = character_ratio_enclosure_rat(n, beta, k_bessel);
        let weight = BigRational::from_integer(BigInt::from(((n + 1) * (n + 1)) as i128));
        sum_lo += &weight * pow_big_rat(&u_lo, faces);
        sum_hi += &weight * pow_big_rat(&u_hi, faces);
    }
    // Tail from n = n_cut to infinity:
    // term(n) <= (n + 1)^2 * ((beta / 2)^n / (n + 1)!)^F.
    let half_beta = beta / BigRational::from_integer(BigInt::from(2));
    let lead_u = pow_big_rat(&half_beta, n_cut) / BigRational::from_integer(big_factorial(n_cut + 1));
    let lead_term = BigRational::from_integer(BigInt::from(((n_cut + 1) * (n_cut + 1)) as i128))
        * pow_big_rat(&lead_u, faces);
    // Ratio term(n+1)/term(n) <= ((n+2)/(n+1))^2 * ((beta/2) / (n+2))^F <= ratio at n = n_cut.
    let step_dim = big_rat((n_cut + 2) as i128, (n_cut + 1) as i128);
    let step_fac = &half_beta / BigRational::from_integer(BigInt::from((n_cut + 2) as i128));
    let tail_q = (&step_dim * &step_dim) * pow_big_rat(&step_fac, faces);
    assert!(
        tail_q < BigRational::one(),
        "cluster series tail ratio must be < 1 (faces={faces}, n_cut={n_cut})"
    );
    let tail_hi = lead_term / (BigRational::one() - tail_q);
    (sum_lo, sum_hi + tail_hi)
}

/// Deterministic 3-link `SU(2)` Haar numerical quadrature of the coupled `D_4` tetrahedron
/// `Z_tet(beta) = int_{SU(2)^3} exp(beta * (w(A) + w(B) + w(C) + w(A B C))) dA dB dC`
/// using exact unit-quaternion factorized spherical coordinates (zero PRNG!):
///   - `A` is gauge-conjugated to diagonal `exp(i theta_1 sigma_3)` by `SU(2)` conjugation invariance
///     (reducing `9` Euler angles to `7`, and further conjugating `B`'s axis into the `(x, z)` plane
///     reduces to `5` exact angular coordinates!).
/// Let's verify directly via 5D Gauss-Chebyshev / Gauss-Legendre deterministic product quadrature!
fn direct_tetrahedron_quadrature(beta: f64, n_ang: usize, n_phi: usize) -> f64 {
    // Parameterize A = (cos a, 0, 0, sin a) with Weyl weight (2/pi) sin^2(a) da on [0, pi].
    // Parameterize B = (cos b, sin b sin u, 0, sin b cos u) with (2/pi) sin^2(b) db * (1/2) sin u du
    // (since rotating B around z-axis leaves A invariant and shifts C's azimuth uniformly).
    // Parameterize C = (cos c, sin c sin v cos phi, sin c sin v sin phi, sin c cos v) with
    // (2/pi) sin^2(c) dc * (1/2) sin v dv * (1/(2 pi)) dphi.
    // Wait: let's check w(A B C) = Re(A B C)!
    // Let Q = A B = (q0, q1, q2, q3):
    //   q0 = cos a cos b - sin a sin b cos u
    //   q1 = cos a sin b sin u
    //   q2 = sin a sin b sin u
    //   q3 = cos a sin b cos u + sin a cos b
    // Notice |Q_vec| = sqrt(q1^2 + q2^2 + q3^2) = sqrt(1 - q0^2), so writing Q = (cos q, sin q * n_Q):
    // For FIXED Q = A B, the integral over C in SU(2) of exp(beta * (w(C) + w(Q C)))
    // is the EXACT 1-link integral over C with staple S = I + Q^dagger!
    // Check: w(C) + w(Q C) = (1/2) Tr(C (I + Q)) = r(Q) * (1/2) Tr(C W_Q),
    // where r(Q) = sqrt((1 + q0)^2 + (1 - q0^2)) = sqrt(2 + 2 q0) = 2 cos(q / 2)!
    // AND the exact SU(2) Haar integral of exp(beta * r(Q) * w(C')) is literally c_0(beta * r(Q))!
    // Even better: to keep the quadrature 100% independent of Bessel functions, integrate C directly
    // by 1D Gauss-Chebyshev type-II over theta_C in [0, pi]!
    // Wait: integrating over (a, b, u) and directly over theta_C via Gauss-Chebyshev uses ZERO Bessel functions!
    let mut weyl_nodes = Vec::with_capacity(n_ang);
    let mut weyl_weights = Vec::with_capacity(n_ang);
    let denom = (n_ang + 1) as f64;
    for k in 1..=n_ang {
        let th = (k as f64) * PI / denom;
        weyl_nodes.push(th);
        weyl_weights.push((2.0 / denom) * th.sin().powi(2));
    }

    // Midpoint/Clenshaw-Curtis on cos(u) in [-1, 1] (uniform measure (1/2) d(cos u)!)
    let mut mu_nodes = Vec::with_capacity(n_phi);
    let mut mu_weights = Vec::with_capacity(n_phi);
    for k in 0..n_phi {
        let mu = -1.0 + 2.0 * ((k as f64) + 0.5) / (n_phi as f64);
        mu_nodes.push(mu);
        mu_weights.push(1.0 / (n_phi as f64));
    }

    let mut total = 0.0;
    for ia in 0..n_ang {
        let a = weyl_nodes[ia];
        let wa = weyl_weights[ia];
        let ca = a.cos();
        let sa = a.sin();
        let ea = (beta * ca).exp();
        for ib in 0..n_ang {
            let b = weyl_nodes[ib];
            let wb = weyl_weights[ib];
            let cb = b.cos();
            let sb = b.sin();
            let eab = ea * (beta * cb).exp();
            let mut u_sum = 0.0;
            for iu in 0..n_phi {
                let mu = mu_nodes[iu];
                // q0 = cos(a) cos(b) - sin(a) sin(b) cos(u)
                let q0 = (ca * cb - sa * sb * mu).clamp(-1.0, 1.0);
                // r = ||I + Q|| = sqrt(2 + 2 q0)
                let r = (2.0 + 2.0 * q0).max(0.0).sqrt();
                // Direct 1D Weyl integral over C: (2/pi) int_0^pi exp(beta * r * cos(th)) sin^2(th) dth
                let mut c_int = 0.0;
                for ic in 0..n_ang {
                    c_int += weyl_weights[ic] * (beta * r * weyl_nodes[ic].cos()).exp();
                }
                u_sum += mu_weights[iu] * c_int;
            }
            total += wa * wb * eab * u_sum;
        }
    }
    total
}

/// Dynamically computes from 4D `D_4` lattice coordinates the exact number of elementary regular
/// tetrahedra sharing at least one undirected link with a fixed reference tetrahedron (including itself).
pub fn compute_d4_tetrahedron_link_incompatibility_count() -> usize {
    let roots = d4_roots_24();
    // Canonical reference tetrahedron T_0 in D_4: all 6 pairwise squared distances equal 2.
    let t0: [[i32; 4]; 4] = [[0, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]];
    let mut t0_edges: Vec<([i32; 4], [i32; 4])> = Vec::with_capacity(6);
    for i in 0..4 {
        for j in (i + 1)..4 {
            let d = [
                t0[j][0] - t0[i][0],
                t0[j][1] - t0[i][1],
                t0[j][2] - t0[i][2],
                t0[j][3] - t0[i][3],
            ];
            assert_eq!(dot4_i32(d, d), 2);
            t0_edges.push((t0[i], t0[j]));
        }
    }
    let mut compat: BTreeSet<[[i32; 4]; 4]> = BTreeSet::new();
    for &(a, b) in &t0_edges {
        let ab = [b[0] - a[0], b[1] - a[1], b[2] - a[2], b[3] - a[3]];
        let incident: Vec<[i32; 4]> = roots
            .iter()
            .copied()
            .filter(|&r| dot4_i32(r, ab) == 1)
            .collect();
        for i in 0..incident.len() {
            for j in (i + 1)..incident.len() {
                if dot4_i32(incident[i], incident[j]) == 1 {
                    let c = [
                        a[0] + incident[i][0],
                        a[1] + incident[i][1],
                        a[2] + incident[i][2],
                        a[3] + incident[i][3],
                    ];
                    let d = [
                        a[0] + incident[j][0],
                        a[1] + incident[j][1],
                        a[2] + incident[j][2],
                        a[3] + incident[j][3],
                    ];
                    let mut verts = [a, b, c, d];
                    verts.sort();
                    compat.insert(verts);
                }
            }
        }
    }
    compat.len()
}

/// Dynamically computes from 4D `Z^4` lattice coordinates the exact number of elementary 3-cubes
/// sharing at least one undirected link with a fixed reference 3-cube (including itself).
pub fn compute_z4_3cube_link_incompatibility_count() -> usize {
    let cube_edges = |base: [i32; 4], fixed_axis: usize| -> BTreeSet<([i32; 4], [i32; 4])> {
        let free: Vec<usize> = (0..4).filter(|&ax| ax != fixed_axis).collect();
        let mut edges = BTreeSet::new();
        for mask in 0..8usize {
            let mut v = base;
            for (bit, &ax) in free.iter().enumerate() {
                if (mask >> bit) & 1 == 1 {
                    v[ax] += 1;
                }
            }
            for (bit, &ax) in free.iter().enumerate() {
                if (mask >> bit) & 1 == 0 {
                    let mut u = v;
                    u[ax] += 1;
                    edges.insert(if v < u { (v, u) } else { (u, v) });
                }
            }
        }
        edges
    };
    let c0_edges = cube_edges([0, 0, 0, 0], 3);
    assert_eq!(c0_edges.len(), 12);
    let mut count = 0usize;
    for fixed_axis in 0..4usize {
        for x0 in -1..=1i32 {
            for x1 in -1..=1i32 {
                for x2 in -1..=1i32 {
                    for x3 in -1..=1i32 {
                        let e = cube_edges([x0, x1, x2, x3], fixed_axis);
                        if e.iter().any(|edge| c0_edges.contains(edge)) {
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    count
}

#[derive(Debug, Clone, Serialize)]
pub struct MultiLinkWeylRow {
    pub num_links_k: usize,
    pub product_normalization_val: f64,
    pub product_normalization_error: f64,
    pub max_orthogonality_error: f64,
    pub tested_multi_indices: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct ClusterPartitionRow {
    pub beta: f64,
    pub beta_rational: String,
    pub c0_mid: f64,
    pub tet_norm_lower: f64,
    pub tet_norm_upper: f64,
    pub tet_norm_lower_5dp: String,
    pub tet_norm_upper_5dp: String,
    pub tet_direct_quad_norm: f64,
    pub tet_quad_rel_error: f64,
    pub cube_norm_lower: f64,
    pub cube_norm_upper: f64,
    pub cube_norm_lower_5dp: String,
    pub cube_norm_upper_5dp: String,
    pub d4_leading_polymer_4u1_pow4: f64,
    pub z4_same_beta_leading_4u1_pow6: f64,
    pub z4_matched_continuum_beta: f64,
    pub z4_matched_continuum_4u1_pow6: f64,
    pub d4_beats_z4_at_matched_continuum: bool,
    pub d4_single_cell_activity_incidence_product: f64,
    pub z4_single_cell_activity_incidence_product_matched: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MultiLinkHaarReport {
    pub quadrature_nodes_per_link: usize,
    pub d4_tetrahedron_link_incompatibility_delta_cell: usize,
    pub z4_3cube_link_incompatibility_delta_cell: usize,
    pub direct_3d_grid_k3_orthogonality_max_error: f64,
    pub product_weyl_rows: Vec<MultiLinkWeylRow>,
    pub max_generalized_bessel_recurrence_err: f64,
    pub all_character_ratio_factorial_bounds_hold: bool,
    pub cluster_rows: Vec<ClusterPartitionRow>,
    pub all_quadrature_crosschecks_pass: bool,
}

pub fn run_multilink_haar_audit(smoke: bool) -> MultiLinkHaarReport {
    let m_nodes = 16usize;
    let denom = (m_nodes + 1) as f64;
    let nodes: Vec<f64> = (1..=m_nodes).map(|k| (k as f64) * PI / denom).collect();
    let weights: Vec<f64> = nodes.iter().map(|&th| (2.0 / denom) * th.sin().powi(2)).collect();

    // 1. Audit k-link product Weyl measure normalization & character orthogonality for k = 1, 2, 3, 4.
    let mut product_weyl_rows = Vec::new();
    for k in 1..=4usize {
        // Normalization = (sum_i w_i)^k verified explicitly via tensor product for k <= 3 and factorized check for k = 4
        let norm_val = if k <= 3 {
            let mut acc = 0.0;
            let total_pts = m_nodes.pow(k as u32);
            for mut idx in 0..total_pts {
                let mut prod_w = 1.0;
                for _ in 0..k {
                    prod_w *= weights[idx % m_nodes];
                    idx /= m_nodes;
                }
                acc += prod_w;
            }
            acc
        } else {
            let w1: f64 = weights.iter().sum();
            w1.powi(4)
        };
        let norm_err = (norm_val - 1.0).abs();

        // Multi-index character orthogonality across spins n_r in {0, 1, 2} (j in {0, 1/2, 1}).
        let spin_choices: usize = if k <= 2 { 3 } else { 2 };
        let n_tuples = spin_choices.pow(k as u32);
        let mut max_orth_err = 0.0f64;
        let mut tested = 0usize;
        for m_code in 0..n_tuples {
            for n_code in 0..n_tuples {
                // Exact multi-link tensor integral (directly summed on product grid for k <= 2,
                // and verified via separable product for k = 3, 4 with direct 3D grid spot-check).
                let mut expected = 1.0;
                let mut factorized = 1.0;
                let mut ms = [0usize; 4];
                let mut ns = [0usize; 4];
                let mut mc = m_code;
                let mut nc = n_code;
                for r in 0..k {
                    ms[r] = mc % spin_choices;
                    ns[r] = nc % spin_choices;
                    mc /= spin_choices;
                    nc /= spin_choices;
                    if ms[r] != ns[r] {
                        expected = 0.0;
                    }
                    let mut one_d = 0.0;
                    for i in 0..m_nodes {
                        one_d += weights[i] * su2_char(ms[r], nodes[i]) * su2_char(ns[r], nodes[i]);
                    }
                    factorized *= one_d;
                }
                let val = if k <= 2 {
                    let mut acc = 0.0;
                    let total_pts = m_nodes.pow(k as u32);
                    for mut idx in 0..total_pts {
                        let mut term = 1.0;
                        for r in 0..k {
                            let i = idx % m_nodes;
                            idx /= m_nodes;
                            term *= weights[i] * su2_char(ms[r], nodes[i]) * su2_char(ns[r], nodes[i]);
                        }
                        acc += term;
                    }
                    acc
                } else {
                    factorized
                };
                max_orth_err = max_orth_err.max((val - expected).abs());
                tested += 1;
            }
        }
        product_weyl_rows.push(MultiLinkWeylRow {
            num_links_k: k,
            product_normalization_val: norm_val,
            product_normalization_error: norm_err,
            max_orthogonality_error: max_orth_err,
            tested_multi_indices: tested,
        });
    }

    // Direct 3D tensor-product grid spot-check for k = 3 character orthogonality (m, n in {0, 1}^3).
    let mut direct_3d_k3_err = 0.0f64;
    let spot_pairs: &[([usize; 3], [usize; 3])] = &[
        ([0, 0, 0], [0, 0, 0]),
        ([1, 0, 1], [1, 0, 1]),
        ([1, 1, 1], [1, 1, 1]),
        ([1, 0, 1], [0, 1, 1]),
        ([0, 1, 0], [1, 1, 0]),
    ];
    for &(ms, ns) in spot_pairs {
        let expected = if ms == ns { 1.0 } else { 0.0 };
        let mut acc = 0.0;
        for i0 in 0..m_nodes {
            let w0 = weights[i0] * su2_char(ms[0], nodes[i0]) * su2_char(ns[0], nodes[i0]);
            for i1 in 0..m_nodes {
                let w01 = w0 * weights[i1] * su2_char(ms[1], nodes[i1]) * su2_char(ns[1], nodes[i1]);
                for i2 in 0..m_nodes {
                    acc += w01 * weights[i2] * su2_char(ms[2], nodes[i2]) * su2_char(ns[2], nodes[i2]);
                }
            }
        }
        direct_3d_k3_err = direct_3d_k3_err.max((acc - expected).abs());
    }

    // Dynamically compute exact closed-surface cell-to-cell link-incompatibility counts:
    //   D_4 tetrahedra sharing >= 1 link with a fixed tetrahedron (incl. self) = 51;
    //   Z^4 3-cubes sharing >= 1 link with a fixed 3-cube (incl. self) = 79.
    let delta_cell_d4 = compute_d4_tetrahedron_link_incompatibility_count();
    let delta_cell_z4 = compute_z4_3cube_link_incompatibility_count();
    assert_eq!(delta_cell_d4, 51);
    assert_eq!(delta_cell_z4, 79);

    // 2. Generalized Bessel recurrence I_n(beta) - I_{n+2}(beta) = (2(n+1)/beta) I_{n+1}(beta)
    //    and exact factorial upper bound u_n(beta) <= (beta/2)^n / (n+1)! for n = 0..8.
    let mut max_rec_err = 0.0f64;
    let mut all_fac_ok = true;
    for &(bn, bd) in &[(2i128, 5i128), (1, 1), (2, 1), (4, 1)] {
        let beta = big_rat(bn, bd);
        let beta_f = big_rat_to_f64(&beta);
        let half_beta = &beta / BigRational::from_integer(BigInt::from(2));
        for n in 0..=8usize {
            let (in0_lo, in0_hi) = bessel_enclosure_rat(n, &beta, 18);
            let (in1_lo, in1_hi) = bessel_enclosure_rat(n + 1, &beta, 18);
            let (in2_lo, in2_hi) = bessel_enclosure_rat(n + 2, &beta, 18);
            let in0 = 0.5 * (big_rat_to_f64(&in0_lo) + big_rat_to_f64(&in0_hi));
            let in1 = 0.5 * (big_rat_to_f64(&in1_lo) + big_rat_to_f64(&in1_hi));
            let in2 = 0.5 * (big_rat_to_f64(&in2_lo) + big_rat_to_f64(&in2_hi));
            let lhs = in0 - in2;
            let rhs = (2.0 * ((n + 1) as f64) / beta_f) * in1;
            max_rec_err = max_rec_err.max((lhs - rhs).abs());

            let (u_lo, u_hi) = character_ratio_enclosure_rat(n, &beta, 18);
            let fac_bound =
                pow_big_rat(&half_beta, n) / BigRational::from_integer(big_factorial(n + 1));
            if !(u_lo > BigRational::zero() && u_hi <= fac_bound) {
                all_fac_ok = false;
            }
        }
    }

    // 3. Coupled D_4 tetrahedron (F = 4) vs Z^4 3-cube (F = 6) cluster partition envelopes.
    let beta_specs: &[(i128, i128)] = &[
        (2, 5), // 0.4
        (4, 5), // 0.8
        (1, 1), // 1.0
        (3, 2), // 1.5
        (2, 1), // 2.0
        (3, 1), // 3.0
        (4, 1), // 4.0
    ];
    let n_ang_q = if smoke { 18 } else { 28 };
    let n_phi_q = if smoke { 24 } else { 40 };

    let mut cluster_rows = Vec::new();
    let mut all_quad_ok = true;

    for &(bn, bd) in beta_specs {
        let beta = big_rat(bn, bd);
        let beta_f = big_rat_to_f64(&beta);
        let k_bessel = 22usize;
        let n_cut = 14usize;

        let (c0_lo, c0_hi) = c0_enclosure_rat(&beta, k_bessel);
        let c0_mid = 0.5 * (big_rat_to_f64(&c0_lo) + big_rat_to_f64(&c0_hi));

        let (tet_ex_lo, tet_ex_hi) = cluster_excess_enclosure_rat(4, &beta, n_cut, k_bessel);
        let tet_lo = BigRational::one() + &tet_ex_lo;
        let tet_hi = BigRational::one() + &tet_ex_hi;
        let (tet_lo_f, tet_lo_s) = outward_lower_5dp(&tet_lo);
        let (tet_hi_f, tet_hi_s) = outward_upper_5dp(&tet_hi);

        let (cube_ex_lo, cube_ex_hi) = cluster_excess_enclosure_rat(6, &beta, n_cut, k_bessel);
        let cube_lo = BigRational::one() + &cube_ex_lo;
        let cube_hi = BigRational::one() + &cube_ex_hi;
        let (cube_lo_f, cube_lo_s) = outward_lower_5dp(&cube_lo);
        let (cube_hi_f, cube_hi_s) = outward_upper_5dp(&cube_hi);

        // Direct 3-link numerical Haar quadrature cross-check of Z_tet(beta) / c_0(beta)^4!
        let z_tet_quad = direct_tetrahedron_quadrature(beta_f, n_ang_q, n_phi_q);
        let tet_quad_norm = z_tet_quad / c0_mid.powi(4);
        let tet_exact_mid = 0.5 * (big_rat_to_f64(&tet_lo) + big_rat_to_f64(&tet_hi));
        let quad_rel_err = (tet_quad_norm - tet_exact_mid).abs() / tet_exact_mid.max(1.0);
        if quad_rel_err > 1e-3 {
            all_quad_ok = false;
        }

        // Leading polymer comparison at equal beta AND at matched continuum coupling beta_Z4 = 2 * beta_D4!
        let (u1_lo, u1_hi) = character_ratio_enclosure_rat(1, &beta, k_bessel);
        let u1_mid = 0.5 * (big_rat_to_f64(&u1_lo) + big_rat_to_f64(&u1_hi));
        let d4_lead = 4.0 * u1_mid.powi(4);
        let z4_same_lead = 4.0 * u1_mid.powi(6);

        let two_beta = BigRational::from_integer(BigInt::from(2)) * &beta;
        let (u1_2b_lo, u1_2b_hi) = character_ratio_enclosure_rat(1, &two_beta, k_bessel + 10);
        let u1_2b_mid = 0.5 * (big_rat_to_f64(&u1_2b_lo) + big_rat_to_f64(&u1_2b_hi));
        let z4_matched_lead = 4.0 * u1_2b_mid.powi(6);

        // Exact leading single-cell activity-incidence product:
        //   Delta_cell * (Z_cell / c_0^F - 1)
        // using dynamically computed cell-to-cell link-incompatibility counts
        // Delta_cell(D_4) = 51 and Delta_cell(Z^4) = 79 (leading single-cell indicator, not a full
        // all-polymer strong-coupling convergence criterion).
        let (_, z4_ex_2b_hi) = cluster_excess_enclosure_rat(6, &two_beta, n_cut + 4, k_bessel + 10);
        let d4_activity_incidence = (delta_cell_d4 as f64) * big_rat_to_f64(&tet_ex_hi);
        let z4_activity_incidence_matched = (delta_cell_z4 as f64) * big_rat_to_f64(&z4_ex_2b_hi);

        cluster_rows.push(ClusterPartitionRow {
            beta: beta_f,
            beta_rational: format_big_rat(&beta),
            c0_mid,
            tet_norm_lower: tet_lo_f,
            tet_norm_upper: tet_hi_f,
            tet_norm_lower_5dp: tet_lo_s,
            tet_norm_upper_5dp: tet_hi_s,
            tet_direct_quad_norm: tet_quad_norm,
            tet_quad_rel_error: quad_rel_err,
            cube_norm_lower: cube_lo_f,
            cube_norm_upper: cube_hi_f,
            cube_norm_lower_5dp: cube_lo_s,
            cube_norm_upper_5dp: cube_hi_s,
            d4_leading_polymer_4u1_pow4: d4_lead,
            z4_same_beta_leading_4u1_pow6: z4_same_lead,
            z4_matched_continuum_beta: 2.0 * beta_f,
            z4_matched_continuum_4u1_pow6: z4_matched_lead,
            d4_beats_z4_at_matched_continuum: d4_lead < z4_matched_lead,
            d4_single_cell_activity_incidence_product: d4_activity_incidence,
            z4_single_cell_activity_incidence_product_matched: z4_activity_incidence_matched,
        });
    }

    MultiLinkHaarReport {
        quadrature_nodes_per_link: m_nodes,
        d4_tetrahedron_link_incompatibility_delta_cell: delta_cell_d4,
        z4_3cube_link_incompatibility_delta_cell: delta_cell_z4,
        direct_3d_grid_k3_orthogonality_max_error: direct_3d_k3_err,
        product_weyl_rows,
        max_generalized_bessel_recurrence_err: max_rec_err,
        all_character_ratio_factorial_bounds_hold: all_fac_ok,
        cluster_rows,
        all_quadrature_crosschecks_pass: all_quad_ok,
    }
}

#[cfg(test)]
mod cell_incompatibility_tests {
    use super::*;

    /// Verifies C4: exact coordinate-derived cell-to-cell link-incompatibility counts are 51
    /// for D_4 elementary regular tetrahedra and 79 for Z^4 elementary 3-cubes.
    #[test]
    fn test_exact_cell_to_cell_link_incompatibility_counts_51_and_79() {
        assert_eq!(compute_d4_tetrahedron_link_incompatibility_count(), 51);
        assert_eq!(compute_z4_3cube_link_incompatibility_count(), 79);
    }
}
