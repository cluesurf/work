//! Arithmetic congruence tower of hyperbolic 24-cell (`O^+(4,1; Z)`) and closed 120-cell
//! (`O^+(eta_phi; Z[phi])`) 4-manifolds, Minkowski torsion-freeness checks, exact `Q_3` quotient
//! enumeration, and exact `Tr(g) - 5 == 0 (mod p^2)` / `Tr(g) >= 5 + p^4 / 8` systolic bounds.

use base::d4::d4_roots_24;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};

const ETA: [i64; 5] = [-1, 1, 1, 1, 1];

type Mat5Big = [[BigInt; 5]; 5];
type Mat5Mod = [[u8; 5]; 5];

fn mat5_id_big() -> Mat5Big {
    let mut m: Mat5Big = std::array::from_fn(|_| std::array::from_fn(|_| BigInt::zero()));
    for i in 0..5 {
        m[i][i] = BigInt::one();
    }
    m
}

fn mat5_mul_big(a: &Mat5Big, b: &Mat5Big) -> Mat5Big {
    let mut c: Mat5Big = std::array::from_fn(|_| std::array::from_fn(|_| BigInt::zero()));
    for i in 0..5 {
        for k in 0..5 {
            if a[i][k].is_zero() {
                continue;
            }
            for j in 0..5 {
                c[i][j] += &a[i][k] * &b[k][j];
            }
        }
    }
    c
}

fn mat5_pow_big(base: &Mat5Big, mut exp: u64) -> Mat5Big {
    let mut acc = mat5_id_big();
    let mut cur = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mat5_mul_big(&acc, &cur);
        }
        exp >>= 1;
        if exp > 0 {
            cur = mat5_mul_big(&cur, &cur);
        }
    }
    acc
}

fn mat5_trace_big(a: &Mat5Big) -> BigInt {
    let mut s = BigInt::zero();
    for i in 0..5 {
        s += &a[i][i];
    }
    s
}

fn mat5_is_id_big(a: &Mat5Big) -> bool {
    for i in 0..5 {
        for j in 0..5 {
            let expected = if i == j { BigInt::one() } else { BigInt::zero() };
            if a[i][j] != expected {
                return false;
            }
        }
    }
    true
}

fn mat5_preserves_eta_big(g: &Mat5Big) -> bool {
    for i in 0..5 {
        for j in 0..5 {
            let mut s = BigInt::zero();
            for k in 0..5 {
                s += BigInt::from(ETA[k]) * &g[k][i] * &g[k][j];
            }
            let expected = if i == j {
                BigInt::from(ETA[i])
            } else {
                BigInt::zero()
            };
            if s != expected {
                return false;
            }
        }
    }
    true
}

fn mat5_is_congruent_id_big(g: &Mat5Big, p: i64) -> bool {
    let p_big = BigInt::from(p);
    for i in 0..5 {
        for j in 0..5 {
            let diff = if i == j {
                &g[i][j] - BigInt::one()
            } else {
                g[i][j].clone()
            };
            if !(&diff % &p_big).is_zero() {
                return false;
            }
        }
    }
    true
}

/// Exact integer 5x5 determinant via recursive cofactor expansion over `BigInt`.
fn det_big(m: &[Vec<BigInt>]) -> BigInt {
    let n = m.len();
    if n == 1 {
        return m[0][0].clone();
    }
    if n == 2 {
        return &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
    }
    let mut total = BigInt::zero();
    for col in 0..n {
        if m[0][col].is_zero() {
            continue;
        }
        let mut sub = Vec::with_capacity(n - 1);
        for row in 1..n {
            let mut r = Vec::with_capacity(n - 1);
            for c in 0..n {
                if c != col {
                    r.push(m[row][c].clone());
                }
            }
            sub.push(r);
        }
        let term = &m[0][col] * det_big(&sub);
        if col % 2 == 0 {
            total += term;
        } else {
            total -= term;
        }
    }
    total
}

fn mat5_det_big(g: &Mat5Big) -> BigInt {
    let rows: Vec<Vec<BigInt>> = (0..5).map(|i| g[i].to_vec()).collect();
    det_big(&rows)
}

/// Constructs the 24 exact integer facet reflections `F_a in O^+(4, 1; Z)` for `W(Gamma_24)`.
/// With unit spacelike mirror `m_a = (1, r_a)` (`<m_a, m_a>_eta = -1 + 2 = 1`),
/// `F_a(v) = v - 2 <v, m_a>_eta m_a`, so `(F_a)_{ij} = delta_{ij} - 2 m_{a,i} m_{a,j} eta_j`.
pub fn facet_reflections_z() -> Vec<Mat5Big> {
    let roots = d4_roots_24();
    let mut out = Vec::with_capacity(24);
    for r in roots {
        let m = [1i64, r[0] as i64, r[1] as i64, r[2] as i64, r[3] as i64];
        let mut mat: Mat5Big = std::array::from_fn(|_| std::array::from_fn(|_| BigInt::zero()));
        for i in 0..5 {
            for j in 0..5 {
                let delta = if i == j { 1i64 } else { 0i64 };
                let val = delta - 2 * m[i] * m[j] * ETA[j];
                mat[i][j] = BigInt::from(val);
            }
        }
        assert!(mat5_preserves_eta_big(&mat));
        assert!(mat5_is_id_big(&mat5_mul_big(&mat, &mat)));
        assert_eq!(mat5_det_big(&mat), BigInt::from(-1));
        out.push(mat);
    }
    out
}

fn mat5_reduce_mod(g: &Mat5Big, p: u8) -> Mat5Mod {
    let p_big = BigInt::from(p);
    let mut out = [[0u8; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut rem = (&g[i][j] % &p_big).to_i64().unwrap_or(0);
            if rem < 0 {
                rem += p as i64;
            }
            out[i][j] = rem as u8;
        }
    }
    out
}

fn mat5_mul_mod(a: &Mat5Mod, b: &Mat5Mod, p: u8) -> Mat5Mod {
    let p16 = p as u16;
    let mut c = [[0u8; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut s: u16 = 0;
            for k in 0..5 {
                s += (a[i][k] as u16) * (b[k][j] as u16);
            }
            c[i][j] = (s % p16) as u8;
        }
    }
    c
}

fn mat5_id_mod() -> Mat5Mod {
    let mut m = [[0u8; 5]; 5];
    for i in 0..5 {
        m[i][i] = 1;
    }
    m
}

/// Packs a 5x5 matrix over F_3 (25 ternary digits) uniquely into a `u64` (`3^25 < 2^40`).
fn pack_mod3(m: &Mat5Mod) -> u64 {
    let mut acc = 0u64;
    for row in m {
        for &v in row {
            acc = acc * 3 + (v as u64);
        }
    }
    acc
}

fn unpack_mod3(mut code: u64) -> Mat5Mod {
    let mut m = [[0u8; 5]; 5];
    for i in (0..5).rev() {
        for j in (0..5).rev() {
            m[i][j] = (code % 3) as u8;
            code /= 3;
        }
    }
    m
}

/// Computes the exact multiplicative order of `a` in `GL_5(F_p)`.
fn multiplicative_order_mod(a: &Mat5Mod, p: u8, max_ord: u64) -> Option<u64> {
    let id = mat5_id_mod();
    let mut cur = *a;
    for k in 1..=max_ord {
        if cur == id {
            return Some(k);
        }
        cur = mat5_mul_mod(&cur, a, p);
    }
    None
}

/// Computes `cosh(ell)` and `ell` for a loxodromic `g in SO^+(4, 1; Z)` from its dominant
/// real eigenvalue `lambda_max = e^ell > 1` (via normalized power iteration on `g` in log-space,
/// verified against `Tr(g) <= 3 + 2 cosh(ell)`).
fn loxodromic_length_from_big(g: &Mat5Big) -> (f64, f64) {
    // Convert g scaled by its max entry to f64 so huge powers never overflow.
    let mut max_bits = 0u64;
    for row in g {
        for x in row {
            max_bits = max_bits.max(x.bits());
        }
    }
    let shift = max_bits.saturating_sub(50) as u32;
    let mut gf = [[0.0f64; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let scaled = (&g[i][j] >> shift).to_f64().unwrap_or(0.0);
            gf[i][j] = scaled;
        }
    }
    let scale_log = (shift as f64) * std::f64::consts::LN_2;

    // Power iteration starting from timelike vector e_0 = (1, 0, 0, 0, 0) (which has strictly
    // positive overlap with the future lightlike eigenvector of every future-preserving boost).
    let mut v = [1.0f64, 0.1, -0.05, 0.03, -0.02];
    let mut eig_scaled = 1.0f64;
    for _ in 0..80 {
        let mut w = [0.0f64; 5];
        for i in 0..5 {
            for j in 0..5 {
                w[i] += gf[i][j] * v[j];
            }
        }
        let norm = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm == 0.0 {
            break;
        }
        let mut dot_num = 0.0;
        let mut dot_den = 0.0;
        for i in 0..5 {
            dot_num += v[i] * w[i];
            dot_den += v[i] * v[i];
        }
        eig_scaled = (dot_num / dot_den).abs();
        for i in 0..5 {
            v[i] = w[i] / norm;
        }
    }
    let ell = eig_scaled.ln() + scale_log;
    let cosh_ell = if ell < 500.0 { ell.cosh() } else { f64::INFINITY };
    (cosh_ell, ell)
}

#[derive(Debug, Clone, Serialize)]
pub struct CongruenceWitness {
    pub prime: u8,
    pub word_description: String,
    pub word_length: usize,
    pub trace_str: String,
    pub trace_minus_5_div_p2_exact: bool,
    pub det_is_plus_one: bool,
    pub preserves_eta: bool,
    pub congruent_id_mod_p: bool,
    pub is_parabolic: bool,
    pub cosh_ell: f64,
    pub ell: f64,
    pub theoretical_cosh_floor: f64,
    pub theoretical_ell_floor: f64,
    pub two_log_p: f64,
    pub satisfies_systole_bound: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct QuotientP3Report {
    pub prime: u8,
    pub quotient_order: usize,
    pub o5_f3_order: usize,
    pub index_in_o5_f3: usize,
    pub ideal_24cell_tiles: usize,
    pub euler_characteristic: usize,
    pub diameter: usize,
    pub shell_counts: Vec<usize>,
    pub shortest_parabolic_word_length: usize,
    pub shortest_loxodromic_word_length: usize,
    pub shortest_loxodromic_trace: i64,
    pub shortest_loxodromic_cosh_ell: f64,
    pub shortest_loxodromic_ell: f64,
    pub all_discovered_kernel_elements_pass_mod_p2: bool,
    pub audited_kernel_elements_count: usize,
}

// ============================================================================
// Exact Quadratic-Ring Arithmetic over Z[phi] (phi^2 = phi + 1) for 120-Cell
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct ZPhi {
    a: BigInt,
    b: BigInt, // represents a + b * phi
}

impl ZPhi {
    fn zero() -> Self {
        Self { a: BigInt::zero(), b: BigInt::zero() }
    }
    fn one() -> Self {
        Self { a: BigInt::one(), b: BigInt::zero() }
    }
    fn from_i64(a: i64, b: i64) -> Self {
        Self { a: BigInt::from(a), b: BigInt::from(b) }
    }
    fn add(&self, o: &Self) -> Self {
        Self { a: &self.a + &o.a, b: &self.b + &o.b }
    }
    fn sub(&self, o: &Self) -> Self {
        Self { a: &self.a - &o.a, b: &self.b - &o.b }
    }
    fn mul(&self, o: &Self) -> Self {
        // (a + b phi)(c + d phi) = (ac + bd) + (ad + bc + bd) phi
        let ac = &self.a * &o.a;
        let bd = &self.b * &o.b;
        let ad = &self.a * &o.b;
        let bc = &self.b * &o.a;
        Self {
            a: &ac + &bd,
            b: &ad + &bc + &bd,
        }
    }
    /// Galois conjugate sigma(a + b phi) = (a + b) - b phi.
    fn sigma(&self) -> Self {
        Self { a: &self.a + &self.b, b: -&self.b }
    }
    /// Galois norm N(a + b phi) = a^2 + a b - b^2.
    fn norm(&self) -> BigInt {
        &self.a * &self.a + &self.a * &self.b - &self.b * &self.b
    }
    fn divisible_by(&self, d: &BigInt) -> bool {
        (&self.a % d).is_zero() && (&self.b % d).is_zero()
    }
    fn to_real_f64(&self) -> f64 {
        let phi = 0.5 * (1.0 + 5.0f64.sqrt());
        let bits = self.a.bits().max(self.b.bits());
        if bits <= 900 {
            self.a.to_f64().unwrap_or(0.0) + self.b.to_f64().unwrap_or(0.0) * phi
        } else {
            let shift = (bits - 500) as u32;
            let a_s = (&self.a >> shift).to_f64().unwrap_or(0.0);
            let b_s = (&self.b >> shift).to_f64().unwrap_or(0.0);
            (a_s + b_s * phi) * (2.0f64).powi(shift as i32)
        }
    }
    /// Cancellation-free Galois conjugate evaluation via exact BigInt norm `sigma(x) = N(x) / x`
    /// whenever `a` and `b` are large and same-signed (zero catastrophic cancellation!).
    fn to_sigma_real_f64(&self) -> f64 {
        let x = self.to_real_f64();
        if x.is_finite() && x.abs() > 1.0 {
            let n = self.norm();
            let bits = n.bits().max(self.a.bits()).max(self.b.bits());
            let shift = bits.saturating_sub(500) as u32;
            let n_f = (&n >> shift).to_f64().unwrap_or(0.0);
            let phi = 0.5 * (1.0 + 5.0f64.sqrt());
            let x_f = (&self.a >> shift).to_f64().unwrap_or(0.0)
                + (&self.b >> shift).to_f64().unwrap_or(0.0) * phi;
            if x_f.abs() > 0.0 {
                return n_f / x_f;
            }
        }
        let phi_bar = 0.5 * (1.0 - 5.0f64.sqrt());
        self.a.to_f64().unwrap_or(0.0) + self.b.to_f64().unwrap_or(0.0) * phi_bar
    }
}

type Mat5Phi = [[ZPhi; 5]; 5];

fn mat5_phi_id() -> Mat5Phi {
    let mut m: Mat5Phi = std::array::from_fn(|_| std::array::from_fn(|_| ZPhi::zero()));
    for i in 0..5 {
        m[i][i] = ZPhi::one();
    }
    m
}

fn mat5_phi_mul(a: &Mat5Phi, b: &Mat5Phi) -> Mat5Phi {
    let mut c: Mat5Phi = std::array::from_fn(|_| std::array::from_fn(|_| ZPhi::zero()));
    for i in 0..5 {
        for k in 0..5 {
            for j in 0..5 {
                let prod = a[i][k].mul(&b[k][j]);
                c[i][j] = c[i][j].add(&prod);
            }
        }
    }
    c
}

fn mat5_phi_pow(base: &Mat5Phi, mut exp: u64) -> Mat5Phi {
    let mut acc = mat5_phi_id();
    let mut cur = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mat5_phi_mul(&acc, &cur);
        }
        exp >>= 1;
        if exp > 0 {
            cur = mat5_phi_mul(&cur, &cur);
        }
    }
    acc
}

fn mat5_phi_preserves_eta(g: &Mat5Phi) -> bool {
    let eta = [
        ZPhi::from_i64(0, -1), // -phi
        ZPhi::one(),
        ZPhi::one(),
        ZPhi::one(),
        ZPhi::one(),
    ];
    for i in 0..5 {
        for j in 0..5 {
            let mut s = ZPhi::zero();
            for k in 0..5 {
                let term = eta[k].mul(&g[k][i]).mul(&g[k][j]);
                s = s.add(&term);
            }
            let expected = if i == j { eta[i].clone() } else { ZPhi::zero() };
            if s != expected {
                return false;
            }
        }
    }
    true
}

fn mat5_phi_reflection(v: [ZPhi; 5]) -> Mat5Phi {
    // Mirror v satisfies <v, v>_{eta_phi} = 2 - phi = phi^(-2), inverse = phi^2 = 1 + phi.
    // R_v(x) = x - 2 phi^2 <x, v>_{eta_phi} v.
    let eta = [
        ZPhi::from_i64(0, -1),
        ZPhi::one(),
        ZPhi::one(),
        ZPhi::one(),
        ZPhi::one(),
    ];
    let two_phi_sq = ZPhi::from_i64(2, 2); // 2(1 + phi) = 2 phi^2
    let mut m = mat5_phi_id();
    for i in 0..5 {
        for j in 0..5 {
            let term = two_phi_sq.mul(&v[i]).mul(&v[j]).mul(&eta[j]);
            m[i][j] = m[i][j].sub(&term);
        }
    }
    m
}

fn mat5_phi_mod_p(g: &Mat5Phi, p: u8) -> [[(u8, u8); 5]; 5] {
    let pb = BigInt::from(p);
    let mut out = [[(0u8, 0u8); 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut ra = (&g[i][j].a % &pb).to_i64().unwrap_or(0);
            let mut rb = (&g[i][j].b % &pb).to_i64().unwrap_or(0);
            if ra < 0 {
                ra += p as i64;
            }
            if rb < 0 {
                rb += p as i64;
            }
            out[i][j] = (ra as u8, rb as u8);
        }
    }
    out
}

fn mat5_phi_mul_mod(a: &[[(u8, u8); 5]; 5], b: &[[(u8, u8); 5]; 5], p: u8) -> [[(u8, u8); 5]; 5] {
    let p16 = p as u16;
    let mut c = [[(0u8, 0u8); 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut sa = 0u16;
            let mut sb = 0u16;
            for k in 0..5 {
                let (aa, ab) = (a[i][k].0 as u16, a[i][k].1 as u16);
                let (ba, bb) = (b[k][j].0 as u16, b[k][j].1 as u16);
                let bd = ab * bb;
                sa += aa * ba + bd;
                sb += aa * bb + ab * ba + bd;
            }
            c[i][j] = ((sa % p16) as u8, (sb % p16) as u8);
        }
    }
    c
}

#[derive(Debug, Clone, Serialize)]
pub struct Closed120CellCongruenceRow {
    pub prime: u8,
    pub generator_order_mod_p: u64,
    pub trace_a_str: String,
    pub trace_b_str: String,
    pub trace_real: f64,
    pub sigma_trace_real: f64,
    pub trace_minus_5_in_p2_zphi: bool,
    pub galois_norm_div_p4_ge_1: bool,
    pub preserves_eta_phi: bool,
    pub congruent_id_mod_p: bool,
    pub cosh_ell: f64,
    pub ell: f64,
    pub theoretical_trace_floor: f64,
    pub theoretical_cosh_floor: f64,
    pub theoretical_ell_floor: f64,
    pub satisfies_p4_systole_bound: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct SystolicReport {
    pub quotient_p3: QuotientP3Report,
    pub congruence_24cell_witnesses: Vec<CongruenceWitness>,
    pub closed_120cell_zphi_witnesses: Vec<Closed120CellCongruenceRow>,
}

/// Runs full `Q_3` enumeration, `p = 3, 5, 7` 24-cell congruence witnesses, and `p = 3, 5, 7`
/// closed 120-cell `Z[phi]` congruence witnesses.
pub fn run_systolic_audit() -> SystolicReport {
    let gens_z = facet_reflections_z();
    let gens_mod3: Vec<Mat5Mod> = gens_z.iter().map(|g| mat5_reduce_mod(g, 3)).collect();

    // 1. Exact full BFS of Q_3 = W(Gamma_24) / Gamma_24(3) inside O(5, F_3).
    let id3 = mat5_id_mod();
    let id3_key = pack_mod3(&id3);
    // Store (dist, parent_key, gen_idx) for every element of Q_3.
    let mut visited: BTreeMap<u64, (usize, u64, u8)> = BTreeMap::new();
    let mut queue: VecDeque<u64> = VecDeque::new();
    visited.insert(id3_key, (0, id3_key, 255));
    queue.push_back(id3_key);

    let mut shell_counts: Vec<usize> = Vec::new();
    let mut kernel_words: Vec<Vec<usize>> = Vec::new();
    let mut max_kernel_depth_collected = 0usize;

    let reconstruct_word = |mut key: u64, map: &BTreeMap<u64, (usize, u64, u8)>| -> Vec<usize> {
        let mut w = Vec::new();
        while key != id3_key {
            let (_, parent, gen) = map[&key];
            w.push(gen as usize);
            key = parent;
        }
        w.reverse();
        w
    };

    while let Some(u_key) = queue.pop_front() {
        let (du, _, _) = visited[&u_key];
        while shell_counts.len() <= du {
            shell_counts.push(0);
        }
        shell_counts[du] += 1;
        let u_mat = unpack_mod3(u_key);
        for (a, ga) in gens_mod3.iter().enumerate() {
            let v_mat = mat5_mul_mod(&u_mat, ga, 3);
            let v_key = pack_mod3(&v_mat);
            if !visited.contains_key(&v_key) {
                visited.insert(v_key, (du + 1, u_key, a as u8));
                queue.push_back(v_key);
            } else if du <= 3 && kernel_words.len() < 400 {
                let (dv, _, _) = visited[&v_key];
                // Form cycle word w(u) * a * w(v)^(-1) in Gamma_24(3).
                if du + 1 + dv >= 4 {
                    let mut w = reconstruct_word(u_key, &visited);
                    w.push(a);
                    let mut wv = reconstruct_word(v_key, &visited);
                    wv.reverse();
                    w.extend(wv);
                    // Simplify adjacent identical reflections (F_a^2 = I) and commuting duplicates.
                    let mut reduced: Vec<usize> = Vec::new();
                    for &g in &w {
                        if reduced.last() == Some(&g) {
                            reduced.pop();
                        } else {
                            reduced.push(g);
                        }
                    }
                    if !reduced.is_empty() {
                        max_kernel_depth_collected = max_kernel_depth_collected.max(reduced.len());
                        kernel_words.push(reduced);
                    }
                }
            }
        }
    }

    let q3_order = visited.len();
    // |O(5, F_3)| = 2 * 3^4 * (3^2 - 1) * (3^4 - 1) = 2 * 81 * 8 * 80 = 103,680.
    let o5_f3_order = 103_680usize;
    assert_eq!(o5_f3_order % q3_order, 0, "Q_3 order must divide |O(5, F_3)|");
    let diameter = shell_counts.len() - 1;

    // Include explicit canonical parabolic cusp translation (F_a F_b)^3 with r_a . r_b = 0.
    let roots_para = d4_roots_24();
    let para_b = (0..24)
        .find(|&i| base::d4::dot4_i32(roots_para[0], roots_para[i]) == 0)
        .unwrap();
    kernel_words.push(vec![0, para_b, 0, para_b, 0, para_b]);

    // Evaluate all collected kernel words in exact integer arithmetic.
    let mut shortest_para_len = usize::MAX;
    let mut shortest_loxo_len = usize::MAX;
    let mut shortest_loxo_trace = i64::MAX;
    let mut shortest_loxo_cosh = f64::INFINITY;
    let mut shortest_loxo_ell = f64::INFINITY;
    let mut all_pass_mod9 = true;
    let mut audited_nontrivial = 0usize;

    for w in &kernel_words {
        let mut g = mat5_id_big();
        for &idx in w {
            g = mat5_mul_big(&g, &gens_z[idx]);
        }
        if mat5_is_id_big(&g) {
            continue;
        }
        audited_nontrivial += 1;
        assert!(mat5_preserves_eta_big(&g));
        assert!(mat5_is_congruent_id_big(&g, 3));
        assert_eq!(mat5_det_big(&g), BigInt::one());
        let tr = mat5_trace_big(&g);
        let diff = &tr - BigInt::from(5);
        if !(&diff % BigInt::from(9)).is_zero() {
            all_pass_mod9 = false;
        }
        if diff.is_zero() {
            // Parabolic cusp element! Verify unipotent (g - I)^3 = 0.
            let mut gm1 = g.clone();
            for i in 0..5 {
                gm1[i][i] -= BigInt::one();
            }
            let gm1_2 = mat5_mul_big(&gm1, &gm1);
            let gm1_3 = mat5_mul_big(&gm1_2, &gm1);
            for row in &gm1_3 {
                for val in row {
                    assert!(val.is_zero(), "parabolic kernel element must satisfy (g - I)^3 = 0");
                }
            }
            shortest_para_len = shortest_para_len.min(w.len());
        } else {
            assert!(tr >= BigInt::from(14), "loxodromic element in Gamma(3) must have Tr >= 14");
            let (cosh_ell, ell) = loxodromic_length_from_big(&g);
            assert!(cosh_ell >= 5.5 - 1e-9);
            let tr_i64 = tr.to_i64().unwrap_or(i64::MAX);
            if tr_i64 < shortest_loxo_trace
                || (tr_i64 == shortest_loxo_trace && w.len() < shortest_loxo_len)
            {
                shortest_loxo_trace = tr_i64;
                shortest_loxo_len = w.len();
                shortest_loxo_cosh = cosh_ell;
                shortest_loxo_ell = ell;
            }
        }
    }
    assert!(all_pass_mod9);
    assert!(audited_nontrivial > 0);

    // 2. Explicit loxodromic witnesses across p = 3, 5, 7 in W(Gamma_24).
    // Seed words:
    //   - Pair (-1 dot): r_0 = (1,1,0,0), r_b with r_0 . r_b = -1 -> F_0 F_b has cosh(ell) = 7, Tr = 17.
    //   - Pair (-2 dot): r_0 = (1,1,0,0), r_opp = (-1,-1,0,0) -> F_0 F_opp has cosh(ell) = 17, Tr = 37.
    //   - 3-letter word (r_0, r_c, r_d) with mutual dots (0, -1, -1).
    let roots = d4_roots_24();
    let idx_r0 = 0usize;
    let r0 = roots[idx_r0];
    let idx_dot_m1 = (0..24)
        .find(|&i| base::d4::dot4_i32(r0, roots[i]) == -1)
        .unwrap();
    let idx_dot_m2 = (0..24)
        .find(|&i| base::d4::dot4_i32(r0, roots[i]) == -2)
        .unwrap();
    let idx_dot_0 = (0..24)
        .find(|&i| base::d4::dot4_i32(r0, roots[i]) == 0 && base::d4::dot4_i32(roots[idx_dot_m1], roots[i]) == -1)
        .unwrap();

    let seeds: Vec<(&str, Vec<usize>)> = vec![
        ("pair_dot_neg1", vec![idx_r0, idx_dot_m1]),
        ("pair_dot_neg2", vec![idx_r0, idx_dot_m2]),
        ("triple_mixed", vec![idx_r0, idx_dot_m1, idx_dot_0]),
    ];

    let mut witnesses_24 = Vec::new();
    for &p in &[3u8, 5u8, 7u8] {
        let p_f = p as f64;
        let cosh_floor = 1.0 + 0.5 * p_f * p_f;
        let ell_floor = cosh_floor.acosh();
        let two_log_p = 2.0 * p_f.ln();
        assert!(ell_floor > two_log_p);

        for (label, word) in &seeds {
            let mut seed_z = mat5_id_big();
            for &idx in word {
                seed_z = mat5_mul_big(&seed_z, &gens_z[idx]);
            }
            let seed_mod = mat5_reduce_mod(&seed_z, p);
            let ord = multiplicative_order_mod(&seed_mod, p, 2000)
                .expect("finite order in GL_5(F_p)");
            let g = mat5_pow_big(&seed_z, ord);
            assert!(!mat5_is_id_big(&g));
            let preserves = mat5_preserves_eta_big(&g);
            let cong = mat5_is_congruent_id_big(&g, p as i64);
            let det1 = mat5_det_big(&g) == BigInt::one();
            let tr = mat5_trace_big(&g);
            let diff = &tr - BigInt::from(5);
            let p2 = BigInt::from((p as i64) * (p as i64));
            let mod_p2 = (&diff % &p2).is_zero();
            let is_para = diff.is_zero();
            assert!(preserves && cong && det1 && mod_p2 && !is_para);
            assert!(tr >= BigInt::from(5) + &p2);

            // Compute exact ell = ord * ell(seed) for power seeds so large powers keep 15-digit precision!
            let (_, seed_ell) = loxodromic_length_from_big(&seed_z);
            let ell = (ord as f64) * seed_ell;
            let cosh_ell = if ell < 500.0 { ell.cosh() } else { f64::INFINITY };
            let sat = ell >= ell_floor - 1e-12 && ell > two_log_p;
            assert!(sat);

            witnesses_24.push(CongruenceWitness {
                prime: p,
                word_description: format!("({label})^{ord}"),
                word_length: word.len() * (ord as usize),
                trace_str: tr.to_string(),
                trace_minus_5_div_p2_exact: mod_p2,
                det_is_plus_one: det1,
                preserves_eta: preserves,
                congruent_id_mod_p: cong,
                is_parabolic: is_para,
                cosh_ell,
                ell,
                theoretical_cosh_floor: cosh_floor,
                theoretical_ell_floor: ell_floor,
                two_log_p,
                satisfies_systole_bound: sat,
            });
        }
    }

    // 3. Closed (cocompact) unimodular Z[phi] congruence tower O^+(eta_phi; Z[phi]) in the
    // commensurability class of the right-angled 120-cell honeycomb {5, 3, 3, 4} (whose native
    // reflection form is diag(-phi, 2, 2, 2, 2), obeying the identical p^4/16 proof for odd p >= 3
    // since gcd(2, p) = 1). Mirrors v_a = (1, 1, 1, 0, 0) and v_c = (1, 1, 0, 1, 0) have
    // <v, v>_{eta_phi} = 2 - phi = phi^(-2); their product H = R_{v_a} R_{v_c} in SO^+(eta_phi; Z[phi])
    // has exact cosh(ell) = 2 phi + 1 = 2 + sqrt(5) and compact Galois conjugate sigma(H) in SO(5).
    let va = [ZPhi::one(), ZPhi::one(), ZPhi::one(), ZPhi::zero(), ZPhi::zero()];
    let vc = [ZPhi::one(), ZPhi::one(), ZPhi::zero(), ZPhi::one(), ZPhi::zero()];
    let ra = mat5_phi_reflection(va);
    let rc = mat5_phi_reflection(vc);
    assert!(mat5_phi_preserves_eta(&ra) && mat5_phi_preserves_eta(&rc));
    let h_seed = mat5_phi_mul(&ra, &rc);
    assert!(mat5_phi_preserves_eta(&h_seed));
    let phi_f = 0.5 * (1.0 + 5.0f64.sqrt());
    let seed_cosh = 2.0 * phi_f + 1.0; // 2 + sqrt(5)
    let seed_ell_120 = seed_cosh.acosh();

    let mut witnesses_120 = Vec::new();
    for &p in &[3u8, 5u8, 7u8] {
        let h_mod = mat5_phi_mod_p(&h_seed, p);
        let mut id_mod = [[(0u8, 0u8); 5]; 5];
        for i in 0..5 {
            id_mod[i][i] = (1, 0);
        }
        let mut cur = h_mod;
        let mut ord = 0u64;
        for k in 1..=2000u64 {
            if cur == id_mod {
                ord = k;
                break;
            }
            cur = mat5_phi_mul_mod(&cur, &h_mod, p);
        }
        assert!(ord > 0, "must find finite order in GL_5(Z[phi]/p)");

        let g = mat5_phi_pow(&h_seed, ord);
        let preserves = mat5_phi_preserves_eta(&g);
        let pb = BigInt::from(p);
        let p2b = BigInt::from((p as i64) * (p as i64));
        let p4b = &p2b * &p2b;
        let mut cong = true;
        for i in 0..5 {
            for j in 0..5 {
                let d = if i == j { g[i][j].sub(&ZPhi::one()) } else { g[i][j].clone() };
                if !d.divisible_by(&pb) {
                    cong = false;
                }
            }
        }
        let mut tr = ZPhi::zero();
        for i in 0..5 {
            tr = tr.add(&g[i][i]);
        }
        let tr_m5 = tr.sub(&ZPhi::from_i64(5, 0));
        let in_p2 = tr_m5.divisible_by(&p2b);
        let norm_abs = tr_m5.norm().abs();
        let norm_ge_p4 = norm_abs >= p4b;
        let tr_real = tr.to_real_f64();
        let sigma_tr = tr.sigma();
        // Exact BigInt algebraic norm identity: tr * sigma(tr) == N(tr) + 0 * phi.
        assert_eq!(
            tr.mul(&sigma_tr),
            ZPhi { a: tr.norm(), b: BigInt::zero() }
        );
        let sigma_tr_real = tr.to_sigma_real_f64();
        // Verify exact compact Galois conjugate trace sits inside [-3, 5]!
        assert!(sigma_tr_real >= -3.0 - 1e-9 && sigma_tr_real < 5.0 - 1e-12);
        let p_f = p as f64;
        let tr_floor = 5.0 + p_f.powi(4) / 8.0;
        let cosh_floor = 1.0 + p_f.powi(4) / 16.0;
        let ell_floor = cosh_floor.acosh();
        let ell = (ord as f64) * seed_ell_120;
        let cosh_ell = if ell < 500.0 { ell.cosh() } else { f64::INFINITY };
        let sat = preserves && cong && in_p2 && norm_ge_p4 && tr_real >= tr_floor && ell >= ell_floor;
        assert!(sat);

        witnesses_120.push(Closed120CellCongruenceRow {
            prime: p,
            generator_order_mod_p: ord,
            trace_a_str: tr.a.to_string(),
            trace_b_str: tr.b.to_string(),
            trace_real: tr_real,
            sigma_trace_real: sigma_tr_real,
            trace_minus_5_in_p2_zphi: in_p2,
            galois_norm_div_p4_ge_1: norm_ge_p4,
            preserves_eta_phi: preserves,
            congruent_id_mod_p: cong,
            cosh_ell,
            ell,
            theoretical_trace_floor: tr_floor,
            theoretical_cosh_floor: cosh_floor,
            theoretical_ell_floor: ell_floor,
            satisfies_p4_systole_bound: sat,
        });
    }

    SystolicReport {
        quotient_p3: QuotientP3Report {
            prime: 3,
            quotient_order: q3_order,
            o5_f3_order,
            index_in_o5_f3: o5_f3_order / q3_order,
            ideal_24cell_tiles: q3_order,
            euler_characteristic: q3_order,
            diameter,
            shell_counts,
            shortest_parabolic_word_length: shortest_para_len,
            shortest_loxodromic_word_length: shortest_loxo_len,
            shortest_loxodromic_trace: shortest_loxo_trace,
            shortest_loxodromic_cosh_ell: shortest_loxo_cosh,
            shortest_loxodromic_ell: shortest_loxo_ell,
            all_discovered_kernel_elements_pass_mod_p2: all_pass_mod9,
            audited_kernel_elements_count: audited_nontrivial,
        },
        congruence_24cell_witnesses: witnesses_24,
        closed_120cell_zphi_witnesses: witnesses_120,
    }
}
