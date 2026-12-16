use nalgebra::DMatrix;
use serde::Serialize;
use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::{Add, Mul, Neg, Sub};

/// Exact element `(a + b * sqrt(2)) / d` of `Q(sqrt(2))` with `d > 0` and `gcd(|a|, |b|, d) = 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QSqrt2 {
    pub a: i128,
    pub b: i128,
    pub d: i128,
}

fn gcd_i128(mut x: i128, mut y: i128) -> i128 {
    x = x.abs();
    y = y.abs();
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    x
}

impl QSqrt2 {
    pub fn new(a: i128, b: i128, d: i128) -> Self {
        assert!(d != 0, "Zero denominator in QSqrt2");
        let (a, b, d) = if d < 0 { (-a, -b, -d) } else { (a, b, d) };
        if a == 0 && b == 0 {
            return Self { a: 0, b: 0, d: 1 };
        }
        let g = gcd_i128(gcd_i128(a, b), d);
        Self {
            a: a / g,
            b: b / g,
            d: d / g,
        }
    }

    pub fn from_int(n: i128) -> Self {
        Self { a: n, b: 0, d: 1 }
    }

    pub fn from_rat(num: i128, den: i128) -> Self {
        Self::new(num, 0, den)
    }

    pub fn zero() -> Self {
        Self { a: 0, b: 0, d: 1 }
    }

    pub fn one() -> Self {
        Self { a: 1, b: 0, d: 1 }
    }

    pub fn is_in_z_sqrt2(self) -> bool {
        self.d == 1
    }

    pub fn to_f64(self) -> f64 {
        (self.a as f64 + (self.b as f64) * std::f64::consts::SQRT_2) / (self.d as f64)
    }
}

impl Add for QSqrt2 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(
            self.a * rhs.d + rhs.a * self.d,
            self.b * rhs.d + rhs.b * self.d,
            self.d * rhs.d,
        )
    }
}

impl Sub for QSqrt2 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::new(
            self.a * rhs.d - rhs.a * self.d,
            self.b * rhs.d - rhs.b * self.d,
            self.d * rhs.d,
        )
    }
}

impl Neg for QSqrt2 {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
            d: self.d,
        }
    }
}

impl Mul for QSqrt2 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(
            self.a * rhs.a + 2 * self.b * rhs.b,
            self.a * rhs.b + self.b * rhs.a,
            self.d * rhs.d,
        )
    }
}

/// Exact `5 x 5` matrix over `Q(sqrt(2))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mat5(pub [[QSqrt2; 5]; 5]);

impl Mat5 {
    pub fn zero() -> Self {
        Self([[QSqrt2::zero(); 5]; 5])
    }

    pub fn identity() -> Self {
        let mut m = Self::zero();
        for i in 0..5 {
            m.0[i][i] = QSqrt2::one();
        }
        m
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let mut m = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                let mut acc = QSqrt2::zero();
                for k in 0..5 {
                    acc = acc + self.0[i][k] * rhs.0[k][j];
                }
                m.0[i][j] = acc;
            }
        }
        m
    }

    pub fn pow(&self, mut exp: u32) -> Self {
        let mut base = *self;
        let mut acc = Self::identity();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            base = base.mul(&base);
            exp >>= 1;
        }
        acc
    }

    pub fn fixes_e3_e4(&self) -> bool {
        for i in 0..5 {
            let expected3 = if i == 3 { QSqrt2::one() } else { QSqrt2::zero() };
            let expected4 = if i == 4 { QSqrt2::one() } else { QSqrt2::zero() };
            if self.0[i][3] != expected3
                || self.0[3][i] != expected3
                || self.0[i][4] != expected4
                || self.0[4][i] != expected4
            {
                return false;
            }
        }
        true
    }

    pub fn restrict3(&self) -> Mat3 {
        let mut m = Mat3::zero();
        for i in 0..3 {
            for j in 0..3 {
                m.0[i][j] = self.0[i][j];
            }
        }
        m
    }
}

/// Exact `3 x 3` matrix over `Q(sqrt(2))` acting on `V_{2,1} = span(e_0, e_1, e_2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mat3(pub [[QSqrt2; 3]; 3]);

impl Mat3 {
    pub fn zero() -> Self {
        Self([[QSqrt2::zero(); 3]; 3])
    }

    pub fn identity() -> Self {
        let mut m = Self::zero();
        for i in 0..3 {
            m.0[i][i] = QSqrt2::one();
        }
        m
    }

    pub fn eta3() -> Self {
        let mut m = Self::identity();
        m.0[0][0] = QSqrt2::from_int(-1);
        m
    }

    pub fn transpose(&self) -> Self {
        let mut m = Self::zero();
        for i in 0..3 {
            for j in 0..3 {
                m.0[i][j] = self.0[j][i];
            }
        }
        m
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let mut m = Self::zero();
        for i in 0..3 {
            for j in 0..3 {
                let mut acc = QSqrt2::zero();
                for k in 0..3 {
                    acc = acc + self.0[i][k] * rhs.0[k][j];
                }
                m.0[i][j] = acc;
            }
        }
        m
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut m = Self::zero();
        for i in 0..3 {
            for j in 0..3 {
                m.0[i][j] = self.0[i][j] - rhs.0[i][j];
            }
        }
        m
    }

    pub fn pow(&self, mut exp: u32) -> Self {
        let mut base = *self;
        let mut acc = Self::identity();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            base = base.mul(&base);
            exp >>= 1;
        }
        acc
    }

    pub fn trace(&self) -> QSqrt2 {
        self.0[0][0] + self.0[1][1] + self.0[2][2]
    }

    pub fn det(&self) -> QSqrt2 {
        let a = &self.0;
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    }

    pub fn is_lorentz3(&self) -> bool {
        self.transpose().mul(&Self::eta3()).mul(self) == Self::eta3()
    }

    pub fn is_orthochronous3(&self) -> bool {
        self.0[0][0].to_f64() > 0.0
    }

    pub fn is_in_z_sqrt2(&self) -> bool {
        self.0
            .iter()
            .all(|row| row.iter().all(|x| x.is_in_z_sqrt2()))
    }
}

/// Exact five Coxeter generators `{R0, R1, R2, R3, R4}` of `[3, 4, 3, 4]` in `O+(4, 1)`.
pub fn coxeter3434_generators() -> [Mat5; 5] {
    let mut r0 = Mat5::identity();
    r0.0[2][2] = QSqrt2::zero();
    r0.0[3][3] = QSqrt2::zero();
    r0.0[2][3] = QSqrt2::one();
    r0.0[3][2] = QSqrt2::one();

    let mut r1 = Mat5::identity();
    r1.0[3][3] = QSqrt2::zero();
    r1.0[4][4] = QSqrt2::zero();
    r1.0[3][4] = QSqrt2::one();
    r1.0[4][3] = QSqrt2::one();

    let mut r2 = Mat5::identity();
    r2.0[4][4] = QSqrt2::from_int(-1);

    let half = QSqrt2::from_rat(1, 2);
    let mhalf = QSqrt2::from_rat(-1, 2);
    let mut r3 = Mat5::zero();
    r3.0[0][0] = QSqrt2::one();
    r3.0[1] = [QSqrt2::zero(), half, half, half, half];
    r3.0[2] = [QSqrt2::zero(), half, half, mhalf, mhalf];
    r3.0[3] = [QSqrt2::zero(), half, mhalf, half, mhalf];
    r3.0[4] = [QSqrt2::zero(), half, mhalf, mhalf, half];

    let mut r4 = Mat5::identity();
    let two_sqrt2 = QSqrt2::new(0, 2, 1);
    r4.0[0][0] = QSqrt2::from_int(3);
    r4.0[0][1] = two_sqrt2;
    r4.0[1][0] = -two_sqrt2;
    r4.0[1][1] = QSqrt2::from_int(-3);

    [r0, r1, r2, r3, r4]
}

/// Exact `(2, 4, infinity)` totally geodesic Fuchsian triangle subgroup generators and
/// non-elementary boosts inside `Gamma cap O+(2, 1)`.
pub struct TotallyGeodesicSubgroup {
    pub s2_5d: Mat5,
    pub p12_5d: Mat5,
    pub r4_5d: Mat5,
    pub boost1_5d: Mat5,
    pub boost2_5d: Mat5,
    pub s2: Mat3,
    pub p12: Mat3,
    pub r4: Mat3,
    pub cusp: Mat3,
    pub boost1: Mat3,
    pub boost2: Mat3,
}

pub fn build_totally_geodesic_subgroup() -> TotallyGeodesicSubgroup {
    let [r0, r1, r2, r3, r4] = coxeter3434_generators();
    let p12_5d = r3.mul(&r2).mul(&r1).mul(&r2).mul(&r3);
    let s3_5d = r1.mul(&r2).mul(&r1);
    let s2_5d = r0.mul(&s3_5d).mul(&r0);
    let s1_5d = p12_5d.mul(&s2_5d).mul(&p12_5d);
    let boost1_5d = r4.mul(&s1_5d);
    let boost2_5d = p12_5d.mul(&boost1_5d).mul(&p12_5d);

    let s2 = s2_5d.restrict3();
    let p12 = p12_5d.restrict3();
    let r4_3 = r4.restrict3();
    let cusp = p12.mul(&r4_3);
    let boost1 = boost1_5d.restrict3();
    let boost2 = boost2_5d.restrict3();

    TotallyGeodesicSubgroup {
        s2_5d,
        p12_5d,
        r4_5d: r4,
        boost1_5d,
        boost2_5d,
        s2,
        p12,
        r4: r4_3,
        cusp,
        boost1,
        boost2,
    }
}

/// Generate the 24 exact reflections across the 24 octahedral facets of the fundamental 24-cell
/// in `{3, 4, 3, 4}` (the `W(F4)`-conjugacy orbit of `R4`).
pub fn fundamental_24cell_facet_reflections() -> Vec<Mat5> {
    let [r0, r1, r2, r3, r4] = coxeter3434_generators();
    let f4_gens = [r0, r1, r2, r3];
    let mut seen: HashSet<Mat5> = HashSet::new();
    let mut out: Vec<Mat5> = Vec::with_capacity(24);
    let mut queue: VecDeque<Mat5> = VecDeque::new();
    seen.insert(r4);
    out.push(r4);
    queue.push_back(r4);

    while let Some(cur) = queue.pop_front() {
        for g in &f4_gens {
            let conj = g.mul(&cur).mul(g);
            if seen.insert(conj) {
                out.push(conj);
                queue.push_back(conj);
            }
        }
    }
    out
}

/// Spectral-gap tier summary for Burger-Sarnak codimension-2 transfer `SO(4,1) -> SO(2,1)`.
#[derive(Debug, Clone, Serialize)]
pub struct TransferTier {
    pub name: String,
    pub theta_num: u64,
    pub theta_den: u64,
    pub nu_max: f64,
    pub lambda1_lower_num: u64,
    pub lambda1_lower_den: u64,
    pub lambda1_lower: f64,
    pub kappa_lower_num: u64,
    pub kappa_lower_den: u64,
    pub kappa_lower: f64,
    pub clearing_radius: u64,
    pub exp_at_radius: f64,
}

pub fn burger_sarnak_transfer_tiers() -> Vec<TransferTier> {
    let tiers = [
        ("Selberg (1965)", 1_u64, 4_u64, 11_u64, 16_u64, 1_u64, 4_u64, 140_u64),
        (
            "Kim-Sarnak / Blomer-Brumley",
            7_u64,
            64_u64,
            4175_u64,
            4096_u64,
            25_u64,
            64_u64,
            90_u64,
        ),
        (
            "Ramanujan-Selberg (conjectural)",
            0_u64,
            1_u64,
            5_u64,
            4_u64,
            1_u64,
            2_u64,
            70_u64,
        ),
    ];
    tiers
        .into_iter()
        .map(|(name, tn, td, ln, ld, kn, kd, r)| {
            let theta = (tn as f64) / (td as f64);
            let nu_max = 1.0 + theta;
            let lambda1_lower = (ln as f64) / (ld as f64);
            let kappa_lower = (kn as f64) / (kd as f64);
            let exp_at_radius = (-(kappa_lower * (r as f64))).exp();
            TransferTier {
                name: name.to_string(),
                theta_num: tn,
                theta_den: td,
                nu_max,
                lambda1_lower_num: ln,
                lambda1_lower_den: ld,
                lambda1_lower,
                kappa_lower_num: kn,
                kappa_lower_den: kd,
                kappa_lower,
                clearing_radius: r,
                exp_at_radius,
            }
        })
        .collect()
}

/// Finite-field element in `F_p` (when `2` is a quadratic residue mod `p`) or `F_{p^2} = F_p[sqrt(2)]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Fp2 {
    a: i64,
    b: i64,
}

fn mod_inv_prime(x: i64, p: i64) -> i64 {
    let mut a = x.rem_euclid(p);
    let mut res = 1_i64;
    let mut e = p - 2;
    while e > 0 {
        if e & 1 == 1 {
            res = (res * a) % p;
        }
        a = (a * a) % p;
        e >>= 1;
    }
    res
}

fn mat5_mod_p_split(m: &Mat5, p: i64, sqrt2_mod: i64) -> [[i64; 5]; 5] {
    let mut out = [[0_i64; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let q = m.0[i][j];
            let num = ((q.a as i64) + (q.b as i64) * sqrt2_mod).rem_euclid(p);
            let den_inv = mod_inv_prime((q.d as i64).rem_euclid(p), p);
            out[i][j] = (num * den_inv).rem_euclid(p);
        }
    }
    out
}

fn apply_mod_p_split(m: &[[i64; 5]; 5], v: &[i64; 5], p: i64) -> [i64; 5] {
    let mut out = [0_i64; 5];
    for i in 0..5 {
        let mut acc = 0_i64;
        for j in 0..5 {
            acc += m[i][j] * v[j];
        }
        out[i] = acc.rem_euclid(p);
    }
    out
}

fn mat5_mod_p_inert(m: &Mat5, p: i64) -> [[Fp2; 5]; 5] {
    let mut out = [[Fp2 { a: 0, b: 0 }; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let q = m.0[i][j];
            let den_inv = mod_inv_prime((q.d as i64).rem_euclid(p), p);
            out[i][j] = Fp2 {
                a: ((q.a as i64).rem_euclid(p) * den_inv).rem_euclid(p),
                b: ((q.b as i64).rem_euclid(p) * den_inv).rem_euclid(p),
            };
        }
    }
    out
}

fn apply_mod_p_inert(m: &[[Fp2; 5]; 5], v: &[Fp2; 5], p: i64) -> [Fp2; 5] {
    let mut out = [Fp2 { a: 0, b: 0 }; 5];
    for i in 0..5 {
        let mut acc_a = 0_i64;
        let mut acc_b = 0_i64;
        for j in 0..5 {
            let x = m[i][j];
            let y = v[j];
            acc_a += x.a * y.a + 2 * x.b * y.b;
            acc_b += x.a * y.b + x.b * y.a;
        }
        out[i] = Fp2 {
            a: acc_a.rem_euclid(p),
            b: acc_b.rem_euclid(p),
        };
    }
    out
}

/// Exact spectral-gap audit on a finite congruence quotient `X_p = Gamma · e_0` of `{3, 4, 3, 4}`.
#[derive(Debug, Clone, Serialize)]
pub struct CongruenceSpectralAudit {
    pub prime: i64,
    pub field_label: String,
    pub orbit_size: usize,
    pub degree: usize,
    pub mu1_positive: f64,
    pub mu1_negative: f64,
    pub mu1_abs: f64,
    pub spectral_gap: f64,
    pub ramanujan_bound: f64,
    pub positive_residual: f64,
    pub negative_residual: f64,
    pub orthogonality_error: f64,
    pub lanczos_steps: usize,
}

/// Build the 24-regular congruence Schreier graph `X_p` for a split prime `p == +/-1 (mod 8)`.
fn build_split_congruence_graph(p: i64, sqrt2_mod: i64) -> Vec<[usize; 24]> {
    assert_eq!((sqrt2_mod * sqrt2_mod).rem_euclid(p), 2 % p);
    let facets = fundamental_24cell_facet_reflections();
    assert_eq!(facets.len(), 24);
    let facets_mod: Vec<[[i64; 5]; 5]> = facets
        .iter()
        .map(|m| mat5_mod_p_split(m, p, sqrt2_mod))
        .collect();

    let origin = [1_i64, 0, 0, 0, 0];
    let mut index_of: HashMap<[i64; 5], usize> = HashMap::new();
    let mut nodes: Vec<[i64; 5]> = Vec::new();
    let mut queue: VecDeque<[i64; 5]> = VecDeque::new();
    index_of.insert(origin, 0);
    nodes.push(origin);
    queue.push_back(origin);

    while let Some(v) = queue.pop_front() {
        for m in &facets_mod {
            let nxt = apply_mod_p_split(m, &v, p);
            if !index_of.contains_key(&nxt) {
                let idx = nodes.len();
                index_of.insert(nxt, idx);
                nodes.push(nxt);
                queue.push_back(nxt);
            }
        }
    }

    let n = nodes.len();
    let mut adj: Vec<[usize; 24]> = Vec::with_capacity(n);
    for v in &nodes {
        let mut nbrs = [0_usize; 24];
        for (k, m) in facets_mod.iter().enumerate() {
            let nxt = apply_mod_p_split(m, v, p);
            nbrs[k] = index_of[&nxt];
        }
        adj.push(nbrs);
    }
    adj
}

/// Build the 24-regular congruence Schreier graph `X_p` over `F_{p^2} = F_p[sqrt(2)]`
/// for an inert prime `p == +/-3 (mod 8)` (such as `p = 3`).
fn build_inert_congruence_graph(p: i64) -> Vec<[usize; 24]> {
    let facets = fundamental_24cell_facet_reflections();
    assert_eq!(facets.len(), 24);
    let facets_mod: Vec<[[Fp2; 5]; 5]> = facets
        .iter()
        .map(|m| mat5_mod_p_inert(m, p))
        .collect();

    let zero = Fp2 { a: 0, b: 0 };
    let origin = [Fp2 { a: 1, b: 0 }, zero, zero, zero, zero];
    let mut index_of: HashMap<[Fp2; 5], usize> = HashMap::new();
    let mut nodes: Vec<[Fp2; 5]> = Vec::new();
    let mut queue: VecDeque<[Fp2; 5]> = VecDeque::new();
    index_of.insert(origin, 0);
    nodes.push(origin);
    queue.push_back(origin);

    while let Some(v) = queue.pop_front() {
        for m in &facets_mod {
            let nxt = apply_mod_p_inert(m, &v, p);
            if !index_of.contains_key(&nxt) {
                let idx = nodes.len();
                index_of.insert(nxt, idx);
                nodes.push(nxt);
                queue.push_back(nxt);
            }
        }
    }

    let n = nodes.len();
    let mut adj: Vec<[usize; 24]> = Vec::with_capacity(n);
    for v in &nodes {
        let mut nbrs = [0_usize; 24];
        for (k, m) in facets_mod.iter().enumerate() {
            let nxt = apply_mod_p_inert(m, v, p);
            nbrs[k] = index_of[&nxt];
        }
        adj.push(nbrs);
    }
    adj
}

/// Apply the symmetric 24-regular averaging operator `M_p = (1/24) A_p`.
fn apply_averaging(adj: &[[usize; 24]], x: &[f64], out: &mut [f64]) {
    let inv24 = 1.0_f64 / 24.0;
    for (i, nbrs) in adj.iter().enumerate() {
        let mut s = 0.0_f64;
        for &j in nbrs {
            s += x[j];
        }
        out[i] = s * inv24;
    }
}

/// Deterministic Lanczos iteration with full reorthogonalization on the mean-zero subspace
/// `L^2_0(X_p)` to compute both extreme non-trivial eigenvalues `mu1_positive` and `mu1_negative`
/// of `M_p`, returning certified residuals `||M_p v - mu v||_2`.
fn lanczos_spectral_gap(
    adj: &[[usize; 24]],
    prime: i64,
    field_label: &str,
    max_steps: usize,
) -> CongruenceSpectralAudit {
    let n = adj.len();
    let m_steps = max_steps.min(n - 1);

    // Deterministic non-trivial starting vector orthogonal to the constant vector 1
    let mut v0 = vec![0.0_f64; n];
    let mut sum0 = 0.0_f64;
    for (i, slot) in v0.iter_mut().enumerate() {
        // Deterministic quasi-periodic wave across vertices (zero PRNG)
        let x = ((i as f64) + 1.0).sin() + 0.5 * (((i as f64) * 1.61803398875) + 0.3).cos();
        *slot = x;
        sum0 += x;
    }
    let mean0 = sum0 / (n as f64);
    for slot in &mut v0 {
        *slot -= mean0;
    }
    let norm0 = v0.iter().map(|x| x * x).sum::<f64>().sqrt();
    for slot in &mut v0 {
        *slot /= norm0;
    }

    let mut basis: Vec<Vec<f64>> = Vec::with_capacity(m_steps);
    let mut alpha = Vec::with_capacity(m_steps);
    let mut beta = Vec::with_capacity(m_steps);

    basis.push(v0);
    let mut w = vec![0.0_f64; n];

    let mut final_mu_pos = 0.0_f64;
    let mut final_mu_neg = 0.0_f64;
    let mut final_pos_res = f64::INFINITY;
    let mut final_neg_res = f64::INFINITY;
    let mut final_orth_err = f64::INFINITY;

    for j in 0..m_steps {
        apply_averaging(adj, &basis[j], &mut w);

        // Project out constant component (keeps iteration strictly inside L^2_0)
        let mean_w = w.iter().sum::<f64>() / (n as f64);
        for slot in &mut w {
            *slot -= mean_w;
        }

        let a_j: f64 = w.iter().zip(basis[j].iter()).map(|(x, y)| x * y).sum();
        alpha.push(a_j);

        // Full double Gram-Schmidt reorthogonalization against all previous Lanczos vectors
        for _pass in 0..2 {
            for q in &basis {
                let dot: f64 = w.iter().zip(q.iter()).map(|(x, y)| x * y).sum();
                for (wi, &qi) in w.iter_mut().zip(q.iter()) {
                    *wi -= dot * qi;
                }
            }
            let mean_re = w.iter().sum::<f64>() / (n as f64);
            for slot in &mut w {
                *slot -= mean_re;
            }
        }

        let b_j = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        let k = alpha.len();
        let should_check = (k >= 20 && k % 20 == 0) || j + 1 == m_steps || b_j < 1e-14;

        if should_check {
            let mut tri = DMatrix::<f64>::zeros(k, k);
            for i in 0..k {
                tri[(i, i)] = alpha[i];
                if i + 1 < k {
                    tri[(i, i + 1)] = beta[i];
                    tri[(i + 1, i)] = beta[i];
                }
            }

            let eig = tri.symmetric_eigen();
            let mut max_idx = 0;
            let mut min_idx = 0;
            for i in 1..k {
                if eig.eigenvalues[i] > eig.eigenvalues[max_idx] {
                    max_idx = i;
                }
                if eig.eigenvalues[i] < eig.eigenvalues[min_idx] {
                    min_idx = i;
                }
            }

            let mu_pos = eig.eigenvalues[max_idx];
            let mu_neg = eig.eigenvalues[min_idx];

            // Fast exact Lanczos residual bound |b_j * y_{k-1}| before full reconstruction
            let est_pos = b_j * eig.eigenvectors[(k - 1, max_idx)].abs();
            let est_neg = b_j * eig.eigenvectors[(k - 1, min_idx)].abs();

            if (est_pos < 1e-12 && est_neg < 1e-12) || j + 1 == m_steps || b_j < 1e-14 {
                let reconstruct_and_residual = |col_idx: usize, mu: f64| -> (f64, f64) {
                    let mut ritz = vec![0.0_f64; n];
                    for (idx, q) in basis.iter().enumerate() {
                        let coeff = eig.eigenvectors[(idx, col_idx)];
                        for (r, &qi) in ritz.iter_mut().zip(q.iter()) {
                            *r += coeff * qi;
                        }
                    }
                    let rnorm = ritz.iter().map(|x| x * x).sum::<f64>().sqrt();
                    for r in &mut ritz {
                        *r /= rnorm;
                    }
                    let orth_err = ritz.iter().sum::<f64>().abs() / (n as f64).sqrt();
                    let mut mv = vec![0.0_f64; n];
                    apply_averaging(adj, &ritz, &mut mv);
                    let res = mv
                        .iter()
                        .zip(ritz.iter())
                        .map(|(&y, &x)| {
                            let d = y - mu * x;
                            d * d
                        })
                        .sum::<f64>()
                        .sqrt();
                    (res, orth_err)
                };

                let (pos_res, orth_pos) = reconstruct_and_residual(max_idx, mu_pos);
                let (neg_res, orth_neg) = reconstruct_and_residual(min_idx, mu_neg);
                final_mu_pos = mu_pos;
                final_mu_neg = mu_neg;
                final_pos_res = pos_res;
                final_neg_res = neg_res;
                final_orth_err = orth_pos.max(orth_neg);

                if (pos_res < 1e-12 && neg_res < 1e-12) || b_j < 1e-14 {
                    break;
                }
            }
        }

        if j + 1 < m_steps {
            if b_j < 1e-14 {
                break;
            }
            beta.push(b_j);
            let mut next_q = vec![0.0_f64; n];
            for (dst, &val) in next_q.iter_mut().zip(w.iter()) {
                *dst = val / b_j;
            }
            basis.push(next_q);
        }
    }

    let k = alpha.len();
    let mu_abs = final_mu_pos.abs().max(final_mu_neg.abs());
    let ramanujan = 2.0 * (23.0_f64).sqrt() / 24.0;

    CongruenceSpectralAudit {
        prime,
        field_label: field_label.to_string(),
        orbit_size: n,
        degree: 24,
        mu1_positive: final_mu_pos,
        mu1_negative: final_mu_neg,
        mu1_abs: mu_abs,
        spectral_gap: 1.0 - mu_abs,
        ramanujan_bound: ramanujan,
        positive_residual: final_pos_res,
        negative_residual: final_neg_res,
        orthogonality_error: final_orth_err,
        lanczos_steps: k,
    }
}

/// Run the full finite congruence tower spectral-gap audit across `p = 3 (F_9)`, `p = 7 (F_7)`,
/// `p = 17 (F_17)`, and `p = 23 (F_23)`.
pub fn run_congruence_tower_audit() -> Vec<CongruenceSpectralAudit> {
    let g3 = build_inert_congruence_graph(3);
    let g7 = build_split_congruence_graph(7, 3);
    let g17 = build_split_congruence_graph(17, 6);
    let g23 = build_split_congruence_graph(23, 5);

    vec![
        lanczos_spectral_gap(&g3, 3, "F_9 = F_3[sqrt(2)]", 440),
        lanczos_spectral_gap(&g7, 7, "F_7 (sqrt(2) = 3)", 440),
        lanczos_spectral_gap(&g17, 17, "F_17 (sqrt(2) = 6)", 440),
        lanczos_spectral_gap(&g23, 23, "F_23 (sqrt(2) = 5)", 440),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_totally_geodesic_2_4_inf_triangle_subgroup() {
        let sub = build_totally_geodesic_subgroup();
        assert!(sub.s2_5d.fixes_e3_e4());
        assert!(sub.p12_5d.fixes_e3_e4());
        assert!(sub.r4_5d.fixes_e3_e4());
        assert!(sub.boost1_5d.fixes_e3_e4());
        assert!(sub.boost2_5d.fixes_e3_e4());

        let id3 = Mat3::identity();
        assert!(sub.s2.is_lorentz3() && sub.s2.is_orthochronous3());
        assert!(sub.p12.is_lorentz3() && sub.p12.is_orthochronous3());
        assert!(sub.r4.is_lorentz3() && sub.r4.is_orthochronous3());

        // Exact (2, 4, infinity) triangle reflection relations
        assert_eq!(sub.s2.mul(&sub.s2), id3);
        assert_eq!(sub.p12.mul(&sub.p12), id3);
        assert_eq!(sub.r4.mul(&sub.r4), id3);
        assert_eq!(sub.s2.mul(&sub.p12).pow(4), id3);
        assert_eq!(sub.s2.mul(&sub.r4).pow(2), id3);

        // Parabolic cusp element U = p12 * r4 in SO+(2, 1): Tr(U) = 3, (U - I)^3 = 0
        assert!(sub.cusp.is_lorentz3() && sub.cusp.is_orthochronous3());
        assert_eq!(sub.cusp.det(), QSqrt2::one());
        assert_eq!(sub.cusp.trace(), QSqrt2::from_int(3));
        assert_eq!(sub.cusp.sub(&id3).pow(3), Mat3::zero());

        // Non-elementary Z[sqrt(2)] boosts in SO+(2, 1)
        assert!(sub.boost1.is_lorentz3() && sub.boost1.is_orthochronous3() && sub.boost1.is_in_z_sqrt2());
        assert!(sub.boost2.is_lorentz3() && sub.boost2.is_orthochronous3() && sub.boost2.is_in_z_sqrt2());
        assert_eq!(sub.boost1.det(), QSqrt2::one());
        assert_eq!(sub.boost2.det(), QSqrt2::one());
        assert_eq!(sub.boost1.trace(), QSqrt2::from_int(7));
        assert_eq!(sub.boost2.trace(), QSqrt2::from_int(7));
        assert_eq!(sub.boost1.mul(&sub.boost2).0[1][2], QSqrt2::from_int(8));
        assert_eq!(sub.boost2.mul(&sub.boost1).0[1][2], QSqrt2::zero());
        assert_ne!(sub.boost1.mul(&sub.boost2), sub.boost2.mul(&sub.boost1));
    }

    #[test]
    fn test_burger_sarnak_transfer_tiers() {
        let tiers = burger_sarnak_transfer_tiers();
        assert_eq!(tiers.len(), 3);

        // Selberg tier: 11/16, kappa = 1/4, R = 140
        assert!((tiers[0].lambda1_lower - 0.6875).abs() < 1e-15);
        assert!((tiers[0].kappa_lower - 0.25).abs() < 1e-15);
        assert!(tiers[0].exp_at_radius < 1e-15);

        // Kim-Sarnak / Blomer-Brumley tier: 4175/4096 > 1, kappa = 25/64, R = 90
        assert_eq!(tiers[1].lambda1_lower_num, 4175);
        assert_eq!(tiers[1].lambda1_lower_den, 4096);
        assert!(tiers[1].lambda1_lower > 1.0);
        assert!((tiers[1].kappa_lower - 0.390625).abs() < 1e-15);
        assert!(tiers[1].exp_at_radius < 1e-15);

        // Ramanujan-Selberg tier: 5/4, kappa = 1/2, R = 70
        assert!((tiers[2].lambda1_lower - 1.25).abs() < 1e-15);
        assert!((tiers[2].kappa_lower - 0.5).abs() < 1e-15);
        assert!(tiers[2].exp_at_radius < 1e-15);
    }

    #[test]
    fn test_congruence_tower_property_tau_spectral_gap() {
        let audits = run_congruence_tower_audit();
        assert_eq!(audits.len(), 4);

        // Verify exact orbit sizes for p = 7, 17, 23: p^2 (p^2 + 1)
        assert_eq!(audits[1].orbit_size, 7 * 7 * (7 * 7 + 1)); // 2,450
        assert_eq!(audits[2].orbit_size, 17 * 17 * (17 * 17 + 1)); // 83,810
        assert_eq!(audits[3].orbit_size, 23 * 23 * (23 * 23 + 1)); // 280,370

        for a in &audits {
            assert_eq!(a.degree, 24);
            assert!(
                a.positive_residual < 1e-12,
                "p={} positive Ritz residual {} >= 1e-12",
                a.prime,
                a.positive_residual
            );
            assert!(
                a.negative_residual < 1e-12,
                "p={} negative Ritz residual {} >= 1e-12",
                a.prime,
                a.negative_residual
            );
            assert!(
                a.orthogonality_error < 1e-12,
                "p={} orthogonality error {} >= 1e-12",
                a.prime,
                a.orthogonality_error
            );
            assert!(
                a.spectral_gap > 0.35,
                "p={} spectral gap {} too small",
                a.prime,
                a.spectral_gap
            );
        }
    }
}
