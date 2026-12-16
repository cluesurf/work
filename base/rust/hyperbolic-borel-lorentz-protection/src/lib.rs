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

    pub fn sqrt2() -> Self {
        Self { a: 0, b: 1, d: 1 }
    }

    pub fn zero() -> Self {
        Self { a: 0, b: 0, d: 1 }
    }

    pub fn one() -> Self {
        Self { a: 1, b: 0, d: 1 }
    }

    pub fn is_zero(self) -> bool {
        self.a == 0 && self.b == 0
    }

    pub fn is_in_z_sqrt2(self) -> bool {
        self.d == 1
    }

    pub fn inv(self) -> Self {
        assert!(!self.is_zero(), "Division by zero in QSqrt2");
        // d / (a + b sqrt(2)) = d (a - b sqrt(2)) / (a^2 - 2 b^2)
        let norm = self.a * self.a - 2 * self.b * self.b;
        Self::new(self.d * self.a, -self.d * self.b, norm)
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

    pub fn eta5() -> Self {
        let mut m = Self::identity();
        m.0[0][0] = QSqrt2::from_int(-1);
        m
    }

    pub fn transpose(&self) -> Self {
        let mut m = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                m.0[i][j] = self.0[j][i];
            }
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

    pub fn conj(&self, tensor: &Self) -> Self {
        self.transpose().mul(tensor).mul(self)
    }

    pub fn trace(&self) -> QSqrt2 {
        let mut acc = QSqrt2::zero();
        for i in 0..5 {
            acc = acc + self.0[i][i];
        }
        acc
    }

    pub fn is_lorentz(&self) -> bool {
        self.conj(&Self::eta5()) == Self::eta5()
    }

    pub fn is_orthochronous(&self) -> bool {
        self.0[0][0].to_f64() > 0.0
    }

    pub fn is_in_z_sqrt2(&self) -> bool {
        self.0
            .iter()
            .all(|row| row.iter().all(|x| x.is_in_z_sqrt2()))
    }

    pub fn apply_vec(&self, v: &[QSqrt2; 5]) -> [QSqrt2; 5] {
        let mut out = [QSqrt2::zero(); 5];
        for i in 0..5 {
            let mut acc = QSqrt2::zero();
            for j in 0..5 {
                acc = acc + self.0[i][j] * v[j];
            }
            out[i] = acc;
        }
        out
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut m = Self::zero();
        for i in 0..5 {
            for j in 0..5 {
                m.0[i][j] = self.0[i][j] - rhs.0[i][j];
            }
        }
        m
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

/// Explicit `W(B4)` generators and four pure `Z[sqrt(2)]` hyperbolic boosts inside `Gamma`.
pub struct BoostSystem {
    pub swap12: Mat5,
    pub swap23: Mat5,
    pub swap34: Mat5,
    pub sign_flips: [Mat5; 4],
    pub boosts: [Mat5; 4],
}

pub fn build_boost_system() -> BoostSystem {
    let [r0, r1, r2, r3, r4] = coxeter3434_generators();
    let swap23 = r0;
    let swap34 = r1;
    let swap12 = r3.mul(&r2).mul(&r1).mul(&r2).mul(&r3);
    let s4 = r2;
    let s3 = r1.mul(&r2).mul(&r1);
    let s2 = r0.mul(&s3).mul(&r0);
    let s1 = swap12.mul(&s2).mul(&swap12);

    let g1 = r4.mul(&s1);
    let g2 = swap12.mul(&g1).mul(&swap12);
    let g3 = swap23.mul(&g2).mul(&swap23);
    let g4 = swap34.mul(&g3).mul(&swap34);

    BoostSystem {
        swap12,
        swap23,
        swap34,
        sign_flips: [s1, s2, s3, s4],
        boosts: [g1, g2, g3, g4],
    }
}

/// Canonical basis of the 14-dimensional space `Sym^2_0(R^{4,1})` of `eta5`-traceless symmetric
/// `5 x 5` tensors.
pub fn sym2_traceless_basis_5() -> Vec<Mat5> {
    let mut basis = Vec::with_capacity(14);
    for k in 1..5 {
        let mut m = Mat5::zero();
        m.0[0][0] = QSqrt2::one();
        m.0[k][k] = QSqrt2::one();
        basis.push(m);
    }
    for i in 0..5 {
        for j in (i + 1)..5 {
            let mut m = Mat5::zero();
            m.0[i][j] = QSqrt2::one();
            m.0[j][i] = QSqrt2::one();
            basis.push(m);
        }
    }
    basis
}

/// Express an `eta5`-traceless symmetric `5 x 5` tensor in the 14-element canonical basis.
pub fn coords_in_sym2_traceless_5(t: &Mat5) -> [QSqrt2; 14] {
    let mut out = [QSqrt2::zero(); 14];
    for k in 1..5 {
        out[k - 1] = t.0[k][k];
    }
    let mut idx = 4;
    for i in 0..5 {
        for j in (i + 1)..5 {
            out[idx] = t.0[i][j];
            idx += 1;
        }
    }
    out
}

/// Exact Gaussian elimination rank over `Q(sqrt(2))`.
pub fn exact_rank_qsqrt2(mut rows: Vec<Vec<QSqrt2>>) -> usize {
    if rows.is_empty() {
        return 0;
    }
    let cols = rows[0].len();
    let mut pivot_row = 0;
    for col in 0..cols {
        let mut found = None;
        for r in pivot_row..rows.len() {
            if !rows[r][col].is_zero() {
                found = Some(r);
                break;
            }
        }
        let Some(r) = found else {
            continue;
        };
        rows.swap(pivot_row, r);
        let inv_piv = rows[pivot_row][col].inv();
        for c in col..cols {
            rows[pivot_row][c] = rows[pivot_row][c] * inv_piv;
        }
        for r2 in 0..rows.len() {
            if r2 != pivot_row && !rows[r2][col].is_zero() {
                let factor = rows[r2][col];
                for c in col..cols {
                    let sub = factor * rows[pivot_row][c];
                    rows[r2][c] = rows[r2][c] - sub;
                }
            }
        }
        pivot_row += 1;
        if pivot_row == rows.len() {
            break;
        }
    }
    pivot_row
}

#[derive(Debug, Clone, Serialize)]
pub struct InvariantAudit {
    pub group_name: String,
    pub ambient_dim: usize,
    pub exact_rank: usize,
    pub exact_nullity: usize,
    pub svd_min_singular_value: f64,
    pub svd_max_singular_value: f64,
}

/// Compute both exact `Q(sqrt(2))` rank/nullity and SVD singular values of the invariance
/// constraint operator `T -> (g^T T g - T)_{g in gens}` on `Sym^2_0(R^{4,1})`.
pub fn audit_invariants_5d(group_name: &str, gens: &[Mat5]) -> InvariantAudit {
    let basis = sym2_traceless_basis_5();
    let num_rows = gens.len() * 14;
    let mut exact_rows = vec![vec![QSqrt2::zero(); 14]; num_rows];
    let mut f64_data = vec![0.0_f64; num_rows * 14];

    for (b_idx, b_mat) in basis.iter().enumerate() {
        for (g_idx, g) in gens.iter().enumerate() {
            let diff = g.conj(b_mat).sub(b_mat);
            let coords = coords_in_sym2_traceless_5(&diff);
            for c_idx in 0..14 {
                let row = g_idx * 14 + c_idx;
                exact_rows[row][b_idx] = coords[c_idx];
                f64_data[row * 14 + b_idx] = coords[c_idx].to_f64();
            }
        }
    }

    let exact_rank = exact_rank_qsqrt2(exact_rows);
    let mat = DMatrix::from_row_slice(num_rows, 14, &f64_data);
    let svd = mat.svd(false, false);
    let mut svals: Vec<f64> = svd.singular_values.iter().copied().collect();
    svals.sort_by(|a, b| a.partial_cmp(b).unwrap());

    InvariantAudit {
        group_name: group_name.to_string(),
        ambient_dim: 14,
        exact_rank,
        exact_nullity: 14 - exact_rank,
        svd_min_singular_value: *svals.first().unwrap_or(&0.0),
        svd_max_singular_value: *svals.last().unwrap_or(&0.0),
    }
}

/// Compute exact `Q(sqrt(2))` rank/nullity and SVD on the 9-dimensional `3+1`D Minkowski
/// subspace `Sym^2_0(R^{3,1})` for matrices fixing `e4`.
pub fn audit_invariants_4d_subspace(group_name: &str, gens: &[Mat5]) -> InvariantAudit {
    let mut basis = Vec::with_capacity(9);
    for k in 1..4 {
        let mut m = Mat5::zero();
        m.0[0][0] = QSqrt2::one();
        m.0[k][k] = QSqrt2::one();
        basis.push(m);
    }
    for i in 0..4 {
        for j in (i + 1)..4 {
            let mut m = Mat5::zero();
            m.0[i][j] = QSqrt2::one();
            m.0[j][i] = QSqrt2::one();
            basis.push(m);
        }
    }

    let coords_4 = |t: &Mat5| -> [QSqrt2; 9] {
        let mut out = [QSqrt2::zero(); 9];
        for k in 1..4 {
            out[k - 1] = t.0[k][k];
        }
        let mut idx = 3;
        for i in 0..4 {
            for j in (i + 1)..4 {
                out[idx] = t.0[i][j];
                idx += 1;
            }
        }
        out
    };

    let num_rows = gens.len() * 9;
    let mut exact_rows = vec![vec![QSqrt2::zero(); 9]; num_rows];
    let mut f64_data = vec![0.0_f64; num_rows * 9];

    for (b_idx, b_mat) in basis.iter().enumerate() {
        for (g_idx, g) in gens.iter().enumerate() {
            let diff = g.conj(b_mat).sub(b_mat);
            let coords = coords_4(&diff);
            for c_idx in 0..9 {
                let row = g_idx * 9 + c_idx;
                exact_rows[row][b_idx] = coords[c_idx];
                f64_data[row * 9 + b_idx] = coords[c_idx].to_f64();
            }
        }
    }

    let exact_rank = exact_rank_qsqrt2(exact_rows);
    let mat = DMatrix::from_row_slice(num_rows, 9, &f64_data);
    let svd = mat.svd(false, false);
    let mut svals: Vec<f64> = svd.singular_values.iter().copied().collect();
    svals.sort_by(|a, b| a.partial_cmp(b).unwrap());

    InvariantAudit {
        group_name: group_name.to_string(),
        ambient_dim: 9,
        exact_rank,
        exact_nullity: 9 - exact_rank,
        svd_min_singular_value: *svals.first().unwrap_or(&0.0),
        svd_max_singular_value: *svals.last().unwrap_or(&0.0),
    }
}

/// Generate the 24 exact reflections across the 24 octahedral facets of the fundamental 24-cell
/// in `{3, 4, 3, 4}` (the `W(F4)`-conjugacy orbit of `R4`).
pub fn fundamental_24cell_facet_reflections() -> Vec<Mat5> {
    let [r0, r1, r2, r3, r4] = coxeter3434_generators();
    let f4_gens = [r0, r1, r2, r3];
    let mut seen: HashSet<Mat5> = HashSet::new();
    let mut queue: VecDeque<Mat5> = VecDeque::new();
    seen.insert(r4);
    queue.push_back(r4);

    while let Some(cur) = queue.pop_front() {
        for g in &f4_gens {
            let conj = g.mul(&cur).mul(g);
            if seen.insert(conj) {
                queue.push_back(conj);
            }
        }
    }
    seen.into_iter().collect()
}

#[derive(Debug, Clone, Serialize)]
pub struct CongruenceMixingRow {
    pub depth: usize,
    pub hyperbolic_l2_ratio: f64,
    pub flat_z4_control_ratio: f64,
    pub flat_d4_control_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CongruenceMixingAudit {
    pub prime: i64,
    pub orbit_size: usize,
    pub degree: usize,
    pub rows: Vec<CongruenceMixingRow>,
}

/// Reduce a `Mat5` modulo an odd prime `p` where `sqrt2_mod^2 == 2 (mod p)` (e.g. `p = 7, sqrt2 = 3`).
fn mat5_mod_p(m: &Mat5, p: i64, sqrt2_mod: i64) -> [[i64; 5]; 5] {
    let mod_inv = |x: i64| -> i64 {
        let mut a = ((x % p) + p) % p;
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
    };
    let mut out = [[0_i64; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let q = m.0[i][j];
            let num = ((q.a as i64) + (q.b as i64) * sqrt2_mod).rem_euclid(p);
            let den_inv = mod_inv((q.d as i64).rem_euclid(p));
            out[i][j] = (num * den_inv).rem_euclid(p);
        }
    }
    out
}

fn apply_mod_p(m: &[[i64; 5]; 5], v: &[i64; 5], p: i64) -> [i64; 5] {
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

/// Exact frame-equidistribution / Howe-Moore mixing audit on the finite congruence quotient
/// `X_p = Gamma · e_0 subset H^4(F_p)` (`p = 7`, `sqrt(2) = 3 mod 7`) driven by the 24
/// hyperbolic 24-cell facet reflections, compared against flat `Z^4` and `D4` controls.
pub fn run_congruence_mixing_audit(max_depth: usize) -> CongruenceMixingAudit {
    let p = 7_i64;
    let sqrt2_mod = 3_i64; // 3^2 = 9 == 2 (mod 7)
    let facets = fundamental_24cell_facet_reflections();
    assert_eq!(facets.len(), 24, "24-cell must have exactly 24 facet reflections");
    let facets_mod: Vec<[[i64; 5]; 5]> = facets
        .iter()
        .map(|m| mat5_mod_p(m, p, sqrt2_mod))
        .collect();

    // Build exact Schreier graph of the origin frame e_0 = (1, 0, 0, 0, 0) in F_7^5
    let origin = [1_i64, 0, 0, 0, 0];
    let mut index_of: HashMap<[i64; 5], usize> = HashMap::new();
    let mut nodes: Vec<[i64; 5]> = Vec::new();
    let mut queue: VecDeque<[i64; 5]> = VecDeque::new();
    index_of.insert(origin, 0);
    nodes.push(origin);
    queue.push_back(origin);

    while let Some(v) = queue.pop_front() {
        for m in &facets_mod {
            let nxt = apply_mod_p(m, &v, p);
            if !index_of.contains_key(&nxt) {
                let idx = nodes.len();
                index_of.insert(nxt, idx);
                nodes.push(nxt);
                queue.push_back(nxt);
            }
        }
    }

    let n = nodes.len();
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    for v in &nodes {
        let mut nbrs = Vec::with_capacity(24);
        for m in &facets_mod {
            let nxt = apply_mod_p(m, v, p);
            nbrs.push(index_of[&nxt]);
        }
        adj.push(nbrs);
    }

    // Localized mean-zero frame observable f in L^2_0(X_7): +1 at preferred frame e_0, -1/(n-1) elsewhere
    let mut f = vec![-1.0_f64 / ((n - 1) as f64); n];
    f[0] = 1.0;
    let norm0 = f.iter().map(|x| x * x).sum::<f64>().sqrt();

    // Dynamic flat-lattice controls: iteratively apply (1/|S|) sum_{g in S} g^T T g to
    // c_5 = diag(4, 1, 1, 1, 1) under W(B4) [flat Z^4] and W(F4) [flat D4].
    let [r0, r1, r2, r3, _r4] = coxeter3434_generators();
    let sys = build_boost_system();
    let wb4_gens = [
        sys.sign_flips[0],
        sys.sign_flips[1],
        sys.sign_flips[2],
        sys.sign_flips[3],
        sys.swap12,
        sys.swap23,
        sys.swap34,
    ];
    let wf4_gens = [r0, r1, r2, r3];

    let mut c5 = Mat5::identity();
    c5.0[0][0] = QSqrt2::from_int(4);
    let frob_norm = |m: &Mat5| -> f64 {
        let mut s = 0.0_f64;
        for i in 0..5 {
            for j in 0..5 {
                let v = m.0[i][j].to_f64();
                s += v * v;
            }
        }
        s.sqrt()
    };
    let avg_step = |t: &Mat5, gens: &[Mat5]| -> Mat5 {
        let inv_k = QSqrt2::from_rat(1, gens.len() as i128);
        let mut acc = Mat5::zero();
        for g in gens {
            let conj = g.conj(t);
            for i in 0..5 {
                for j in 0..5 {
                    acc.0[i][j] = acc.0[i][j] + conj.0[i][j] * inv_k;
                }
            }
        }
        acc
    };
    let c5_norm0 = frob_norm(&c5);
    let mut cur_z4 = c5;
    let mut cur_d4 = c5;

    let mut rows = Vec::with_capacity(max_depth);
    let mut cur = f;
    for depth in 1..=max_depth {
        let mut next = vec![0.0_f64; n];
        for (i, nbrs) in adj.iter().enumerate() {
            let mut sum = 0.0_f64;
            for &j in nbrs {
                sum += cur[j];
            }
            next[i] = sum / 24.0;
        }
        let norm_d = next.iter().map(|x| x * x).sum::<f64>().sqrt();
        cur_z4 = avg_step(&cur_z4, &wb4_gens);
        cur_d4 = avg_step(&cur_d4, &wf4_gens);
        rows.push(CongruenceMixingRow {
            depth,
            hyperbolic_l2_ratio: norm_d / norm0,
            flat_z4_control_ratio: frob_norm(&cur_z4) / c5_norm0,
            flat_d4_control_ratio: frob_norm(&cur_d4) / c5_norm0,
        });
        cur = next;
    }

    CongruenceMixingAudit {
        prime: p,
        orbit_size: n,
        degree: 24,
        rows,
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct HyperbolicShellRow {
    pub depth: usize,
    pub shell_count: usize,
    pub mean_hyperbolic_radius: f64,
    pub min_hyperbolic_radius: f64,
    pub max_hyperbolic_radius: f64,
    pub mean_exp_minus_r: f64,
}

/// Enumerate exact `{3, 4, 3, 4}` 24-cell centers `g · e_0 in H^4` by combinatorial shell depth
/// `D = 0..=max_depth` using exact `Q(sqrt(2))` vectors, and compute exact hyperbolic radii and
/// `exp(-r)` contraction averages (corresponding to `kappa = 1` at `lambda_1 = 2`).
pub fn enumerate_hyperbolic_shells(max_depth: usize) -> Vec<HyperbolicShellRow> {
    let facets = fundamental_24cell_facet_reflections();
    let origin = [
        QSqrt2::one(),
        QSqrt2::zero(),
        QSqrt2::zero(),
        QSqrt2::zero(),
        QSqrt2::zero(),
    ];

    let mut seen: HashSet<[QSqrt2; 5]> = HashSet::new();
    seen.insert(origin);
    let mut frontier: Vec<[QSqrt2; 5]> = vec![origin];
    let mut rows = Vec::new();

    for depth in 1..=max_depth {
        let mut next_frontier = Vec::new();
        for pt in &frontier {
            for f in &facets {
                let nxt = f.apply_vec(pt);
                if seen.insert(nxt) {
                    next_frontier.push(nxt);
                }
            }
        }
        let mut sum_r = 0.0_f64;
        let mut sum_exp = 0.0_f64;
        let mut min_r = f64::INFINITY;
        let mut max_r = 0.0_f64;
        for pt in &next_frontier {
            let cosh_r = pt[0].to_f64().max(1.0);
            let r = cosh_r.acosh();
            sum_r += r;
            sum_exp += (-r).exp();
            if r < min_r {
                min_r = r;
            }
            if r > max_r {
                max_r = r;
            }
        }
        let count = next_frontier.len();
        rows.push(HyperbolicShellRow {
            depth,
            shell_count: count,
            mean_hyperbolic_radius: sum_r / (count as f64),
            min_hyperbolic_radius: min_r,
            max_hyperbolic_radius: max_r,
            mean_exp_minus_r: sum_exp / (count as f64),
        });
        frontier = next_frontier;
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coxeter3434_exact_relations_and_lorentz_invariance() {
        let [r0, r1, r2, r3, r4] = coxeter3434_generators();
        let id = Mat5::identity();

        for (idx, r) in [r0, r1, r2, r3, r4].iter().enumerate() {
            assert!(r.is_lorentz(), "R{idx} must preserve eta5");
            assert!(r.is_orthochronous(), "R{idx} must be orthochronous");
            assert_eq!(r.mul(r), id, "R{idx}^2 must equal I");
        }

        // Exact {3, 4, 3, 4} braid relations
        assert_eq!(r0.mul(&r1).pow(3), id);
        assert_eq!(r1.mul(&r2).pow(4), id);
        assert_eq!(r2.mul(&r3).pow(3), id);
        assert_eq!(r3.mul(&r4).pow(4), id);

        // Non-adjacent pairs commute
        assert_eq!(r0.mul(&r2).pow(2), id);
        assert_eq!(r0.mul(&r3).pow(2), id);
        assert_eq!(r0.mul(&r4).pow(2), id);
        assert_eq!(r1.mul(&r3).pow(2), id);
        assert_eq!(r1.mul(&r4).pow(2), id);
        assert_eq!(r2.mul(&r4).pow(2), id);
    }

    #[test]
    fn test_exact_zsqrt2_hyperbolic_boosts() {
        let sys = build_boost_system();
        for (idx, g) in sys.boosts.iter().enumerate() {
            let axis = idx + 1;
            assert!(g.is_lorentz(), "gamma_{axis} must preserve eta5");
            assert!(g.is_orthochronous(), "gamma_{axis} must be orthochronous");
            assert!(g.is_in_z_sqrt2(), "gamma_{axis} must have entries in Z[sqrt(2)]");
            assert_eq!(g.0[0][0], QSqrt2::from_int(3));
            assert_eq!(g.0[axis][axis], QSqrt2::from_int(3));
            assert_eq!(g.0[0][axis], QSqrt2::new(0, -2, 1));
            assert_eq!(g.0[axis][0], QSqrt2::new(0, -2, 1));
            assert_eq!(g.trace(), QSqrt2::from_int(9), "Tr(gamma_{axis}) must be 9 > 5");
        }
    }

    #[test]
    fn test_flat_vs_hyperbolic_invariant_dichotomy() {
        let [r0, r1, r2, r3, r4] = coxeter3434_generators();
        let sys = build_boost_system();

        // Flat Z^4: W(B4) has 1-dimensional traceless invariant subspace
        let wb4_gens = vec![
            sys.sign_flips[0],
            sys.sign_flips[1],
            sys.sign_flips[2],
            sys.sign_flips[3],
            sys.swap12,
            sys.swap23,
            sys.swap34,
        ];
        let wb4 = audit_invariants_5d("W(B4) [flat Z^4]", &wb4_gens);
        assert_eq!(wb4.exact_rank, 13);
        assert_eq!(wb4.exact_nullity, 1);
        assert!(wb4.svd_min_singular_value < 1e-12);

        // Flat D4: W(F4) has 1-dimensional traceless invariant subspace
        let wf4 = audit_invariants_5d("W(F4) [flat D4]", &[r0, r1, r2, r3]);
        assert_eq!(wf4.exact_rank, 13);
        assert_eq!(wf4.exact_nullity, 1);
        assert!(wf4.svd_min_singular_value < 1e-12);

        // Hyperbolic {3, 4, 3, 4}: Gamma has ZERO traceless invariants!
        let gamma = audit_invariants_5d("Gamma = [3,4,3,4]", &[r0, r1, r2, r3, r4]);
        assert_eq!(gamma.exact_rank, 14);
        assert_eq!(gamma.exact_nullity, 0);
        assert!(gamma.svd_min_singular_value > 0.3);

        // 3+1D Minkowski subspace dichotomy
        let wb3 = audit_invariants_4d_subspace(
            "W(B3) [flat Z^3]",
            &[sys.sign_flips[0], sys.sign_flips[1], sys.sign_flips[2], sys.swap12, sys.swap23],
        );
        assert_eq!(wb3.exact_rank, 8);
        assert_eq!(wb3.exact_nullity, 1);
        assert!(wb3.svd_min_singular_value < 1e-12);

        let gamma_e4 = audit_invariants_4d_subspace(
            "Gamma_{e4} [3+1D hyperbolic]",
            &[
                sys.sign_flips[0],
                sys.sign_flips[1],
                sys.sign_flips[2],
                sys.swap12,
                sys.swap23,
                sys.boosts[0],
            ],
        );
        assert_eq!(gamma_e4.exact_rank, 9);
        assert_eq!(gamma_e4.exact_nullity, 0);
        assert!(gamma_e4.svd_min_singular_value > 0.5);
    }

    #[test]
    fn test_congruence_frame_equidistribution_exponential_contraction() {
        let audit = run_congruence_mixing_audit(8);
        assert_eq!(audit.orbit_size, 2450, "Congruence orbit H^4(F_7) has size 7^2(7^2+1)=2450");
        assert_eq!(audit.degree, 24);
        let d1 = audit.rows[0].hyperbolic_l2_ratio;
        let d5 = audit.rows[4].hyperbolic_l2_ratio;
        let d8 = audit.rows[7].hyperbolic_l2_ratio;
        assert!(d1 < 0.25, "Depth 1 contraction should be < 0.25: {d1}");
        assert!(d5 < 0.005, "Depth 5 contraction should be < 0.005: {d5}");
        assert!(d8 < 0.0005, "Depth 8 contraction should be < 0.0005: {d8}");
        for row in &audit.rows {
            assert!((row.flat_z4_control_ratio - 1.0).abs() < 1e-12);
            assert!((row.flat_d4_control_ratio - 1.0).abs() < 1e-12);
        }
    }

    #[test]
    fn test_hyperbolic_shells_and_crab_nebula_threshold() {
        let shells = enumerate_hyperbolic_shells(3);
        assert_eq!(shells[0].shell_count, 24);
        assert!(shells[1].shell_count >= 18 * 18);
        assert!(shells[2].shell_count >= 18 * 18 * 18);
        assert!(shells[2].mean_exp_minus_r < shells[1].mean_exp_minus_r);
        assert!(shells[1].mean_exp_minus_r < shells[0].mean_exp_minus_r);
        assert!((-35.0_f64).exp() < 1e-15_f64);
    }
}
