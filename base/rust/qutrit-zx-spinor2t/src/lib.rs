#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact binary tetrahedral spinor group `2T in SU(2)`, its 2:1 double cover onto
//! `A_4 in SO(3)`, and exact qutrit Weyl-Heisenberg, Clifford, and ZX-calculus algebra
//! over both exact Eisenstein integers `Z[omega]` and `Complex64`.
//!
//! Pure standard-library Rust with zero external dependencies and zero randomness.

use std::collections::BTreeSet;
use std::ops::{Add, Mul, Neg, Sub};

/// Minimal zero-dependency 64-bit complex number.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Complex64 {
    pub re: f64,
    pub im: f64,
}

impl Complex64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };
    pub const I: Self = Self { re: 0.0, im: 1.0 };

    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub fn from_polar(r: f64, theta: f64) -> Self {
        Self {
            re: r * theta.cos(),
            im: r * theta.sin(),
        }
    }

    #[inline]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }

    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

impl Add for Complex64 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(self.re + rhs.re, self.im + rhs.im)
    }
}

impl Sub for Complex64 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self::new(self.re - rhs.re, self.im - rhs.im)
    }
}

impl Mul for Complex64 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self::new(
            self.re * rhs.re - self.im * rhs.im,
            self.re * rhs.im + self.im * rhs.re,
        )
    }
}

impl Neg for Complex64 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self::new(-self.re, -self.im)
    }
}

/// Exact Eisenstein integer `a + b * omega` in `Z[omega]` where `omega^2 + omega + 1 = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Eisenstein {
    pub a: i64,
    pub b: i64,
}

impl Eisenstein {
    pub const ZERO: Self = Self { a: 0, b: 0 };
    pub const ONE: Self = Self { a: 1, b: 0 };
    pub const OMEGA: Self = Self { a: 0, b: 1 };
    pub const OMEGA2: Self = Self { a: -1, b: -1 };

    #[inline]
    pub const fn new(a: i64, b: i64) -> Self {
        Self { a, b }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        // (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w using w^2 = -1 - w.
        Self {
            a: self.a * rhs.a - self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a - self.b * rhs.b,
        }
    }

    #[inline]
    pub const fn conj(self) -> Self {
        // conj(a + b w) = a + b w^2 = (a - b) - b w.
        Self {
            a: self.a - self.b,
            b: -self.b,
        }
    }

    #[inline]
    pub const fn scale(self, k: i64) -> Self {
        Self {
            a: k * self.a,
            b: k * self.b,
        }
    }

    /// Returns `omega^(k mod 3)` exactly in `Z[omega]`.
    pub const fn omega_pow(k: i64) -> Self {
        match k.rem_euclid(3) {
            0 => Self::ONE,
            1 => Self::OMEGA,
            _ => Self::OMEGA2,
        }
    }

    /// Converts to `Complex64` using `omega = -1/2 + i * sqrt(3)/2`.
    pub fn to_complex(self) -> Complex64 {
        let half = 0.5_f64;
        let s3h = 3.0_f64.sqrt() * 0.5;
        Complex64::new(
            (self.a as f64) - (self.b as f64) * half,
            (self.b as f64) * s3h,
        )
    }
}

/// Exact doubled Hurwitz unit quaternion `2 q = (a, b, c, d)` representing
/// `(a + b i + c j + d k) / 2` in the 24-element binary tetrahedral group `2T in SU(2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Hurwitz2T {
    pub a: i8,
    pub b: i8,
    pub c: i8,
    pub d: i8,
}

impl Hurwitz2T {
    pub const ONE: Self = Self {
        a: 2,
        b: 0,
        c: 0,
        d: 0,
    };
    pub const NEG_ONE: Self = Self {
        a: -2,
        b: 0,
        c: 0,
        d: 0,
    };
    /// Canonical order-6 spinor generator `g = (1 + i + j + k) / 2` (`g^3 = -1`, `g^6 = +1`).
    pub const SPINOR_GEN: Self = Self {
        a: 1,
        b: 1,
        c: 1,
        d: 1,
    };

    #[inline]
    pub const fn new(a: i8, b: i8, c: i8, d: i8) -> Self {
        Self { a, b, c, d }
    }

    /// Scaled squared norm `4 |q|^2 = a^2 + b^2 + c^2 + d^2` (equals `4` for every element of `2T`).
    #[inline]
    pub const fn norm4(self) -> i32 {
        let a = self.a as i32;
        let b = self.b as i32;
        let c = self.c as i32;
        let d = self.d as i32;
        a * a + b * b + c * c + d * d
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
            c: -self.c,
            d: -self.d,
        }
    }

    /// Exact inverse `q^{-1} = conj(q)` for unit Hurwitz quaternions.
    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            a: self.a,
            b: -self.b,
            c: -self.c,
            d: -self.d,
        }
    }

    /// Exact Hurwitz unit multiplication `2 (p q) = ((2 p) (2 q)) / 2`.
    pub const fn mul(self, rhs: Self) -> Self {
        let (a1, b1, c1, d1) = (self.a as i32, self.b as i32, self.c as i32, self.d as i32);
        let (a2, b2, c2, d2) = (rhs.a as i32, rhs.b as i32, rhs.c as i32, rhs.d as i32);
        let ra = a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2;
        let rb = a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2;
        let rc = a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2;
        let rd = a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2;
        assert!(ra % 2 == 0 && rb % 2 == 0 && rc % 2 == 0 && rd % 2 == 0);
        Self {
            a: (ra / 2) as i8,
            b: (rb / 2) as i8,
            c: (rc / 2) as i8,
            d: (rd / 2) as i8,
        }
    }

    /// Exact non-negative integer power `q^n` in `2T`.
    pub fn pow(self, n: u32) -> Self {
        let mut acc = Self::ONE;
        for _ in 0..n {
            acc = acc.mul(self);
        }
        acc
    }

    /// Multiplicative order of `self` in `2T` (divides 24).
    pub fn order(self) -> u32 {
        let mut cur = self;
        for k in 1..=24 {
            if cur == Self::ONE {
                return k;
            }
            cur = cur.mul(self);
        }
        unreachable!("every element of 2T has order dividing 24")
    }

    /// Faithful `SU(2)` 2x2 unitary matrix representation:
    /// `U(a, b, c, d) = (1/2) [[a + i b, c + i d], [-c + i d, a - i b]]`.
    pub fn to_su2(self) -> [[Complex64; 2]; 2] {
        let a = (self.a as f64) * 0.5;
        let b = (self.b as f64) * 0.5;
        let c = (self.c as f64) * 0.5;
        let d = (self.d as f64) * 0.5;
        [
            [Complex64::new(a, b), Complex64::new(c, d)],
            [Complex64::new(-c, d), Complex64::new(a, -b)],
        ]
    }

    /// Exact `2:1` double-cover image in `A_4 subset SO(3, Z)` acting on pure imaginary
    /// quaternions by conjugation `v -> q v q^{-1}` (`R(-q) = R(q)`).
    pub fn to_so3_int(self) -> [[i8; 3]; 3] {
        let basis = [
            Self::new(0, 2, 0, 0),
            Self::new(0, 0, 2, 0),
            Self::new(0, 0, 0, 2),
        ];
        let inv = self.conj();
        let mut mat = [[0_i8; 3]; 3];
        for (col, &e_col) in basis.iter().enumerate() {
            let img = self.mul(e_col).mul(inv);
            assert_eq!(img.a, 0, "conjugation preserves pure imaginary subspace");
            assert!(img.b % 2 == 0 && img.c % 2 == 0 && img.d % 2 == 0);
            mat[0][col] = img.b / 2;
            mat[1][col] = img.c / 2;
            mat[2][col] = img.d / 2;
        }
        mat
    }
}

/// Generates all 24 elements of `2T in SU(2)`: 8 `Q_8` axial units + 16 half-integer Hurwitz units.
pub fn binary_tetrahedral_24() -> Vec<Hurwitz2T> {
    let mut group = Vec::with_capacity(24);
    // 8 axial Q_8 units
    group.push(Hurwitz2T::new(2, 0, 0, 0));
    group.push(Hurwitz2T::new(-2, 0, 0, 0));
    group.push(Hurwitz2T::new(0, 2, 0, 0));
    group.push(Hurwitz2T::new(0, -2, 0, 0));
    group.push(Hurwitz2T::new(0, 0, 2, 0));
    group.push(Hurwitz2T::new(0, 0, -2, 0));
    group.push(Hurwitz2T::new(0, 0, 0, 2));
    group.push(Hurwitz2T::new(0, 0, 0, -2));
    // 16 half-integer Hurwitz units
    for &a in &[1_i8, -1_i8] {
        for &b in &[1_i8, -1_i8] {
            for &c in &[1_i8, -1_i8] {
                for &d in &[1_i8, -1_i8] {
                    group.push(Hurwitz2T::new(a, b, c, d));
                }
            }
        }
    }
    group
}

/// Multiplies two `2 x 2` complex matrices.
pub fn mat2_mul(a: [[Complex64; 2]; 2], b: [[Complex64; 2]; 2]) -> [[Complex64; 2]; 2] {
    let mut out = [[Complex64::ZERO; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            out[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j];
        }
    }
    out
}

/// Multiplies two `3 x 3` integer rotation matrices.
pub fn mat3_i8_mul(a: [[i8; 3]; 3], b: [[i8; 3]; 3]) -> [[i8; 3]; 3] {
    let mut out = [[0_i8; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut sum = 0_i32;
            for k in 0..3 {
                sum += (a[i][k] as i32) * (b[k][j] as i32);
            }
            out[i][j] = sum as i8;
        }
    }
    out
}

/// Determinant of a `3 x 3` integer matrix.
pub fn mat3_i8_det(m: [[i8; 3]; 3]) -> i32 {
    let g = |r: usize, c: usize| m[r][c] as i32;
    g(0, 0) * (g(1, 1) * g(2, 2) - g(1, 2) * g(2, 1))
        - g(0, 1) * (g(1, 0) * g(2, 2) - g(1, 2) * g(2, 0))
        + g(0, 2) * (g(1, 0) * g(2, 1) - g(1, 1) * g(2, 0))
}

/// Exact `3 x 3` matrix over `Z[omega]` for exact qutrit Weyl-Heisenberg and Clifford proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mat3E(pub [[Eisenstein; 3]; 3]);

impl Mat3E {
    pub fn identity() -> Self {
        let mut m = [[Eisenstein::ZERO; 3]; 3];
        m[0][0] = Eisenstein::ONE;
        m[1][1] = Eisenstein::ONE;
        m[2][2] = Eisenstein::ONE;
        Self(m)
    }

    pub fn mul(self, rhs: Self) -> Self {
        let mut out = [[Eisenstein::ZERO; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                let mut acc = Eisenstein::ZERO;
                for k in 0..3 {
                    acc = acc.add(self.0[i][k].mul(rhs.0[k][j]));
                }
                out[i][j] = acc;
            }
        }
        Self(out)
    }

    pub fn dagger(self) -> Self {
        let mut out = [[Eisenstein::ZERO; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                out[i][j] = self.0[j][i].conj();
            }
        }
        Self(out)
    }

    pub fn scale(self, s: Eisenstein) -> Self {
        let mut out = [[Eisenstein::ZERO; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                out[i][j] = s.mul(self.0[i][j]);
            }
        }
        Self(out)
    }

    pub fn pow(self, n: u32) -> Self {
        let mut acc = Self::identity();
        for _ in 0..n {
            acc = acc.mul(self);
        }
        acc
    }

    /// Exact qutrit cyclic shift `X |k> = |k + 1 mod 3>`.
    pub fn qutrit_x() -> Self {
        let z = Eisenstein::ZERO;
        let o = Eisenstein::ONE;
        Self([[z, z, o], [o, z, z], [z, o, z]])
    }

    /// Exact qutrit clock gate `Z = diag(1, omega, omega^2)`.
    pub fn qutrit_z() -> Self {
        let z = Eisenstein::ZERO;
        Self([
            [Eisenstein::ONE, z, z],
            [z, Eisenstein::OMEGA, z],
            [z, z, Eisenstein::OMEGA2],
        ])
    }

    /// Exact unnormalized qutrit Fourier matrix `H3[j, k] = omega^(j * k)` (`H3 H3^dagger = 3 I`).
    pub fn qutrit_h3_raw() -> Self {
        let mut m = [[Eisenstein::ZERO; 3]; 3];
        for (j, row) in m.iter_mut().enumerate() {
            for (k, entry) in row.iter_mut().enumerate() {
                *entry = Eisenstein::omega_pow((j * k) as i64);
            }
        }
        Self(m)
    }

    /// Exact qutrit Clifford phase gate `S3 = diag(1, 1, omega)` satisfying `S3 X S3^dagger = X Z`.
    pub fn qutrit_s3() -> Self {
        let z = Eisenstein::ZERO;
        Self([
            [Eisenstein::ONE, z, z],
            [z, Eisenstein::ONE, z],
            [z, z, Eisenstein::OMEGA],
        ])
    }

    pub fn to_cmat(self) -> CMat {
        let mut entries = Vec::with_capacity(9);
        for row in &self.0 {
            for &val in row {
                entries.push(val.to_complex());
            }
        }
        CMat {
            rows: 3,
            cols: 3,
            entries,
        }
    }
}

/// General dense rectangular complex matrix for qutrit Clifford circuits and ZX-calculus spiders.
#[derive(Clone, Debug)]
pub struct CMat {
    pub rows: usize,
    pub cols: usize,
    pub entries: Vec<Complex64>,
}

impl CMat {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            entries: vec![Complex64::ZERO; rows * cols],
        }
    }

    pub fn identity(dim: usize) -> Self {
        let mut m = Self::zeros(dim, dim);
        for i in 0..dim {
            m.set(i, i, Complex64::ONE);
        }
        m
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> Complex64 {
        self.entries[r * self.cols + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, val: Complex64) {
        self.entries[r * self.cols + c] = val;
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.cols, rhs.rows, "matrix dimensions must align");
        let mut out = Self::zeros(self.rows, rhs.cols);
        for r in 0..self.rows {
            for k in 0..self.cols {
                let lhs_val = self.get(r, k);
                if lhs_val.norm_sq() > 0.0 {
                    for c in 0..rhs.cols {
                        let idx = r * rhs.cols + c;
                        out.entries[idx] = out.entries[idx] + lhs_val * rhs.get(k, c);
                    }
                }
            }
        }
        out
    }

    pub fn dagger(&self) -> Self {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(c, r, self.get(r, c).conj());
            }
        }
        out
    }

    pub fn scale(&self, factor: Complex64) -> Self {
        Self {
            rows: self.rows,
            cols: self.cols,
            entries: self.entries.iter().map(|&v| v * factor).collect(),
        }
    }

    /// Kronecker tensor product `self (x) rhs`.
    pub fn kron(&self, rhs: &Self) -> Self {
        let mut out = Self::zeros(self.rows * rhs.rows, self.cols * rhs.cols);
        for r1 in 0..self.rows {
            for c1 in 0..self.cols {
                let a = self.get(r1, c1);
                for r2 in 0..rhs.rows {
                    for c2 in 0..rhs.cols {
                        out.set(r1 * rhs.rows + r2, c1 * rhs.cols + c2, a * rhs.get(r2, c2));
                    }
                }
            }
        }
        out
    }

    /// Applies the matrix to a column state vector.
    pub fn apply(&self, vec: &[Complex64]) -> Vec<Complex64> {
        assert_eq!(self.cols, vec.len(), "vector dimension mismatch");
        let mut out = vec![Complex64::ZERO; self.rows];
        for (r, slot) in out.iter_mut().enumerate() {
            let mut acc = Complex64::ZERO;
            for (c, &v) in vec.iter().enumerate() {
                acc = acc + self.get(r, c) * v;
            }
            *slot = acc;
        }
        out
    }

    /// Maximum entrywise difference `max_{r,c} |self[r,c] - other[r,c]|`.
    pub fn max_abs_diff(&self, other: &Self) -> f64 {
        assert_eq!(self.rows, other.rows);
        assert_eq!(self.cols, other.cols);
        self.entries
            .iter()
            .zip(other.entries.iter())
            .map(|(&a, &b)| (a - b).norm())
            .fold(0.0_f64, f64::max)
    }
}

/// Normalized qutrit unitary Fourier / Hadamard gate `H_3 = (1/sqrt(3)) [omega^{j k}]`.
pub fn qutrit_h3() -> CMat {
    Mat3E::qutrit_h3_raw()
        .to_cmat()
        .scale(Complex64::new(1.0 / 3.0_f64.sqrt(), 0.0))
}

/// Qutrit shift gate `X` as a `3 x 3` `CMat`.
pub fn qutrit_x() -> CMat {
    Mat3E::qutrit_x().to_cmat()
}

/// Qutrit clock gate `Z` as a `3 x 3` `CMat`.
pub fn qutrit_z() -> CMat {
    Mat3E::qutrit_z().to_cmat()
}

/// Qutrit Clifford phase gate `S_3 = diag(1, 1, omega)` as a `3 x 3` `CMat`.
pub fn qutrit_s3() -> CMat {
    Mat3E::qutrit_s3().to_cmat()
}

/// Two-qutrit controlled-addition Clifford gate `CX_3 |a, b> = |a, (a + b) mod 3>` (`9 x 9`).
pub fn qutrit_cx3() -> CMat {
    let mut m = CMat::zeros(9, 9);
    for a in 0..3 {
        for b in 0..3 {
            let col = a * 3 + b;
            let row = a * 3 + ((a + b) % 3);
            m.set(row, col, Complex64::ONE);
        }
    }
    m
}

/// Helper: `3^n`.
fn pow3(n: usize) -> usize {
    let mut acc = 1;
    for _ in 0..n {
        acc *= 3;
    }
    acc
}

/// Helper: uniform basis index `(d, d, ..., d)` in base 3 for `n` qutrits.
fn uniform_ket_index(n: usize, digit: usize) -> usize {
    let mut acc = 0;
    for _ in 0..n {
        acc = acc * 3 + digit;
    }
    acc
}

/// Helper: tensor power `op^{otimes n}` (`n >= 0`).
fn kron_pow(op: &CMat, n: usize) -> CMat {
    let mut acc = CMat::identity(1);
    for _ in 0..n {
        acc = acc.kron(op);
    }
    acc
}

/// Qutrit ZX-calculus Z-spider with `inputs` input legs, `outputs` output legs,
/// and phase pair `(alpha1, alpha2)`:
/// `Z_m^n(a1, a2) = |0>^n<0|^m + e^{i a1} |1>^n<1|^m + e^{i a2} |2>^n<2|^m`.
pub fn zx_z_spider(inputs: usize, outputs: usize, alpha1: f64, alpha2: f64) -> CMat {
    let rows = pow3(outputs);
    let cols = pow3(inputs);
    let mut m = CMat::zeros(rows, cols);
    let phases = [
        Complex64::ONE,
        Complex64::from_polar(1.0, alpha1),
        Complex64::from_polar(1.0, alpha2),
    ];
    for (digit, &phase) in phases.iter().enumerate() {
        let r = uniform_ket_index(outputs, digit);
        let c = uniform_ket_index(inputs, digit);
        m.set(r, c, phase);
    }
    m
}

/// Qutrit ZX-calculus X-spider with `inputs` input legs, `outputs` output legs,
/// and phase pair `(alpha1, alpha2)`:
/// `X_m^n(a1, a2) = (H_3^dagger)^{otimes n} Z_m^n(a1, a2) (H_3)^{otimes m}`.
pub fn zx_x_spider(inputs: usize, outputs: usize, alpha1: f64, alpha2: f64) -> CMat {
    let h = qutrit_h3();
    let h_dag = h.dagger();
    let z = zx_z_spider(inputs, outputs, alpha1, alpha2);
    let left = kron_pow(&h_dag, outputs);
    let right = kron_pow(&h, inputs);
    left.mul(&z).mul(&right)
}

/// 4-qutrit middle-wire swap `I (x) SWAP (x) I` (`81 x 81`) used in the ZX bialgebra rewrite law.
pub fn middle_swap_4qutrit() -> CMat {
    let mut m = CMat::zeros(81, 81);
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                for d in 0..3 {
                    let col = ((a * 3 + b) * 3 + c) * 3 + d;
                    let row = ((a * 3 + c) * 3 + b) * 3 + d;
                    m.set(row, col, Complex64::ONE);
                }
            }
        }
    }
    m
}

/// Constructs the canonical 2-qutrit Bell state `|Phi_00> = (|00> + |11> + |22>) / sqrt(3)`
/// via the Clifford circuit `CX_3 (H_3 (x) I) |00>`.
pub fn qutrit_bell_state() -> Vec<Complex64> {
    let mut ket00 = vec![Complex64::ZERO; 9];
    ket00[0] = Complex64::ONE;
    let h_i = qutrit_h3().kron(&CMat::identity(3));
    let cx = qutrit_cx3();
    cx.apply(&h_i.apply(&ket00))
}

/// Hermitian inner product `<u | v> = sum_k conj(u_k) * v_k`.
pub fn inner_product(u: &[Complex64], v: &[Complex64]) -> Complex64 {
    assert_eq!(u.len(), v.len());
    let mut acc = Complex64::ZERO;
    for (&a, &b) in u.iter().zip(v.iter()) {
        acc = acc + a.conj() * b;
    }
    acc
}

/// Checks the `2:1` double cover `2T -> A_4 in SO(3)` and returns `(group_size, a4_image_size, kernel_size)`.
pub fn verify_2t_double_cover() -> (usize, usize, usize) {
    let group = binary_tetrahedral_24();
    let mut images = BTreeSet::new();
    let mut kernel_count = 0_usize;
    let id3 = [[1_i8, 0, 0], [0, 1, 0], [0, 0, 1]];
    for &q in &group {
        let r = q.to_so3_int();
        if r == id3 {
            kernel_count += 1;
        }
        images.insert(r);
    }
    (group.len(), images.len(), kernel_count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn binary_tetrahedral_group_closure_all_576_products() {
        let group = binary_tetrahedral_24();
        assert_eq!(group.len(), 24);
        let set: BTreeSet<Hurwitz2T> = group.iter().copied().collect();
        assert_eq!(set.len(), 24);

        let mut count = 0_usize;
        for &x in &group {
            assert_eq!(x.norm4(), 4);
            assert!(set.contains(&x.conj()));
            assert_eq!(x.mul(x.conj()), Hurwitz2T::ONE);
            assert_eq!(x.conj().mul(x), Hurwitz2T::ONE);
            for &y in &group {
                let prod = x.mul(y);
                assert!(set.contains(&prod), "product must stay inside 2T");
                count += 1;
            }
        }
        assert_eq!(count, 576);
    }

    #[test]
    fn spinor_720_degree_sign_flip_and_return() {
        let g = Hurwitz2T::SPINOR_GEN;
        assert_eq!(g.norm4(), 4);
        assert_eq!(g.pow(2), Hurwitz2T::new(-1, 1, 1, 1));
        assert_eq!(g.pow(3), Hurwitz2T::NEG_ONE);
        assert_eq!(g.pow(6), Hurwitz2T::ONE);
        assert_eq!(g.order(), 6);

        // In SO(3), the image R(g) has order 3 (360 degrees = I in SO(3), -I in SU(2)).
        let r = g.to_so3_int();
        let r2 = mat3_i8_mul(r, r);
        let r3 = mat3_i8_mul(r2, r);
        let id3 = [[1_i8, 0, 0], [0, 1, 0], [0, 0, 1]];
        assert_ne!(r, id3);
        assert_eq!(r3, id3);
    }

    #[test]
    fn double_cover_2t_onto_a4_is_exact_two_to_one_homomorphism() {
        let (g_len, img_len, ker_len) = verify_2t_double_cover();
        assert_eq!(g_len, 24);
        assert_eq!(img_len, 12);
        assert_eq!(ker_len, 2);

        let group = binary_tetrahedral_24();
        for &p in &group {
            let rp = p.to_so3_int();
            assert_eq!(mat3_i8_det(rp), 1);
            assert_eq!(p.neg().to_so3_int(), rp);
            for &q in &group {
                let rq = q.to_so3_int();
                assert_eq!(p.mul(q).to_so3_int(), mat3_i8_mul(rp, rq));
            }
        }
    }

    #[test]
    fn su2_representation_is_faithful_unitary_homomorphism() {
        let group = binary_tetrahedral_24();
        let id2 = [[Complex64::ONE, Complex64::ZERO], [Complex64::ZERO, Complex64::ONE]];
        for &p in &group {
            let up = p.to_su2();
            // Check det = 1
            let det = up[0][0] * up[1][1] - up[0][1] * up[1][0];
            assert!((det - Complex64::ONE).norm() < 1e-14);
            // Check U^dagger U = I
            let up_dag = [
                [up[0][0].conj(), up[1][0].conj()],
                [up[0][1].conj(), up[1][1].conj()],
            ];
            let prod = mat2_mul(up_dag, up);
            for i in 0..2 {
                for j in 0..2 {
                    assert!((prod[i][j] - id2[i][j]).norm() < 1e-14);
                }
            }
            for &q in &group {
                let lhs = p.mul(q).to_su2();
                let rhs = mat2_mul(up, q.to_su2());
                for i in 0..2 {
                    for j in 0..2 {
                        assert!((lhs[i][j] - rhs[i][j]).norm() < 1e-14);
                    }
                }
            }
        }
        // Check SU(2) spinor matrix g^3 = -I, g^6 = +I
        let ug = Hurwitz2T::SPINOR_GEN.to_su2();
        let ug2 = mat2_mul(ug, ug);
        let ug3 = mat2_mul(ug2, ug);
        let ug6 = mat2_mul(ug3, ug3);
        for i in 0..2 {
            for j in 0..2 {
                assert!((ug3[i][j] + id2[i][j]).norm() < 1e-14);
                assert!((ug6[i][j] - id2[i][j]).norm() < 1e-14);
            }
        }
    }

    #[test]
    fn exact_eisenstein_qutrit_weyl_and_fourier_identities() {
        let x = Mat3E::qutrit_x();
        let z = Mat3E::qutrit_z();
        let h = Mat3E::qutrit_h3_raw();
        let id = Mat3E::identity();

        assert_eq!(x.pow(3), id);
        assert_eq!(z.pow(3), id);
        // Weyl commutation Z X = omega X Z
        assert_eq!(z.mul(x), x.mul(z).scale(Eisenstein::OMEGA));
        // Unitarity up to 3: H3 H3^dagger = 3 I
        assert_eq!(h.mul(h.dagger()), id.scale(Eisenstein::new(3, 0)));
        // Exact ZX color change: H3 X H3^dagger = 3 Z
        assert_eq!(h.mul(x).mul(h.dagger()), z.scale(Eisenstein::new(3, 0)));
        // Exact Fourier involution: H3^4 = 9 I
        assert_eq!(h.pow(4), id.scale(Eisenstein::new(9, 0)));
    }

    #[test]
    fn exact_eisenstein_qutrit_phase_gate_s3_clifford_action() {
        let x = Mat3E::qutrit_x();
        let z = Mat3E::qutrit_z();
        let s = Mat3E::qutrit_s3();
        let id = Mat3E::identity();

        assert_eq!(s.pow(3), id);
        assert_eq!(s.mul(s.dagger()), id);
        assert_eq!(s.mul(z).mul(s.dagger()), z);
        assert_eq!(s.mul(x).mul(s.dagger()), x.mul(z));
    }

    #[test]
    fn complex_qutrit_color_change_and_fourier_order4() {
        let x = qutrit_x();
        let z = qutrit_z();
        let h = qutrit_h3();
        let h_dag = h.dagger();
        let id3 = CMat::identity(3);

        // H_3 X H_3^dagger = Z
        assert!(h.mul(&x).mul(&h_dag).max_abs_diff(&z) < 1e-13);
        // H_3^dagger Z H_3 = X
        assert!(h_dag.mul(&z).mul(&h).max_abs_diff(&x) < 1e-13);
        // H_3^4 = I
        let h2 = h.mul(&h);
        let h4 = h2.mul(&h2);
        assert!(h4.max_abs_diff(&id3) < 1e-13);
        // Z X = omega X Z over Complex64
        let omega = Eisenstein::OMEGA.to_complex();
        assert!(z.mul(&x).max_abs_diff(&x.mul(&z).scale(omega)) < 1e-13);
    }

    #[test]
    fn zx_spider_fusion_z_and_x_single_and_multileg() {
        let a1 = 0.7;
        let a2 = -1.3;
        let b1 = 1.1;
        let b2 = 0.4;

        // 1-to-1 Z-spider fusion: Z(a) o Z(b) = Z(a + b)
        let za = zx_z_spider(1, 1, a1, a2);
        let zb = zx_z_spider(1, 1, b1, b2);
        let zab = zx_z_spider(1, 1, a1 + b1, a2 + b2);
        assert!(za.mul(&zb).max_abs_diff(&zab) < 1e-13);

        // 1-to-1 X-spider fusion: X(a) o X(b) = X(a + b)
        let xa = zx_x_spider(1, 1, a1, a2);
        let xb = zx_x_spider(1, 1, b1, b2);
        let xab = zx_x_spider(1, 1, a1 + b1, a2 + b2);
        assert!(xa.mul(&xb).max_abs_diff(&xab) < 1e-13);

        // Multi-leg spider fusion: Z_2^1(a) o Z_1^2(b) = Z_1^1(a + b)
        let z_merge = zx_z_spider(2, 1, a1, a2);
        let z_copy = zx_z_spider(1, 2, b1, b2);
        assert!(z_merge.mul(&z_copy).max_abs_diff(&zab) < 1e-13);

        // General color change on arbitrary Z/X spider phase: H_3 X(a) H_3^dagger = Z(a)
        let h = qutrit_h3();
        assert!(h.mul(&xa).mul(&h.dagger()).max_abs_diff(&za) < 1e-13);
    }

    #[test]
    fn zx_bialgebra_rewrite_law_holds_exactly() {
        // Bialgebra law in qutrit ZX:
        // (1/sqrt(3)) * (Z_1^2(0,0) o X_2^1(0,0)) = (X_2^1(0,0) (x) X_2^1(0,0)) o SWAP_{2,3} o (Z_1^2(0,0) (x) Z_1^2(0,0))
        let z_copy = zx_z_spider(1, 2, 0.0, 0.0);
        let x_merge = zx_x_spider(2, 1, 0.0, 0.0);

        let lhs = z_copy
            .mul(&x_merge)
            .scale(Complex64::new(1.0 / 3.0_f64.sqrt(), 0.0));
        let rhs = x_merge
            .kron(&x_merge)
            .mul(&middle_swap_4qutrit())
            .mul(&z_copy.kron(&z_copy));
        assert!(lhs.max_abs_diff(&rhs) < 1e-13);
    }

    #[test]
    fn two_qutrit_cx3_clifford_conjugation_laws() {
        let cx = qutrit_cx3();
        let cx_dag = cx.dagger();
        let id3 = CMat::identity(3);
        let id9 = CMat::identity(9);
        let x = qutrit_x();
        let z = qutrit_z();

        // CX_3^3 = I_9 and unitarity
        assert!(cx.mul(&cx).mul(&cx).max_abs_diff(&id9) < 1e-14);
        assert!(cx.mul(&cx_dag).max_abs_diff(&id9) < 1e-14);

        // CX (X (x) I) CX^dagger = X (x) X
        let x_i = x.kron(&id3);
        let x_x = x.kron(&x);
        assert!(cx.mul(&x_i).mul(&cx_dag).max_abs_diff(&x_x) < 1e-14);

        // CX (I (x) X) CX^dagger = I (x) X
        let i_x = id3.kron(&x);
        assert!(cx.mul(&i_x).mul(&cx_dag).max_abs_diff(&i_x) < 1e-14);

        // CX (Z (x) I) CX^dagger = Z (x) I
        let z_i = z.kron(&id3);
        assert!(cx.mul(&z_i).mul(&cx_dag).max_abs_diff(&z_i) < 1e-14);

        // CX (I (x) Z) CX^dagger = Z^dagger (x) Z
        let i_z = id3.kron(&z);
        let zdag_z = z.dagger().kron(&z);
        assert!(cx.mul(&i_z).mul(&cx_dag).max_abs_diff(&zdag_z) < 1e-13);
    }

    #[test]
    fn two_qutrit_bell_state_stabilizers_and_9_state_orthonormal_basis() {
        let bell = qutrit_bell_state();
        let inv_s3 = 1.0 / 3.0_f64.sqrt();
        for i in 0..3 {
            for j in 0..3 {
                let want = if i == j {
                    Complex64::new(inv_s3, 0.0)
                } else {
                    Complex64::ZERO
                };
                assert!((bell[i * 3 + j] - want).norm() < 1e-13);
            }
        }

        // Verify Bell state is simultaneous +1 eigenstate of X (x) X and Z (x) Z^dagger.
        let x = qutrit_x();
        let z = qutrit_z();
        let stab1 = x.kron(&x);
        let stab2 = z.kron(&z.dagger());
        let s1_bell = stab1.apply(&bell);
        let s2_bell = stab2.apply(&bell);
        for k in 0..9 {
            assert!((s1_bell[k] - bell[k]).norm() < 1e-13);
            assert!((s2_bell[k] - bell[k]).norm() < 1e-13);
        }

        // Verify all 9 generalized qutrit Bell states (Z^a X^b (x) I) |Phi_00> are orthonormal.
        let id3 = CMat::identity(3);
        let mut basis = Vec::with_capacity(9);
        for a in 0..3 {
            let mut za = CMat::identity(3);
            for _ in 0..a {
                za = za.mul(&z);
            }
            for b in 0..3 {
                let mut xb = CMat::identity(3);
                for _ in 0..b {
                    xb = xb.mul(&x);
                }
                let op = za.mul(&xb).kron(&id3);
                basis.push(op.apply(&bell));
            }
        }
        for i in 0..9 {
            for j in 0..9 {
                let ip = inner_product(&basis[i], &basis[j]);
                let want = if i == j {
                    Complex64::ONE
                } else {
                    Complex64::ZERO
                };
                assert!((ip - want).norm() < 1e-13);
            }
        }
    }

    #[test]
    fn zx_weyl_gates_match_spiders_at_canonical_phases() {
        let two_pi_3 = 2.0 * PI / 3.0;
        let four_pi_3 = 4.0 * PI / 3.0;
        assert!(zx_z_spider(1, 1, two_pi_3, four_pi_3).max_abs_diff(&qutrit_z()) < 1e-13);
        assert!(zx_x_spider(1, 1, two_pi_3, four_pi_3).max_abs_diff(&qutrit_x()) < 1e-13);
        assert!(zx_z_spider(1, 1, 0.0, two_pi_3).max_abs_diff(&qutrit_s3()) < 1e-13);
    }
}
