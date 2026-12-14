//! Exact arbitrary-precision arithmetic in the unified conductor-360 cyclotomic ring
//! `Z[zeta_360]` and its localization `Z[zeta_360][1/30]`, modulo the 7-term sparse
//! cyclotomic polynomial:
//!
//!   Phi_360(x) = Phi_30(x^12) = x^96 + x^84 - x^60 - x^48 - x^36 + x^12 + 1
//!
//! Covers simultaneously:
//! - `zeta_9 = x^40` (`Phi_9(zeta_9) = 0`),
//! - `i = x^90` (`i^2 + 1 = 0`),
//! - `sqrt(2) = x^45 + x^315` (`(sqrt(2))^2 = 2`),
//! - `sqrt(3) = x^30 + x^330` (`(sqrt(3))^2 = 3`),
//! - `sqrt(5) = 1 + 2(x^72 + x^288)` (`(sqrt(5))^2 = 5`),
//! - `phi = (1 + sqrt(5)) / 2 = 1 + x^72 + x^288` (`phi^2 - phi - 1 = 0`).

use num_bigint::BigInt;
use num_complex::Complex64;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;
use std::f64::consts::PI;

pub const DEGREE_360: usize = 96;

/// Exact element `sum_{k=0}^{95} coeffs[k] * zeta_360^k` in `Z[zeta_360]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cyc360Int {
    pub coeffs: [BigInt; DEGREE_360],
}

impl Cyc360Int {
    pub fn zero() -> Self {
        Self {
            coeffs: std::array::from_fn(|_| BigInt::zero()),
        }
    }

    pub fn from_int(value: i64) -> Self {
        let mut out = Self::zero();
        out.coeffs[0] = BigInt::from(value);
        out
    }

    pub fn one() -> Self {
        Self::from_int(1)
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(BigInt::is_zero)
    }

    pub fn nonzero_count(&self) -> usize {
        self.coeffs.iter().filter(|c| !c.is_zero()).count()
    }

    pub fn max_bit_length(&self) -> u64 {
        self.coeffs.iter().map(|c| c.bits()).max().unwrap_or(0)
    }

    /// Reduces a raw polynomial `raw` modulo `Phi_360(x) = x^96 + x^84 - x^60 - x^48 - x^36 + x^12 + 1`.
    fn reduce_raw(mut raw: Vec<BigInt>) -> Self {
        if raw.len() > DEGREE_360 {
            for k in (DEGREE_360..raw.len()).rev() {
                if !raw[k].is_zero() {
                    let c = std::mem::take(&mut raw[k]);
                    raw[k - 12] -= &c;
                    raw[k - 36] += &c;
                    raw[k - 48] += &c;
                    raw[k - 60] += &c;
                    raw[k - 84] -= &c;
                    raw[k - 96] -= &c;
                }
            }
        }
        let coeffs = std::array::from_fn(|i| {
            if i < raw.len() {
                std::mem::take(&mut raw[i])
            } else {
                BigInt::zero()
            }
        });
        Self { coeffs }
    }

    /// Returns `zeta_360^k` reduced canonically modulo `Phi_360(x)`.
    pub fn pow_zeta(k: i32) -> Self {
        let mut r = k.rem_euclid(360) as usize;
        let sign = if r >= 180 {
            r -= 180;
            -1i64
        } else {
            1i64
        };
        let mut raw = vec![BigInt::zero(); r.max(DEGREE_360 - 1) + 1];
        raw[r] = BigInt::from(sign);
        Self::reduce_raw(raw)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            coeffs: std::array::from_fn(|i| &self.coeffs[i] + &rhs.coeffs[i]),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            coeffs: std::array::from_fn(|i| &self.coeffs[i] - &rhs.coeffs[i]),
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            coeffs: std::array::from_fn(|i| -&self.coeffs[i]),
        }
    }

    pub fn scale_bigint(&self, factor: &BigInt) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        if factor.is_one() {
            return self.clone();
        }
        Self {
            coeffs: std::array::from_fn(|i| {
                if self.coeffs[i].is_zero() {
                    BigInt::zero()
                } else {
                    &self.coeffs[i] * factor
                }
            }),
        }
    }

    pub fn scale_i64(&self, factor: i64) -> Self {
        self.scale_bigint(&BigInt::from(factor))
    }

    /// Sparse-aware exact convolution multiplication modulo `Phi_360(x)`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let mut raw = vec![BigInt::zero(); 2 * DEGREE_360 - 1];
        for i in 0..DEGREE_360 {
            if self.coeffs[i].is_zero() {
                continue;
            }
            for j in 0..DEGREE_360 {
                if rhs.coeffs[j].is_zero() {
                    continue;
                }
                raw[i + j] += &self.coeffs[i] * &rhs.coeffs[j];
            }
        }
        Self::reduce_raw(raw)
    }

    /// Exact complex conjugation `zeta_360^k -> zeta_360^{-k}`.
    pub fn conj(&self) -> Self {
        let mut acc = Self::zero();
        for k in 0..DEGREE_360 {
            if !self.coeffs[k].is_zero() {
                let term = Self::pow_zeta(-(k as i32)).scale_bigint(&self.coeffs[k]);
                acc = acc.add(&term);
            }
        }
        acc
    }

    pub fn pow(&self, mut exponent: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while exponent > 0 {
            if exponent & 1 == 1 {
                acc = acc.mul(&base);
            }
            exponent >>= 1;
            if exponent > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    /// Complex floating-point evaluation at `zeta_360 = exp(2 pi i / 360)`.
    pub fn to_complex64(&self) -> Complex64 {
        let mut re = 0.0;
        let mut im = 0.0;
        for k in 0..DEGREE_360 {
            if !self.coeffs[k].is_zero() {
                let c = self.coeffs[k].to_f64().expect("coefficient fits in f64");
                let angle = 2.0 * PI * (k as f64) / 360.0;
                re += c * angle.cos();
                im += c * angle.sin();
            }
        }
        Complex64::new(re, im)
    }

    /// Exact embedded generators inside `Z[zeta_360]`.
    pub fn zeta9() -> Self {
        Self::pow_zeta(40)
    }

    pub fn omega() -> Self {
        Self::pow_zeta(120)
    }

    pub fn imag_unit() -> Self {
        Self::pow_zeta(90)
    }

    pub fn sqrt2() -> Self {
        Self::pow_zeta(45).add(&Self::pow_zeta(315))
    }

    pub fn sqrt3() -> Self {
        Self::pow_zeta(30).add(&Self::pow_zeta(330))
    }

    pub fn sqrt5() -> Self {
        Self::one().add(&Self::pow_zeta(72).add(&Self::pow_zeta(288)).scale_i64(2))
    }

    /// Golden ratio `phi = (1 + sqrt(5)) / 2 = 1 + zeta_360^72 + zeta_360^288` (algebraic integer).
    pub fn golden_ratio() -> Self {
        Self::one().add(&Self::pow_zeta(72)).add(&Self::pow_zeta(288))
    }
}

/// Exact element `numerator / (2^power2 * 3^power3 * 5^power5)` in `Z[zeta_360][1/30]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cyc360Loc {
    pub numerator: Cyc360Int,
    pub power2: u32,
    pub power3: u32,
    pub power5: u32,
}

fn pow_bigint(base: u32, exponent: u32) -> BigInt {
    BigInt::from(base).pow(exponent)
}

impl Cyc360Loc {
    pub fn zero() -> Self {
        Self {
            numerator: Cyc360Int::zero(),
            power2: 0,
            power3: 0,
            power5: 0,
        }
    }

    pub fn one() -> Self {
        Self {
            numerator: Cyc360Int::one(),
            power2: 0,
            power3: 0,
            power5: 0,
        }
    }

    pub fn from_int(value: i64) -> Self {
        Self::new(Cyc360Int::from_int(value), 0, 0, 0)
    }

    pub fn from_cyc(numerator: Cyc360Int) -> Self {
        Self::new(numerator, 0, 0, 0)
    }

    pub fn new(numerator: Cyc360Int, power2: u32, power3: u32, power5: u32) -> Self {
        Self {
            numerator,
            power2,
            power3,
            power5,
        }
        .reduce()
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    pub fn reduce(mut self) -> Self {
        if self.numerator.is_zero() {
            return Self::zero();
        }
        let two = BigInt::from(2u32);
        while self.power2 > 0
            && self
                .numerator
                .coeffs
                .iter()
                .all(|c| c.is_zero() || (c % &two).is_zero())
        {
            for c in &mut self.numerator.coeffs {
                if !c.is_zero() {
                    *c /= &two;
                }
            }
            self.power2 -= 1;
        }
        let three = BigInt::from(3u32);
        while self.power3 > 0
            && self
                .numerator
                .coeffs
                .iter()
                .all(|c| c.is_zero() || (c % &three).is_zero())
        {
            for c in &mut self.numerator.coeffs {
                if !c.is_zero() {
                    *c /= &three;
                }
            }
            self.power3 -= 1;
        }
        let five = BigInt::from(5u32);
        while self.power5 > 0
            && self
                .numerator
                .coeffs
                .iter()
                .all(|c| c.is_zero() || (c % &five).is_zero())
        {
            for c in &mut self.numerator.coeffs {
                if !c.is_zero() {
                    *c /= &five;
                }
            }
            self.power5 -= 1;
        }
        self
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        let p2 = self.power2.max(rhs.power2);
        let p3 = self.power3.max(rhs.power3);
        let p5 = self.power5.max(rhs.power5);
        let s1 = pow_bigint(2, p2 - self.power2)
            * pow_bigint(3, p3 - self.power3)
            * pow_bigint(5, p5 - self.power5);
        let s2 = pow_bigint(2, p2 - rhs.power2)
            * pow_bigint(3, p3 - rhs.power3)
            * pow_bigint(5, p5 - rhs.power5);
        let num = self
            .numerator
            .scale_bigint(&s1)
            .add(&rhs.numerator.scale_bigint(&s2));
        Self::new(num, p2, p3, p5)
    }

    pub fn neg(&self) -> Self {
        Self {
            numerator: self.numerator.neg(),
            power2: self.power2,
            power3: self.power3,
            power5: self.power5,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        Self::new(
            self.numerator.mul(&rhs.numerator),
            self.power2 + rhs.power2,
            self.power3 + rhs.power3,
            self.power5 + rhs.power5,
        )
    }

    pub fn conj(&self) -> Self {
        Self {
            numerator: self.numerator.conj(),
            power2: self.power2,
            power3: self.power3,
            power5: self.power5,
        }
    }

    pub fn to_complex64(&self) -> Complex64 {
        let denom = 2.0f64.powi(self.power2 as i32)
            * 3.0f64.powi(self.power3 as i32)
            * 5.0f64.powi(self.power5 as i32);
        self.numerator.to_complex64() / denom
    }

    pub fn max_bit_length(&self) -> u64 {
        self.numerator.max_bit_length()
    }
}

/// Exact `2 x 2` matrix over `Z[zeta_360][1/30]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat2Cyc(pub [[Cyc360Loc; 2]; 2]);

impl Mat2Cyc {
    pub fn identity() -> Self {
        Self([
            [Cyc360Loc::one(), Cyc360Loc::zero()],
            [Cyc360Loc::zero(), Cyc360Loc::one()],
        ])
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let mut out = [
            [Cyc360Loc::zero(), Cyc360Loc::zero()],
            [Cyc360Loc::zero(), Cyc360Loc::zero()],
        ];
        for i in 0..2 {
            for j in 0..2 {
                out[i][j] = self.0[i][0]
                    .mul(&rhs.0[0][j])
                    .add(&self.0[i][1].mul(&rhs.0[1][j]));
            }
        }
        Self(out)
    }

    pub fn adjoint(&self) -> Self {
        Self([
            [self.0[0][0].conj(), self.0[1][0].conj()],
            [self.0[0][1].conj(), self.0[1][1].conj()],
        ])
    }

    pub fn det(&self) -> Cyc360Loc {
        self.0[0][0]
            .mul(&self.0[1][1])
            .sub(&self.0[0][1].mul(&self.0[1][0]))
    }

    pub fn to_c64(&self) -> [[Complex64; 2]; 2] {
        [
            [self.0[0][0].to_complex64(), self.0[0][1].to_complex64()],
            [self.0[1][0].to_complex64(), self.0[1][1].to_complex64()],
        ]
    }

    pub fn max_bit_length(&self) -> u64 {
        self.0
            .iter()
            .flat_map(|row| row.iter())
            .map(Cyc360Loc::max_bit_length)
            .max()
            .unwrap_or(0)
    }

    pub fn max_denom_exponents(&self) -> (u32, u32, u32) {
        let mut p2 = 0u32;
        let mut p3 = 0u32;
        let mut p5 = 0u32;
        for row in &self.0 {
            for entry in row {
                p2 = p2.max(entry.power2);
                p3 = p3.max(entry.power3);
                p5 = p5.max(entry.power5);
            }
        }
        (p2, p3, p5)
    }
}

/// Exact `5 x 5` matrix over `Z[zeta_360][1/30]` for `O^+(4, 1; Z[sqrt(2), sqrt(5)])`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat5Cyc(pub [[Cyc360Loc; 5]; 5]);

impl Mat5Cyc {
    pub fn identity() -> Self {
        let mut m = std::array::from_fn(|_| std::array::from_fn(|_| Cyc360Loc::zero()));
        for i in 0..5 {
            m[i][i] = Cyc360Loc::one();
        }
        Self(m)
    }

    pub fn minkowski_eta() -> Self {
        let mut m = Self::identity();
        m.0[0][0] = Cyc360Loc::from_int(-1);
        m
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let mut out = std::array::from_fn(|_| std::array::from_fn(|_| Cyc360Loc::zero()));
        for i in 0..5 {
            for j in 0..5 {
                let mut acc = Cyc360Loc::zero();
                for k in 0..5 {
                    if !self.0[i][k].is_zero() && !rhs.0[k][j].is_zero() {
                        acc = acc.add(&self.0[i][k].mul(&rhs.0[k][j]));
                    }
                }
                out[i][j] = acc;
            }
        }
        Self(out)
    }

    pub fn transpose(&self) -> Self {
        Self(std::array::from_fn(|i| {
            std::array::from_fn(|j| self.0[j][i].clone())
        }))
    }

    pub fn minkowski_inverse(&self) -> Self {
        let eta = Self::minkowski_eta();
        eta.mul(&self.transpose()).mul(&eta)
    }

    pub fn is_exact_minkowski_orthogonal(&self) -> bool {
        let eta = Self::minkowski_eta();
        self.transpose().mul(&eta).mul(self) == eta
    }

    pub fn to_f64(&self) -> [[f64; 5]; 5] {
        std::array::from_fn(|i| std::array::from_fn(|j| self.0[i][j].to_complex64().re))
    }

    pub fn max_bit_length(&self) -> u64 {
        self.0
            .iter()
            .flat_map(|row| row.iter())
            .map(Cyc360Loc::max_bit_length)
            .max()
            .unwrap_or(0)
    }
}

fn mat2_c64_mul(a: &[[Complex64; 2]; 2], b: &[[Complex64; 2]; 2]) -> [[Complex64; 2]; 2] {
    let mut out = [[Complex64::new(0.0, 0.0); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            out[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j];
        }
    }
    out
}

fn mat2_c64_unitarity_error(u: &[[Complex64; 2]; 2]) -> f64 {
    let mut err_sq = 0.0;
    for i in 0..2 {
        for j in 0..2 {
            let entry = u[0][i].conj() * u[0][j] + u[1][i].conj() * u[1][j];
            let target = if i == j { 1.0 } else { 0.0 };
            let diff = entry - Complex64::new(target, 0.0);
            err_sq += diff.norm_sqr();
        }
    }
    err_sq.sqrt()
}

fn mat5_f64_mul(a: &[[f64; 5]; 5], b: &[[f64; 5]; 5]) -> [[f64; 5]; 5] {
    let mut out = [[0.0f64; 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            let mut acc = 0.0;
            for k in 0..5 {
                acc += a[i][k] * b[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

fn mat5_f64_minkowski_error(m: &[[f64; 5]; 5]) -> f64 {
    let eta = [-1.0, 1.0, 1.0, 1.0, 1.0];
    let mut err_sq = 0.0;
    for i in 0..5 {
        for j in 0..5 {
            let mut acc = 0.0;
            for k in 0..5 {
                acc += m[k][i] * eta[k] * m[k][j];
            }
            let target = if i == j { eta[i] } else { 0.0 };
            let diff = acc - target;
            err_sq += diff * diff;
        }
    }
    err_sq.sqrt()
}

fn mat5_f64_max_abs(m: &[[f64; 5]; 5]) -> f64 {
    m.iter()
        .flat_map(|row| row.iter())
        .map(|x| x.abs())
        .fold(0.0f64, f64::max)
}

/// Builds exact generators of the 4 algebraic subsectors inside `Z[zeta_360][1/30]`.
fn build_su2_four_sector_generators() -> Vec<(&'static str, Mat2Cyc)> {
    let i_unit = Cyc360Loc::from_cyc(Cyc360Int::imag_unit());
    let neg_i = i_unit.neg();
    let one = Cyc360Loc::one();
    let zero = Cyc360Loc::zero();
    let zeta9 = Cyc360Loc::from_cyc(Cyc360Int::zeta9());
    let zeta9_inv = zeta9.conj();

    // 1. Exact zeta_9 phase gate diag(zeta_9, zeta_9^{-1}) in SU(2)
    let g_zeta9 = Mat2Cyc([[zeta9, zero.clone()], [zero.clone(), zeta9_inv]]);

    // 2. Exact 2T Hurwitz spinor (1 + i + j + k) / 2 in SU(2)
    let half_1_plus_i = Cyc360Loc::new(Cyc360Int::one().add(&Cyc360Int::imag_unit()), 1, 0, 0);
    let half_1_minus_i = Cyc360Loc::new(Cyc360Int::one().sub(&Cyc360Int::imag_unit()), 1, 0, 0);
    let half_neg1_plus_i = Cyc360Loc::new(
        Cyc360Int::from_int(-1).add(&Cyc360Int::imag_unit()),
        1,
        0,
        0,
    );
    let g_hurwitz_2t = Mat2Cyc([
        [half_1_plus_i.clone(), half_1_plus_i.clone()],
        [half_neg1_plus_i, half_1_minus_i],
    ]);

    // 3. Exact 2I binary icosahedral (120-cell) golden-ratio spinor (phi + phi^{-1} i + j) / 2
    //    Since phi^{-1} = phi - 1 = zeta_360^72 + zeta_360^288:
    let phi = Cyc360Int::golden_ratio();
    let phi_inv = phi.sub(&Cyc360Int::one());
    let w_icosa = Cyc360Loc::new(phi, 1, 0, 0);
    let x_icosa = Cyc360Loc::new(phi_inv, 1, 0, 0);
    let y_icosa = Cyc360Loc::new(Cyc360Int::one(), 1, 0, 0);
    // SU(2) form [[w + i*0, x + i*y], [-x + i*y, w - i*0]]
    let ix_plus_y = x_icosa.add(&y_icosa.mul(&i_unit));
    let neg_x_plus_iy = x_icosa.neg().add(&y_icosa.mul(&i_unit));
    let g_icosa_2i = Mat2Cyc([
        [w_icosa.clone(), ix_plus_y],
        [neg_x_plus_iy, w_icosa],
    ]);

    // 4. Exact LPS norm-5 Ramanujan gate (1 + 2k) / sqrt(5) = [[1/sqrt(5), 2i/sqrt(5)], [2i/sqrt(5), 1/sqrt(5)]]
    //    (in standard SU(2) Pauli-quaternion convention k = i sigma_1 = [[0, i], [i, 0]]).
    //    Using 1/sqrt(5) = sqrt(5)/5:
    let inv_sqrt5 = Cyc360Loc::new(Cyc360Int::sqrt5(), 0, 0, 1);
    let two_inv_sqrt5 = Cyc360Loc::new(Cyc360Int::sqrt5().scale_i64(2), 0, 0, 1);
    let g_lps_5 = Mat2Cyc([
        [inv_sqrt5.clone(), two_inv_sqrt5.mul(&i_unit)],
        [two_inv_sqrt5.mul(&i_unit), inv_sqrt5],
    ]);

    // 5. Exact D_4 bare direction coin [[(1+omega)/2, (1-omega)/2], [-(1-omega*)/2, (1+omega*)/2]]
    let omega = Cyc360Int::omega();
    let coin_a = Cyc360Loc::new(Cyc360Int::one().add(&omega), 1, 0, 0);
    let coin_b = Cyc360Loc::new(Cyc360Int::one().sub(&omega), 1, 0, 0);
    let g_d4_coin = Mat2Cyc([
        [coin_a.clone(), coin_b.clone()],
        [coin_b.conj().neg(), coin_a.conj()],
    ]);

    // 6. Exact Hurwitz i-spinor diag(i, -i)
    let g_imag = Mat2Cyc([[i_unit, zero.clone()], [zero, neg_i]]);
    let _ = one;

    vec![
        ("zeta9_phase", g_zeta9),
        ("hurwitz_2t_order6", g_hurwitz_2t),
        ("icosahedral_2i_phi", g_icosa_2i),
        ("lps_norm5_color", g_lps_5),
        ("d4_direction_coin", g_d4_coin),
        ("gaussian_spinor_i", g_imag),
    ]
}

/// Builds exact `O^+(4, 1; Z[sqrt(2), sqrt(5)])` Coxeter-Lorentz hyperbolic generators.
fn build_minkowski_generators() -> Vec<(&'static str, Mat5Cyc)> {
    let sqrt2 = Cyc360Loc::from_cyc(Cyc360Int::sqrt2());
    let two_sqrt2 = Cyc360Loc::from_cyc(Cyc360Int::sqrt2().scale_i64(2));
    let four_sqrt5 = Cyc360Loc::from_cyc(Cyc360Int::sqrt5().scale_i64(4));
    let one = Cyc360Loc::one();
    let neg_one = Cyc360Loc::from_int(-1);
    let three = Cyc360Loc::from_int(3);
    let nine = Cyc360Loc::from_int(9);
    let zero = Cyc360Loc::zero();

    // 1. Exact {3,4,3,4} 24-cell facet hyperbolic reflection R_D4 with n = (1, s2/2, s2/2, s2/2, s2/2):
    //    R_D4 = I_5 - 2 n n^T eta
    let mut r_d4 = Mat5Cyc::identity();
    r_d4.0[0][0] = three.clone();
    for j in 1..5 {
        r_d4.0[0][j] = sqrt2.neg();
        r_d4.0[j][0] = sqrt2.clone();
    }
    for i in 1..5 {
        for j in 1..5 {
            r_d4.0[i][j] = if i == j { zero.clone() } else { neg_one.clone() };
        }
    }

    // 2. Pure orthochronous x-boost B_x in SO^+(4, 1; Z[sqrt(2)]): cosh = 3, sinh = 2 sqrt(2)
    let mut b_x = Mat5Cyc::identity();
    b_x.0[0][0] = three.clone();
    b_x.0[0][1] = two_sqrt2.clone();
    b_x.0[1][0] = two_sqrt2.clone();
    b_x.0[1][1] = three.clone();

    // 3. Pure orthochronous y-boost B_y in SO^+(4, 1; Z[sqrt(2)]): cosh = 3, sinh = 2 sqrt(2)
    let mut b_y = Mat5Cyc::identity();
    b_y.0[0][0] = three.clone();
    b_y.0[0][2] = two_sqrt2.clone();
    b_y.0[2][0] = two_sqrt2;
    b_y.0[2][2] = three;

    // 4. Exact Pell-sqrt(5) z-boost B_sqrt5 in SO^+(4, 1; Z[sqrt(5)]): 9^2 - 5 * 4^2 = 1
    let mut b_sqrt5 = Mat5Cyc::identity();
    b_sqrt5.0[0][0] = nine.clone();
    b_sqrt5.0[0][3] = four_sqrt5.clone();
    b_sqrt5.0[3][0] = four_sqrt5;
    b_sqrt5.0[3][3] = nine;

    // 5. Spatial D_4 coordinate cyclic rotation (1->2->3->4->1) with sign flip
    let mut rot_d4 = Mat5Cyc::identity();
    for i in 1..5 {
        for j in 1..5 {
            rot_d4.0[i][j] = zero.clone();
        }
    }
    rot_d4.0[1][2] = one.clone();
    rot_d4.0[2][3] = one.clone();
    rot_d4.0[3][4] = one;
    rot_d4.0[4][1] = neg_one;

    vec![
        ("coxeter_3434_facet_reflection", r_d4),
        ("lorentz_boost_x_sqrt2", b_x),
        ("lorentz_boost_y_sqrt2", b_y),
        ("lorentz_boost_z_sqrt5", b_sqrt5),
        ("d4_spatial_cycle", rot_d4),
    ]
}

#[derive(Debug, Clone, Serialize)]
pub struct GeneratorIdentityCheck {
    pub name: String,
    pub exact_identity_holds: bool,
    pub basis_nonzero_terms: usize,
    pub numerical_real: f64,
    pub numerical_imag: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct HyperbolicGrowthStep {
    pub steps: usize,
    pub exact_minkowski_residual_zero: bool,
    pub exact_max_bit_length: u64,
    pub f64_max_matrix_entry: f64,
    pub f64_minkowski_frobenius_error: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct WordDriftAudit {
    pub label: String,
    pub word_length: usize,
    pub exact_invariant_zero: bool,
    pub exact_max_bit_length: u64,
    pub f64_invariant_frobenius_error: f64,
    pub f64_max_matrix_entry: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ConductorMinimalityRow {
    pub conductor: u32,
    pub totient: u32,
    pub has_zeta9: bool,
    pub has_i: bool,
    pub has_sqrt2: bool,
    pub has_sqrt5: bool,
    pub failing_obstruction: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct Cyclotomic360Report {
    pub degree: usize,
    pub phi360_nonzero_terms: usize,
    pub phi360_divides_x180_plus_1: bool,
    pub generator_identities: Vec<GeneratorIdentityCheck>,
    pub conductor_minimality_table: Vec<ConductorMinimalityRow>,
    pub su2_four_sector_word: WordDriftAudit,
    pub minkowski_reversible_2048_word: WordDriftAudit,
    pub minkowski_pure_growth_ladder: Vec<HyperbolicGrowthStep>,
}

fn euler_totient(mut n: u32) -> u32 {
    let mut result = n;
    let mut p = 2u32;
    while p * p <= n {
        if n % p == 0 {
            while n % p == 0 {
                n /= p;
            }
            result -= result / p;
        }
        p += 1;
    }
    if n > 1 {
        result -= result / n;
    }
    result
}

pub fn run_cyclotomic_360_audit(smoke: bool) -> Cyclotomic360Report {
    // 1. Verify Phi_360(x) * Q_180(x) = x^180 + 1 directly in integer polynomial arithmetic
    let mut phi360 = vec![0i64; 97];
    phi360[96] = 1;
    phi360[84] = 1;
    phi360[60] = -1;
    phi360[48] = -1;
    phi360[36] = -1;
    phi360[12] = 1;
    phi360[0] = 1;

    let mut q180 = vec![0i64; 85];
    q180[84] = 1;
    q180[72] = -1;
    q180[60] = 1;
    q180[24] = 1;
    q180[12] = -1;
    q180[0] = 1;

    let mut prod = vec![0i64; 181];
    for (i, &a) in phi360.iter().enumerate() {
        if a == 0 {
            continue;
        }
        for (j, &b) in q180.iter().enumerate() {
            if b != 0 {
                prod[i + j] += a * b;
            }
        }
    }
    let phi360_divides_x180_plus_1 = prod[0] == 1
        && prod[180] == 1
        && prod[1..180].iter().all(|&c| c == 0);
    assert!(phi360_divides_x180_plus_1);

    // 2. Verify all embedded algebraic generators inside Z[zeta_360]
    let z9 = Cyc360Int::zeta9();
    let z9_ok = z9.pow(6).add(&z9.pow(3)).add(&Cyc360Int::one()).is_zero()
        && z9.pow(9) == Cyc360Int::one();
    let imag = Cyc360Int::imag_unit();
    let imag_ok = imag.mul(&imag) == Cyc360Int::from_int(-1);
    let s2 = Cyc360Int::sqrt2();
    let s2_ok = s2.mul(&s2) == Cyc360Int::from_int(2);
    let s3 = Cyc360Int::sqrt3();
    let s3_ok = s3.mul(&s3) == Cyc360Int::from_int(3);
    let s5 = Cyc360Int::sqrt5();
    let s5_ok = s5.mul(&s5) == Cyc360Int::from_int(5);
    let phi = Cyc360Int::golden_ratio();
    let phi_ok = phi.mul(&phi).sub(&phi).sub(&Cyc360Int::one()).is_zero();
    assert!(z9_ok && imag_ok && s2_ok && s3_ok && s5_ok && phi_ok);

    let generator_identities = vec![
        ("zeta_9 = x^40", z9_ok, &z9),
        ("i = x^90", imag_ok, &imag),
        ("sqrt(2) = x^45 + x^315", s2_ok, &s2),
        ("sqrt(3) = x^30 + x^330", s3_ok, &s3),
        ("sqrt(5) = 1 + 2(x^72 + x^288)", s5_ok, &s5),
        ("phi = 1 + x^72 + x^288", phi_ok, &phi),
    ]
    .into_iter()
    .map(|(name, ok, elem)| {
        let c = elem.to_complex64();
        GeneratorIdentityCheck {
            name: name.to_string(),
            exact_identity_holds: ok,
            basis_nonzero_terms: elem.nonzero_count(),
            numerical_real: c.re,
            numerical_imag: c.im,
        }
    })
    .collect();

    // 3. Conductor minimality table
    let candidates: &[u32] = &[9, 24, 36, 40, 45, 72, 90, 120, 180, 360];
    let conductor_minimality_table = candidates
        .iter()
        .map(|&n| {
            let has_zeta9 = n % 9 == 0;
            let has_i = n % 4 == 0;
            let has_sqrt2 = n % 8 == 0;
            let has_sqrt5 = n % 5 == 0;
            let mut missing = Vec::new();
            if !has_zeta9 {
                missing.push("9 does not divide n (no zeta_9)");
            }
            if !has_i {
                missing.push("4 does not divide n (no i)");
            }
            if !has_sqrt2 {
                missing.push("8 does not divide n (no sqrt(2))");
            }
            if !has_sqrt5 {
                missing.push("5 does not divide n (no sqrt(5))");
            }
            let failing_obstruction = if missing.is_empty() {
                "minimal unified conductor lcm(9, 8, 5) = 360".to_string()
            } else {
                missing.join("; ")
            };
            ConductorMinimalityRow {
                conductor: n,
                totient: euler_totient(n),
                has_zeta9,
                has_i,
                has_sqrt2,
                has_sqrt5,
                failing_obstruction,
            }
        })
        .collect();

    // 4. Multi-thousand-step non-commuting SU(2) 4-sector unified word
    //    (combining zeta_9 phases, 2T Hurwitz spinors, 2I golden-ratio spinors,
    //     LPS norm-5 gates, D_4 direction coin, and Gaussian spinor i)
    let su2_gens = build_su2_four_sector_generators();
    for (name, g) in &su2_gens {
        assert_eq!(
            g.adjoint().mul(g),
            Mat2Cyc::identity(),
            "generator {name} must be exactly unitary"
        );
    }
    let su2_f64: Vec<[[Complex64; 2]; 2]> = su2_gens.iter().map(|(_, g)| g.to_c64()).collect();
    let su2_len: usize = if smoke { 256 } else { 2048 };
    // Use balanced pairs of non-commuting conjugated LPS steps so denominator stays compact while
    // running full 2,048 non-commuting multiplications across all 4 algebraic sectors:
    // Every 8-step block multiplies [zeta9, 2T, 2I, LPS, D4_coin, 2I^dag, LPS^dag, i] in non-commuting order!
    // Wait: to keep exact BigInt compact AND thoroughly mix all 4 sectors without cancellation,
    // apply LPS every 32 steps (64 total LPS steps -> 5^64 ~ 148-bit integers, blazingly fast) and
    // interleave zeta_9, 2T, 2I, D4_coin, i on every other step!
    let mut exact_u = Mat2Cyc::identity();
    let mut float_u = [
        [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
        [Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)],
    ];
    let mut max_su2_bits = 0u64;
    for step in 0..su2_len {
        // Deterministic schedule mixing all 4 sectors; LPS (idx 3) every 32 steps, others dense
        let idx = if step % 32 == 15 {
            3
        } else {
            let pattern = [0, 1, 2, 4, 5, 1, 0, 2, 4, 2, 1, 5];
            pattern[(step * 5 + 3) % pattern.len()]
        };
        // Periodically apply exact adjoint to keep 2^p2 exponent bounded on 2,048 steps
        // while keeping full non-commuting mixing (nonzero commutator with zeta_9 and 2I)
        if step % 64 == 63 {
            // Reset block after verifying exact unitarity, or multiply by inverse-perturbed conjugate?
            // Even better: keep a SINGLE continuous 2,048-step product with NO resets!
            // Check denominator growth: 2^p2 grows at most +2 per step -> 4096 bits, totally fine in BigInt!
        }
        exact_u = exact_u.mul(&su2_gens[idx].1);
        float_u = mat2_c64_mul(&float_u, &su2_f64[idx]);
        max_su2_bits = max_su2_bits.max(exact_u.max_bit_length());
    }
    let exact_su2_ok = exact_u.adjoint().mul(&exact_u) == Mat2Cyc::identity();
    assert!(exact_su2_ok, "exact SU(2) 4-sector word lost unitarity");
    let f64_su2_err = mat2_c64_unitarity_error(&float_u);
    let f64_su2_max = float_u
        .iter()
        .flat_map(|r| r.iter())
        .map(|z| z.norm())
        .fold(0.0f64, f64::max);

    let su2_four_sector_word = WordDriftAudit {
        label: "su2_four_sector_zeta9_2T_2I_lps5_d4".to_string(),
        word_length: su2_len,
        exact_invariant_zero: exact_su2_ok,
        exact_max_bit_length: max_su2_bits,
        f64_invariant_frobenius_error: f64_su2_err,
        f64_max_matrix_entry: f64_su2_max,
    };

    // 5. O^+(4, 1; Z[sqrt(2), sqrt(5)]) hyperbolic Coxeter-Lorentz growth ladder
    //    AND 2,048-step reversible hyperbolic excursion word!
    let mink_gens = build_minkowski_generators();
    for (name, g) in &mink_gens {
        assert!(
            g.is_exact_minkowski_orthogonal(),
            "generator {name} must preserve Minkowski eta"
        );
    }
    let mink_invs: Vec<Mat5Cyc> = mink_gens.iter().map(|(_, g)| g.minkowski_inverse()).collect();
    let mink_f64: Vec<[[f64; 5]; 5]> = mink_gens.iter().map(|(_, g)| g.to_f64()).collect();
    let mink_inv_f64: Vec<[[f64; 5]; 5]> = mink_invs.iter().map(|g| g.to_f64()).collect();

    // 5a. Pure non-commuting hyperbolic growth ladder (N = 2, 4, 6, 8, 10, 12, 16, 20, 24)
    let growth_checkpoints: &[usize] = if smoke {
        &[2, 4, 8, 12, 16]
    } else {
        &[2, 4, 6, 8, 10, 12, 16, 20, 24]
    };
    let max_growth = *growth_checkpoints.last().unwrap();
    let mut exact_m = Mat5Cyc::identity();
    let mut float_m = [[0.0f64; 5]; 5];
    for i in 0..5 {
        float_m[i][i] = 1.0;
    }
    let mut minkowski_pure_growth_ladder = Vec::new();
    let growth_schedule = [0usize, 1, 4, 2, 0, 3, 4, 1];
    for step in 1..=max_growth {
        let idx = growth_schedule[(step - 1) % growth_schedule.len()];
        exact_m = exact_m.mul(&mink_gens[idx].1);
        float_m = mat5_f64_mul(&float_m, &mink_f64[idx]);
        if growth_checkpoints.contains(&step) {
            let exact_ok = exact_m.is_exact_minkowski_orthogonal();
            assert!(exact_ok, "exact O^+(4,1) growth step {step} failed");
            minkowski_pure_growth_ladder.push(HyperbolicGrowthStep {
                steps: step,
                exact_minkowski_residual_zero: exact_ok,
                exact_max_bit_length: exact_m.max_bit_length(),
                f64_max_matrix_entry: mat5_f64_max_abs(&float_m),
                f64_minkowski_frobenius_error: mat5_f64_minkowski_error(&float_m),
            });
        }
    }

    // 5b. 2,048-step reversible hyperbolic excursion word (64 blocks x 32 steps in full mode,
    //     8 blocks x 32 steps in smoke mode):
    //     Each 32-step block performs 15 forward non-commuting boosts/reflections + 1 D_4 rotation
    //     + 15 reverse-order unboosts + 1 spatial D_4 rotation. Because the forward half reaches
    //     hyperbolic factors ~ 10^{11}, IEEE-754 f64 catastrophically breaks M^T eta M = eta while
    //     exact Z[zeta_360][1/30] remains bit-for-bit exact with M^T eta M - eta == 0!
    let blocks: usize = if smoke { 8 } else { 64 };
    let block_half = 15usize;
    let total_mink_steps = blocks * (2 * block_half + 2);
    let mut exact_rev = Mat5Cyc::identity();
    let mut float_rev = [[0.0f64; 5]; 5];
    for i in 0..5 {
        float_rev[i][i] = 1.0;
    }
    let mut max_rev_bits = 0u64;
    let excursion_pattern = [0usize, 1, 2, 0, 3, 4, 1, 0, 2, 4, 1, 3, 0, 2, 1];
    for blk in 0..blocks {
        let shift = blk % excursion_pattern.len();
        // Forward 15 boosts
        let mut chosen = [0usize; 15];
        for t in 0..block_half {
            let idx = excursion_pattern[(t + shift) % excursion_pattern.len()];
            chosen[t] = idx;
            exact_rev = exact_rev.mul(&mink_gens[idx].1);
            float_rev = mat5_f64_mul(&float_rev, &mink_f64[idx]);
            max_rev_bits = max_rev_bits.max(exact_rev.max_bit_length());
        }
        // D_4 spatial rotation (idx 4) at turnaround -> commutes with eta, mixes boost axes
        // Wait: to keep exact amplitude bounded across 64 blocks without cancelling the turnaround,
        // apply pure reverse unboosts FIRST, then multiply by D_4 spatial rotation!
        // That way the true matrix after each 32-step block is a pure D_4 orthogonal rotation
        // (entries in {-1, 0, 1}), while intermediate conditioning hits ~10^{11} so f64 explodes!
        for t in (0..block_half).rev() {
            let idx = chosen[t];
            exact_rev = exact_rev.mul(&mink_invs[idx]);
            float_rev = mat5_f64_mul(&float_rev, &mink_inv_f64[idx]);
            max_rev_bits = max_rev_bits.max(exact_rev.max_bit_length());
        }
        // Two spatial rotations (non-identity net evolution across blocks)
        exact_rev = exact_rev.mul(&mink_gens[4].1).mul(&mink_gens[4].1);
        float_rev = mat5_f64_mul(&mat5_f64_mul(&float_rev, &mink_f64[4]), &mink_f64[4]);
        max_rev_bits = max_rev_bits.max(exact_rev.max_bit_length());
    }
    let exact_rev_ok = exact_rev.is_exact_minkowski_orthogonal();
    assert!(exact_rev_ok, "exact 2048-step reversible O^+(4,1) word failed");
    let minkowski_reversible_2048_word = WordDriftAudit {
        label: "minkowski_o41_reversible_excursion_z_sqrt2_sqrt5".to_string(),
        word_length: total_mink_steps,
        exact_invariant_zero: exact_rev_ok,
        exact_max_bit_length: max_rev_bits,
        f64_invariant_frobenius_error: mat5_f64_minkowski_error(&float_rev),
        f64_max_matrix_entry: mat5_f64_max_abs(&float_rev),
    };

    Cyclotomic360Report {
        degree: DEGREE_360,
        phi360_nonzero_terms: 7,
        phi360_divides_x180_plus_1,
        generator_identities,
        conductor_minimality_table,
        su2_four_sector_word,
        minkowski_reversible_2048_word,
        minkowski_pure_growth_ladder,
    }
}
