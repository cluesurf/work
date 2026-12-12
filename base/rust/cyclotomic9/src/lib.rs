#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact cyclotomic arithmetic in `ℤ[ω]`, `ℤ[ζ₉]`, and the localized ring `ℤ[ζ₉][1/6]`,
//! where `ω = exp(2πi/3)` satisfies `ω² + ω + 1 = 0` and `ζ₉ = exp(2πi/9)` satisfies
//! `Φ₉(ζ₉) = ζ₉⁶ + ζ₉³ + 1 = 0` with `ζ₉³ = ω`.
//!
//! Includes canonical reduction in `ℤ[ζ₉][1/6]` (unique minimal exponent `k` for denominator `6^k`),
//! exact algebraic radicals `i/√3 = (ω - ω²)/3` and `i/√12 = (ω - ω²)/6`, the exact unitary
//! bare direction coin, floating-point `Complex64` embeddings, and exact `12 × 12` unitary
//! mixer verification (`M = I + (z - 1) J / 12`, `z = -ζ₉⁵ = exp(iπ/9)`, `M¹⁸ = I` with zero drift).

use std::f64::consts::PI;
use std::ops::{Add, Mul, Neg, Sub};

/// Lightweight double-precision complex number for numerical embeddings and cross-checks.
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
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    pub fn norm_sqr(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn norm(self) -> f64 {
        self.norm_sqr().sqrt()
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
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Sub for Complex64 {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Neg for Complex64 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }
}

impl Mul for Complex64 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

/// Exact Eisenstein integer `a + b ω ∈ ℤ[ω]` with `ω² + ω + 1 = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ZOmega {
    pub a: i128,
    pub b: i128,
}

impl ZOmega {
    pub const ZERO: Self = Self { a: 0, b: 0 };
    pub const ONE: Self = Self { a: 1, b: 0 };
    pub const NEG_ONE: Self = Self { a: -1, b: 0 };
    pub const OMEGA: Self = Self { a: 0, b: 1 };
    pub const OMEGA_SQ: Self = Self { a: -1, b: -1 };

    #[inline]
    pub const fn new(a: i128, b: i128) -> Self {
        Self { a, b }
    }

    #[inline]
    pub const fn from_int(n: i128) -> Self {
        Self { a: n, b: 0 }
    }

    #[inline]
    pub const fn add_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }

    #[inline]
    pub const fn sub_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }

    #[inline]
    pub const fn neg_exact(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }

    #[inline]
    pub const fn scale(self, s: i128) -> Self {
        Self {
            a: self.a * s,
            b: self.b * s,
        }
    }

    /// Exact multiplication using `ω² = -1 - ω`:
    /// `(a + b ω)(c + d ω) = (a c - b d) + (a d + b c - b d) ω`.
    #[inline]
    pub const fn mul_exact(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a - self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a - self.b * rhs.b,
        }
    }

    /// Complex conjugation `ω ↦ ω² = -1 - ω`: `conj(a + b ω) = (a - b) - b ω`.
    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            a: self.a - self.b,
            b: -self.b,
        }
    }

    /// Exact Eisenstein algebraic norm `N(a + b ω) = a² - a b + b²`.
    #[inline]
    pub const fn norm(self) -> i128 {
        self.a * self.a - self.a * self.b + self.b * self.b
    }

    /// Exact non-negative integer power by binary exponentiation.
    pub fn pow(self, mut exp: u32) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul_exact(base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul_exact(base);
            }
        }
        acc
    }

    /// Canonical ring embedding `ℤ[ω] ↪ ℤ[ζ₉]` via `ω = ζ₉³`.
    #[inline]
    pub const fn to_cyc9(self) -> ZCyc9 {
        ZCyc9([self.a, 0, 0, self.b, 0, 0])
    }

    /// Floating-point embedding into `ℂ` with `ω = -1/2 + i √3 / 2`.
    #[inline]
    pub fn to_c64(self) -> Complex64 {
        let a = self.a as f64;
        let b = self.b as f64;
        Complex64::new(a - 0.5 * b, b * 3.0f64.sqrt() * 0.5)
    }
}

impl Add for ZOmega {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_exact(rhs)
    }
}

impl Sub for ZOmega {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_exact(rhs)
    }
}

impl Neg for ZOmega {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        self.neg_exact()
    }
}

impl Mul for ZOmega {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_exact(rhs)
    }
}

/// Exact element `∑_{k=0}^5 c[k] ζ₉^k ∈ ℤ[ζ₉]` modulo `Φ₉(X) = X⁶ + X³ + 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ZCyc9(pub [i128; 6]);

impl ZCyc9 {
    pub const ZERO: Self = Self([0; 6]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0]);
    pub const NEG_ONE: Self = Self([-1, 0, 0, 0, 0, 0]);
    pub const ZETA: Self = Self([0, 1, 0, 0, 0, 0]);
    pub const OMEGA: Self = Self([0, 0, 0, 1, 0, 0]);
    pub const OMEGA_SQ: Self = Self([-1, 0, 0, -1, 0, 0]);

    #[inline]
    pub const fn from_int(n: i128) -> Self {
        Self([n, 0, 0, 0, 0, 0])
    }

    #[inline]
    pub const fn from_omega(z: ZOmega) -> Self {
        z.to_cyc9()
    }

    /// Exact power `ζ₉^k` reduced modulo `ζ₉⁶ + ζ₉³ + 1 = 0`.
    pub fn pow_zeta(k: i32) -> Self {
        match k.rem_euclid(9) {
            0 => Self([1, 0, 0, 0, 0, 0]),
            1 => Self([0, 1, 0, 0, 0, 0]),
            2 => Self([0, 0, 1, 0, 0, 0]),
            3 => Self([0, 0, 0, 1, 0, 0]),
            4 => Self([0, 0, 0, 0, 1, 0]),
            5 => Self([0, 0, 0, 0, 0, 1]),
            6 => Self([-1, 0, 0, -1, 0, 0]),
            7 => Self([0, -1, 0, 0, -1, 0]),
            8 => Self([0, 0, -1, 0, 0, -1]),
            _ => unreachable!(),
        }
    }

    #[inline]
    pub fn add_exact(self, rhs: Self) -> Self {
        let mut out = [0i128; 6];
        for i in 0..6 {
            out[i] = self.0[i] + rhs.0[i];
        }
        Self(out)
    }

    #[inline]
    pub fn sub_exact(self, rhs: Self) -> Self {
        let mut out = [0i128; 6];
        for i in 0..6 {
            out[i] = self.0[i] - rhs.0[i];
        }
        Self(out)
    }

    #[inline]
    pub fn neg_exact(self) -> Self {
        let mut out = [0i128; 6];
        for i in 0..6 {
            out[i] = -self.0[i];
        }
        Self(out)
    }

    #[inline]
    pub fn scale(self, s: i128) -> Self {
        let mut out = [0i128; 6];
        for i in 0..6 {
            out[i] = self.0[i] * s;
        }
        Self(out)
    }

    /// Exact polynomial multiplication reduced modulo `X⁶ + X³ + 1`.
    pub fn mul_exact(self, rhs: Self) -> Self {
        let mut raw = [0i128; 11];
        for i in 0..6 {
            if self.0[i] == 0 {
                continue;
            }
            for j in 0..6 {
                raw[i + j] += self.0[i] * rhs.0[j];
            }
        }
        for k in (6..11).rev() {
            let v = raw[k];
            if v != 0 {
                raw[k - 3] -= v;
                raw[k - 6] -= v;
                raw[k] = 0;
            }
        }
        Self([raw[0], raw[1], raw[2], raw[3], raw[4], raw[5]])
    }

    /// Exact non-negative integer power by binary exponentiation.
    pub fn pow(self, mut exp: u32) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul_exact(base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul_exact(base);
            }
        }
        acc
    }

    /// Exact complex conjugation `ζ₉ ↦ ζ₉⁸ = -ζ₉⁵ - ζ₉²`.
    #[inline]
    pub const fn conj(self) -> Self {
        let c = self.0;
        Self([
            c[0] - c[3],
            -c[2],
            -c[1],
            -c[3],
            c[5] - c[2],
            c[4] - c[1],
        ])
    }

    /// Exact squared modulus `x * conj(x)` inside `ℤ[ζ₉]`.
    #[inline]
    pub fn norm_sq_in_ring(self) -> Self {
        self.mul_exact(self.conj())
    }

    /// Floating-point embedding into `ℂ` with `ζ₉ = exp(2πi/9)`.
    pub fn to_c64(self) -> Complex64 {
        let mut re = 0.0;
        let mut im = 0.0;
        for k in 0..6 {
            if self.0[k] != 0 {
                let angle = 2.0 * PI * (k as f64) / 9.0;
                let coeff = self.0[k] as f64;
                re += coeff * angle.cos();
                im += coeff * angle.sin();
            }
        }
        Complex64::new(re, im)
    }
}

impl Add for ZCyc9 {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_exact(rhs)
    }
}

impl Sub for ZCyc9 {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_exact(rhs)
    }
}

impl Neg for ZCyc9 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        self.neg_exact()
    }
}

impl Mul for ZCyc9 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_exact(rhs)
    }
}

/// Exact element `num / 6^exp6 ∈ ℤ[ζ₉][1/6]`.
///
/// Canonical invariant: either `num == ZCyc9::ZERO && exp6 == 0`, or `exp6 == 0`,
/// or not all six coefficients of `num` are divisible by `6`. Because `6` is a single
/// base, every element of `ℤ[ζ₉][1/6]` has a unique minimal non-negative `exp6`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Z9Dyadic6 {
    pub num: ZCyc9,
    pub exp6: u32,
}

impl Z9Dyadic6 {
    pub const ZERO: Self = Self {
        num: ZCyc9::ZERO,
        exp6: 0,
    };
    pub const ONE: Self = Self {
        num: ZCyc9::ONE,
        exp6: 0,
    };
    pub const NEG_ONE: Self = Self {
        num: ZCyc9::NEG_ONE,
        exp6: 0,
    };
    pub const ZETA: Self = Self {
        num: ZCyc9::ZETA,
        exp6: 0,
    };
    pub const OMEGA: Self = Self {
        num: ZCyc9::OMEGA,
        exp6: 0,
    };
    pub const OMEGA_SQ: Self = Self {
        num: ZCyc9::OMEGA_SQ,
        exp6: 0,
    };

    /// Construct and canonicalize `num / 6^exp6`.
    pub fn new(num: ZCyc9, exp6: u32) -> Self {
        Self { num, exp6 }.reduce()
    }

    #[inline]
    pub const fn from_int(n: i128) -> Self {
        Self {
            num: ZCyc9::from_int(n),
            exp6: 0,
        }
    }

    #[inline]
    pub const fn from_cyc9(num: ZCyc9) -> Self {
        Self { num, exp6: 0 }
    }

    #[inline]
    pub const fn from_omega(z: ZOmega) -> Self {
        Self {
            num: z.to_cyc9(),
            exp6: 0,
        }
    }

    /// Exact element `num / 2 = (3 * num) / 6`.
    pub fn from_div2(num: ZCyc9) -> Self {
        Self::new(num.scale(3), 1)
    }

    /// Exact element `num / 3 = (2 * num) / 6`.
    pub fn from_div3(num: ZCyc9) -> Self {
        Self::new(num.scale(2), 1)
    }

    /// Exact element `num / 6`.
    pub fn from_div6(num: ZCyc9) -> Self {
        Self::new(num, 1)
    }

    /// Exact element `num / 12 = (3 * num) / 36`.
    pub fn from_div12(num: ZCyc9) -> Self {
        Self::new(num.scale(3), 2)
    }

    /// Exact algebraic radical `i / √3 = (ω - ω²) / 3`.
    pub fn i_over_sqrt3() -> Self {
        Self::from_div3(ZCyc9::OMEGA - ZCyc9::OMEGA_SQ)
    }

    /// Exact algebraic radical `i / √12 = (ω - ω²) / 6`.
    pub fn i_over_sqrt12() -> Self {
        Self::from_div6(ZCyc9::OMEGA - ZCyc9::OMEGA_SQ)
    }

    /// Exact 18th root of unity `z = -ζ₉⁵ = exp(iπ/9)`.
    pub fn mixer_phase() -> Self {
        Self::from_cyc9(-ZCyc9::pow_zeta(5))
    }

    /// Exact bare direction coin entries `a = (1 + ω) / 2`, `b = (1 - ω) / 2`
    /// satisfying `|a|² = 1/4`, `|b|² = 3/4`, and `a b* + b a* = 0`.
    pub fn bare_direction_coin() -> (Self, Self) {
        let a = Self::from_div2(ZCyc9::ONE + ZCyc9::OMEGA);
        let b = Self::from_div2(ZCyc9::ONE - ZCyc9::OMEGA);
        (a, b)
    }

    /// Divide out every factor of `6` common to all six coordinates of `num`.
    pub fn reduce(mut self) -> Self {
        if self.num == ZCyc9::ZERO {
            return Self::ZERO;
        }
        while self.exp6 > 0 && self.num.0.iter().all(|&x| x % 6 == 0) {
            for x in &mut self.num.0 {
                *x /= 6;
            }
            self.exp6 -= 1;
        }
        self
    }

    pub fn add_exact(self, rhs: Self) -> Self {
        let exp6 = self.exp6.max(rhs.exp6);
        let s1 = 6i128.pow(exp6 - self.exp6);
        let s2 = 6i128.pow(exp6 - rhs.exp6);
        Self::new(self.num.scale(s1) + rhs.num.scale(s2), exp6)
    }

    pub fn sub_exact(self, rhs: Self) -> Self {
        self.add_exact(rhs.neg_exact())
    }

    #[inline]
    pub fn neg_exact(self) -> Self {
        Self {
            num: -self.num,
            exp6: self.exp6,
        }
    }

    pub fn scale(self, s: i128) -> Self {
        Self::new(self.num.scale(s), self.exp6)
    }

    pub fn mul_exact(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.exp6 + rhs.exp6)
    }

    pub fn pow(self, mut exp: u32) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            exp >>= 1;
            if exp > 0 {
                base = base * base;
            }
        }
        acc
    }

    /// Complex conjugation preserves `exp6` because conjugation is an automorphism of `ℤ[ζ₉]`.
    pub fn conj(self) -> Self {
        Self::new(self.num.conj(), self.exp6)
    }

    /// Exact squared modulus `x * conj(x) ∈ ℤ[ζ₉][1/6]`.
    pub fn norm_sq(self) -> Self {
        self * self.conj()
    }

    /// Floating-point embedding into `ℂ`.
    pub fn to_c64(self) -> Complex64 {
        let denom = 6.0f64.powi(self.exp6 as i32);
        self.num.to_c64().scale(1.0 / denom)
    }
}

impl Add for Z9Dyadic6 {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_exact(rhs)
    }
}

impl Sub for Z9Dyadic6 {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_exact(rhs)
    }
}

impl Neg for Z9Dyadic6 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        self.neg_exact()
    }
}

impl Mul for Z9Dyadic6 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_exact(rhs)
    }
}

/// Exact `12 × 12` matrix over `ℤ[ζ₉][1/6]`.
pub type Mat12 = [[Z9Dyadic6; 12]; 12];

/// Exact `12 × 12` identity matrix over `ℤ[ζ₉][1/6]`.
pub fn mat12_identity() -> Mat12 {
    let mut out = [[Z9Dyadic6::ZERO; 12]; 12];
    for (i, row) in out.iter_mut().enumerate() {
        row[i] = Z9Dyadic6::ONE;
    }
    out
}

/// Exact `12 × 12` unitary mixer `M = I + (z - 1) J / 12` with `z = -ζ₉⁵ = exp(iπ/9)`.
///
/// Because `P = J / 12` is a rank-1 Hermitian projector (`P² = P`), `M` has eigenvalues
/// `z` (multiplicity 1) and `1` (multiplicity 11), satisfies `M Mᴴ = I`, and has exact
/// multiplicative order `18` (`M¹⁸ = I`, `M⁹ = I - J / 6`).
pub fn mat12_mixer() -> Mat12 {
    let z = -ZCyc9::pow_zeta(5);
    let off = Z9Dyadic6::from_div12(z - ZCyc9::ONE);
    let diag = Z9Dyadic6::ONE + off;
    let mut out = [[off; 12]; 12];
    for (i, row) in out.iter_mut().enumerate() {
        row[i] = diag;
    }
    out
}

/// Exact `12 × 12` matrix multiplication over `ℤ[ζ₉][1/6]`.
pub fn mat12_mul(a: &Mat12, b: &Mat12) -> Mat12 {
    let mut out = [[Z9Dyadic6::ZERO; 12]; 12];
    for i in 0..12 {
        for j in 0..12 {
            let mut acc = Z9Dyadic6::ZERO;
            for k in 0..12 {
                acc = acc + a[i][k] * b[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

/// Exact conjugate transpose `Aᴴ` over `ℤ[ζ₉][1/6]`.
pub fn mat12_conj_transpose(a: &Mat12) -> Mat12 {
    let mut out = [[Z9Dyadic6::ZERO; 12]; 12];
    for i in 0..12 {
        for j in 0..12 {
            out[i][j] = a[j][i].conj();
        }
    }
    out
}

/// Exact non-negative matrix power `A^n` by repeated matrix multiplication.
pub fn mat12_pow(a: &Mat12, n: u32) -> Mat12 {
    let mut acc = mat12_identity();
    for _ in 0..n {
        acc = mat12_mul(&acc, a);
    }
    acc
}

/// Exact matrix trace `∑_{i=0}^{11} A_{ii}`.
pub fn mat12_trace(a: &Mat12) -> Z9Dyadic6 {
    let mut acc = Z9Dyadic6::ZERO;
    for (i, row) in a.iter().enumerate() {
        acc = acc + row[i];
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zomega_minimal_polynomial_and_six_units() {
        assert_eq!(ZOmega::OMEGA * ZOmega::OMEGA, ZOmega::OMEGA_SQ);
        assert_eq!(
            ZOmega::OMEGA_SQ + ZOmega::OMEGA + ZOmega::ONE,
            ZOmega::ZERO
        );
        assert_eq!(ZOmega::OMEGA.pow(3), ZOmega::ONE);
        assert_eq!(ZOmega::OMEGA.conj(), ZOmega::OMEGA_SQ);

        let units = [
            ZOmega::ONE,
            ZOmega::NEG_ONE,
            ZOmega::OMEGA,
            -ZOmega::OMEGA,
            ZOmega::OMEGA_SQ,
            -ZOmega::OMEGA_SQ,
        ];
        for u in units {
            assert_eq!(u.norm(), 1);
            assert_eq!(u * u.conj(), ZOmega::ONE);
        }
    }

    #[test]
    fn zomega_norm_multiplicativity_and_embeddings() {
        for a in -3..=3 {
            for b in -3..=3 {
                let x = ZOmega::new(a, b);
                let xc = x.to_c64();
                assert!((xc.norm_sqr() - x.norm() as f64).abs() < 1e-12);
                assert_eq!(x * x.conj(), ZOmega::from_int(x.norm()));
                for c in -2..=2 {
                    for d in -2..=2 {
                        let y = ZOmega::new(c, d);
                        assert_eq!((x * y).norm(), x.norm() * y.norm());
                        assert_eq!((x * y).to_cyc9(), x.to_cyc9() * y.to_cyc9());
                    }
                }
            }
        }
    }

    #[test]
    fn zcyc9_minimal_polynomial_and_order_nine() {
        assert_eq!(ZCyc9::ZETA.pow(3), ZCyc9::OMEGA);
        assert_eq!(
            ZCyc9::ZETA.pow(6) + ZCyc9::ZETA.pow(3) + ZCyc9::ONE,
            ZCyc9::ZERO
        );
        assert_eq!(ZCyc9::ZETA.pow(9), ZCyc9::ONE);
        for k in 1..9 {
            assert_ne!(ZCyc9::ZETA.pow(k), ZCyc9::ONE);
            assert_eq!(ZCyc9::ZETA.pow(k), ZCyc9::pow_zeta(k as i32));
        }
    }

    #[test]
    fn zcyc9_conjugation_involution_homomorphism_and_c64() {
        let samples = [
            ZCyc9([1, -2, 3, -1, 4, -5]),
            ZCyc9([0, 1, 0, -1, 2, 1]),
            ZCyc9([-3, 0, 2, 5, -1, 0]),
            ZCyc9::pow_zeta(5),
        ];
        for &x in &samples {
            assert_eq!(x.conj().conj(), x);
            let diff = x.conj().to_c64() - x.to_c64().conj();
            assert!(diff.norm() < 1e-12);
            for &y in &samples {
                assert_eq!((x * y).conj(), x.conj() * y.conj());
                assert_eq!((x + y).conj(), x.conj() + y.conj());
                let prod_diff = (x * y).to_c64() - x.to_c64() * y.to_c64();
                assert!(prod_diff.norm() < 1e-11);
            }
        }
    }

    #[test]
    fn z9dyadic6_canonical_uniqueness_and_reduction() {
        let one_third_a = Z9Dyadic6::new(ZCyc9::from_int(2), 1);
        let one_third_b = Z9Dyadic6::new(ZCyc9::from_int(12), 2);
        let one_third_c = Z9Dyadic6::from_div3(ZCyc9::ONE);
        assert_eq!(one_third_a, one_third_b);
        assert_eq!(one_third_a, one_third_c);
        assert_eq!(one_third_a.exp6, 1);

        let sum = Z9Dyadic6::from_div2(ZCyc9::ONE)
            + Z9Dyadic6::from_div3(ZCyc9::ONE)
            + Z9Dyadic6::from_div6(ZCyc9::ONE);
        assert_eq!(sum, Z9Dyadic6::ONE);
        assert_eq!(sum.exp6, 0);

        let zero = Z9Dyadic6::new(ZCyc9::ZERO, 5);
        assert_eq!(zero, Z9Dyadic6::ZERO);
        assert_eq!(zero.exp6, 0);
    }

    #[test]
    fn exact_i_over_sqrt3_and_i_over_sqrt12_identities() {
        let r3 = Z9Dyadic6::i_over_sqrt3();
        let r12 = Z9Dyadic6::i_over_sqrt12();

        // (i / sqrt(3))^2 == -1/3 and (i / sqrt(12))^2 == -1/12
        assert_eq!(r3 * r3, Z9Dyadic6::from_div3(ZCyc9::NEG_ONE));
        assert_eq!(r12 * r12, Z9Dyadic6::from_div12(ZCyc9::NEG_ONE));
        assert_eq!(r12.scale(2), r3);
        assert_eq!(r3.conj(), -r3);
        assert_eq!(r12.conj(), -r12);

        let r3_c = r3.to_c64();
        let r12_c = r12.to_c64();
        assert!((r3_c.re).abs() < 1e-14);
        assert!((r3_c.im - 1.0 / 3.0f64.sqrt()).abs() < 1e-14);
        assert!((r12_c.re).abs() < 1e-14);
        assert!((r12_c.im - 1.0 / 12.0f64.sqrt()).abs() < 1e-14);
    }

    #[test]
    fn bare_direction_coin_exact_unitarity() {
        let (a, b) = Z9Dyadic6::bare_direction_coin();
        let quarter = Z9Dyadic6::from_div2(ZCyc9::ONE) * Z9Dyadic6::from_div2(ZCyc9::ONE);
        let three_quarters = quarter.scale(3);

        assert_eq!(a.norm_sq(), quarter);
        assert_eq!(b.norm_sq(), three_quarters);
        assert_eq!(a.norm_sq() + b.norm_sq(), Z9Dyadic6::ONE);
        assert_eq!(a * b.conj() + b * a.conj(), Z9Dyadic6::ZERO);
    }

    #[test]
    fn mixer_phase_exact_order_18_and_c64_embedding() {
        let z = Z9Dyadic6::mixer_phase();
        assert_eq!(z.norm_sq(), Z9Dyadic6::ONE);
        assert_eq!(z.pow(9), Z9Dyadic6::NEG_ONE);
        assert_eq!(z.pow(18), Z9Dyadic6::ONE);
        for k in 1..18 {
            assert_ne!(z.pow(k), Z9Dyadic6::ONE);
        }
        let zc = z.to_c64();
        let expected = Complex64::new((PI / 9.0).cos(), (PI / 9.0).sin());
        assert!((zc - expected).norm() < 1e-14);
    }

    #[test]
    fn mixer_mat12_exact_unitarity() {
        let m = mat12_mixer();
        let m_dag = mat12_conj_transpose(&m);
        let id = mat12_identity();
        assert_eq!(mat12_mul(&m, &m_dag), id);
        assert_eq!(mat12_mul(&m_dag, &m), id);
    }

    #[test]
    fn mixer_mat12_exact_order_18_zero_drift() {
        let m = mat12_mixer();
        let id = mat12_identity();

        let mut cur = id;
        for step in 1..=18 {
            cur = mat12_mul(&cur, &m);
            if step < 18 {
                assert_ne!(cur, id, "M^{step} must not equal I");
            }
            if step == 9 {
                // Exact Grover reflection M^9 = I - J / 6
                let off = Z9Dyadic6::from_div6(ZCyc9::NEG_ONE);
                let diag = Z9Dyadic6::ONE + off;
                for (i, row) in cur.iter().enumerate() {
                    for (j, &val) in row.iter().enumerate() {
                        let expected = if i == j { diag } else { off };
                        assert_eq!(val, expected);
                    }
                }
            }
        }
        assert_eq!(cur, id);
        for row in &cur {
            for val in row {
                assert_eq!(val.exp6, 0);
            }
        }
        assert_eq!(mat12_pow(&m, 18), id);
    }

    #[test]
    fn mixer_mat12_exact_trace_and_eigenspaces() {
        let m = mat12_mixer();
        let z = Z9Dyadic6::mixer_phase();
        // Tr(M) = 11 + z
        assert_eq!(mat12_trace(&m), Z9Dyadic6::from_int(11) + z);

        // All-ones eigenvector has exact eigenvalue z
        for row in &m {
            let row_sum = row
                .iter()
                .copied()
                .fold(Z9Dyadic6::ZERO, |acc, v| acc + v);
            assert_eq!(row_sum, z);
        }

        // Every orthogonal basis vector e_0 - e_k (k = 1..11) is fixed identically by M
        for k in 1..12 {
            for (i, row) in m.iter().enumerate() {
                let image_i = row[0] - row[k];
                let expected = if i == 0 {
                    Z9Dyadic6::ONE
                } else if i == k {
                    Z9Dyadic6::NEG_ONE
                } else {
                    Z9Dyadic6::ZERO
                };
                assert_eq!(image_i, expected);
            }
        }
    }

    #[test]
    fn ring_axioms_associativity_and_distributivity() {
        let x = Z9Dyadic6::new(ZCyc9([1, -1, 2, 0, -3, 1]), 1);
        let y = Z9Dyadic6::new(ZCyc9([0, 2, -1, 3, 1, -2]), 2);
        let z = Z9Dyadic6::i_over_sqrt12() + Z9Dyadic6::mixer_phase();

        assert_eq!((x * y) * z, x * (y * z));
        assert_eq!(x * (y + z), x * y + x * z);
        assert_eq!(x * y, y * x);
        assert_eq!((x * y).conj(), x.conj() * y.conj());
        assert_eq!((x - y) + y, x);
    }
}
