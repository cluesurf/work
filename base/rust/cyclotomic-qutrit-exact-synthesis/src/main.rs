#![forbid(unsafe_code)]

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;

/// Exact element of Z[zeta_9] = Z[x] / (x^6 + x^3 + 1), stored as
/// c[0] + c[1]*z + c[2]*z^2 + c[3]*z^3 + c[4]*z^4 + c[5]*z^5.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Zeta9Int {
    c: [BigInt; 6],
}

impl Zeta9Int {
    fn zero() -> Self {
        Self {
            c: std::array::from_fn(|_| BigInt::zero()),
        }
    }

    fn one() -> Self {
        Self::from_i64(1)
    }

    fn from_i64(v: i64) -> Self {
        let mut c = std::array::from_fn(|_| BigInt::zero());
        c[0] = BigInt::from(v);
        Self { c }
    }

    fn zeta_pow(k: usize) -> Self {
        let r = k % 9;
        let mut c = std::array::from_fn(|_| BigInt::zero());
        match r {
            0..=5 => c[r] = BigInt::one(),
            6 => {
                c[0] = BigInt::from(-1);
                c[3] = BigInt::from(-1);
            }
            7 => {
                c[1] = BigInt::from(-1);
                c[4] = BigInt::from(-1);
            }
            8 => {
                c[2] = BigInt::from(-1);
                c[5] = BigInt::from(-1);
            }
            _ => unreachable!(),
        }
        Self { c }
    }

    fn is_zero(&self) -> bool {
        self.c.iter().all(|x| x.is_zero())
    }

    fn add(&self, other: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] + &other.c[i]),
        }
    }

    fn sub(&self, other: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] - &other.c[i]),
        }
    }

    fn scale_bigint(&self, s: &BigInt) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] * s),
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let mut raw: [BigInt; 11] = std::array::from_fn(|_| BigInt::zero());
        for i in 0..6 {
            if self.c[i].is_zero() {
                continue;
            }
            for j in 0..6 {
                if other.c[j].is_zero() {
                    continue;
                }
                raw[i + j] += &self.c[i] * &other.c[j];
            }
        }
        // Reduce modulo x^6 + x^3 + 1:
        // x^6 = -x^3 - 1
        // x^7 = -x^4 - x
        // x^8 = -x^5 - x^2
        // x^9 = 1
        // x^10 = x
        let mut c: [BigInt; 6] = std::array::from_fn(|i| raw[i].clone());
        // x^6
        c[0] -= &raw[6];
        c[3] -= &raw[6];
        // x^7
        c[1] -= &raw[7];
        c[4] -= &raw[7];
        // x^8
        c[2] -= &raw[8];
        c[5] -= &raw[8];
        // x^9
        c[0] += &raw[9];
        // x^10
        c[1] += &raw[10];
        Self { c }
    }

    /// Complex conjugation: zeta_9 |-> zeta_9^8 = -zeta_9^5 - zeta_9^2.
    fn conj(&self) -> Self {
        // conj(c0) = c0
        // conj(c1*z) = c1*(-z^5 - z^2)
        // conj(c2*z^2) = c2*(-z^4 - z)
        // conj(c3*z^3) = c3*(-z^3 - 1)
        // conj(c4*z^4) = c4*z^5
        // conj(c5*z^5) = c5*z^4
        let c0 = &self.c[0] - &self.c[3];
        let c1 = -&self.c[2];
        let c2 = -&self.c[1];
        let c3 = -&self.c[3];
        let c4 = &self.c[5] - &self.c[2];
        let c5 = &self.c[4] - &self.c[1];
        Self {
            c: [c0, c1, c2, c3, c4, c5],
        }
    }

    fn is_divisible_by_6(&self) -> bool {
        let six = BigInt::from(6);
        self.c.iter().all(|x| (x % &six).is_zero())
    }

    fn div_exact_6(&self) -> Self {
        let six = BigInt::from(6);
        Self {
            c: std::array::from_fn(|i| &self.c[i] / &six),
        }
    }

    /// Exact squared modulus |z|^2 = z * conj(z) in Z[zeta_9].
    fn abs_sq(&self) -> Self {
        self.mul(&self.conj())
    }

    /// Check if this element is an exact integer (c1..c5 all zero), returning c0.
    fn as_integer(&self) -> Option<BigInt> {
        if self.c[1..].iter().all(|x| x.is_zero()) {
            Some(self.c[0].clone())
        } else {
            None
        }
    }
}

/// Exact element of Z[zeta_9][1/6], stored canonically as num / 6^sde.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Zeta9Ring6 {
    num: Zeta9Int,
    sde: u32,
}

impl Zeta9Ring6 {
    fn zero() -> Self {
        Self {
            num: Zeta9Int::zero(),
            sde: 0,
        }
    }

    fn one() -> Self {
        Self {
            num: Zeta9Int::one(),
            sde: 0,
        }
    }

    fn from_int(num: Zeta9Int, sde: u32) -> Self {
        let mut v = Self { num, sde };
        v.reduce();
        v
    }

    fn reduce(&mut self) {
        if self.num.is_zero() {
            self.sde = 0;
            return;
        }
        while self.sde > 0 && self.num.is_divisible_by_6() {
            self.num = self.num.div_exact_6();
            self.sde -= 1;
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn add(&self, other: &Self) -> Self {
        let target_sde = self.sde.max(other.sde);
        let s_self = BigInt::from(6).pow(target_sde - self.sde);
        let s_other = BigInt::from(6).pow(target_sde - other.sde);
        let num = self
            .num
            .scale_bigint(&s_self)
            .add(&other.num.scale_bigint(&s_other));
        Self::from_int(num, target_sde)
    }

    fn sub(&self, other: &Self) -> Self {
        let target_sde = self.sde.max(other.sde);
        let s_self = BigInt::from(6).pow(target_sde - self.sde);
        let s_other = BigInt::from(6).pow(target_sde - other.sde);
        let num = self
            .num
            .scale_bigint(&s_self)
            .sub(&other.num.scale_bigint(&s_other));
        Self::from_int(num, target_sde)
    }

    fn mul(&self, other: &Self) -> Self {
        let num = self.num.mul(&other.num);
        Self::from_int(num, self.sde + other.sde)
    }

    fn conj(&self) -> Self {
        Self {
            num: self.num.conj(),
            sde: self.sde,
        }
    }

    fn abs_sq(&self) -> Self {
        Self::from_int(self.num.abs_sq(), self.sde * 2)
    }

    /// If this element is an exact rational number, convert it to BigRational.
    fn as_rational(&self) -> Option<BigRational> {
        self.num
            .as_integer()
            .map(|n| BigRational::new(n, BigInt::from(6).pow(self.sde)))
    }
}

/// Exact 3x3 matrix over Z[zeta_9][1/6].
#[derive(Clone, Debug, PartialEq, Eq)]
struct Mat3 {
    e: [[Zeta9Ring6; 3]; 3],
}

impl Mat3 {
    fn identity() -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        for i in 0..3 {
            e[i][i] = Zeta9Ring6::one();
        }
        Self { e }
    }

    fn diag(d0: Zeta9Ring6, d1: Zeta9Ring6, d2: Zeta9Ring6) -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        e[0][0] = d0;
        e[1][1] = d1;
        e[2][2] = d2;
        Self { e }
    }

    fn mul(&self, other: &Self) -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        for i in 0..3 {
            for j in 0..3 {
                let mut acc = Zeta9Ring6::zero();
                for k in 0..3 {
                    acc = acc.add(&self.e[i][k].mul(&other.e[k][j]));
                }
                e[i][j] = acc;
            }
        }
        Self { e }
    }

    fn dagger(&self) -> Self {
        let e = std::array::from_fn(|i| std::array::from_fn(|j| self.e[j][i].conj()));
        Self { e }
    }

    fn apply_vec(&self, v: &[Zeta9Ring6; 3]) -> [Zeta9Ring6; 3] {
        std::array::from_fn(|i| {
            let mut acc = Zeta9Ring6::zero();
            for j in 0..3 {
                acc = acc.add(&self.e[i][j].mul(&v[j]));
            }
            acc
        })
    }

    fn sde(&self) -> u32 {
        let mut m = 0;
        for i in 0..3 {
            for j in 0..3 {
                if !self.e[i][j].is_zero() && self.e[i][j].sde > m {
                    m = self.e[i][j].sde;
                }
            }
        }
        m
    }

    fn is_exact_unitary(&self) -> bool {
        let id = Self::identity();
        self.dagger().mul(self) == id && self.mul(&self.dagger()) == id
    }
}

/// Canonical qutrit Clifford+T generators in U(3; Z[zeta_9][1/6]).
fn gate_h3() -> Mat3 {
    // H_3' = ((omega^2 - omega) / 3) * F_3 = (-i / sqrt(3)) * F_3
    // In Z[zeta_9][1/6], (omega^2 - omega) / 3 = (2 * (omega^2 - omega)) / 6.
    let omega = Zeta9Int::zeta_pow(3);
    let omega2 = Zeta9Int::zeta_pow(6);
    let factor = Zeta9Ring6::from_int(omega2.sub(&omega).scale_bigint(&BigInt::from(2)), 1);

    let f = [
        [Zeta9Int::one(), Zeta9Int::one(), Zeta9Int::one()],
        [Zeta9Int::one(), omega.clone(), omega2.clone()],
        [Zeta9Int::one(), omega2, omega],
    ];
    let e = std::array::from_fn(|i| {
        std::array::from_fn(|j| factor.mul(&Zeta9Ring6::from_int(f[i][j].clone(), 0)))
    });
    Mat3 { e }
}

fn gate_s3() -> Mat3 {
    Mat3::diag(
        Zeta9Ring6::one(),
        Zeta9Ring6::one(),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(3), 0),
    )
}

fn gate_t3() -> Mat3 {
    Mat3::diag(
        Zeta9Ring6::one(),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(1), 0),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(8), 0),
    )
}

fn gate_x3() -> Mat3 {
    let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
    e[0][2] = Zeta9Ring6::one();
    e[1][0] = Zeta9Ring6::one();
    e[2][1] = Zeta9Ring6::one();
    Mat3 { e }
}

fn gate_z3() -> Mat3 {
    Mat3::diag(
        Zeta9Ring6::one(),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(3), 0),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(6), 0),
    )
}

/// Exact qutrit phase oracle O_t^(omega) = I_3 + (omega - 1) |t><t|.
fn gate_omega_oracle(target: usize) -> Mat3 {
    let mut m = Mat3::identity();
    m.e[target][target] = Zeta9Ring6::from_int(Zeta9Int::zeta_pow(3), 0);
    m
}

/// Exact qutrit omega-diffusion operator D_3^(omega) = I_3 + ((omega - 1)/3) J_3.
fn gate_omega_diffusion() -> Mat3 {
    let omega_minus_1 = Zeta9Int::zeta_pow(3).sub(&Zeta9Int::one());
    let coeff = Zeta9Ring6::from_int(omega_minus_1.scale_bigint(&BigInt::from(2)), 1);
    let mut e = std::array::from_fn(|_| std::array::from_fn(|_| coeff.clone()));
    for i in 0..3 {
        e[i][i] = e[i][i].add(&Zeta9Ring6::one());
    }
    Mat3 { e }
}

/// Exact 2-qutrit (9x9) state vector probability of target (t1, t2) under tensor product
/// (D_3^(omega) otimes D_3^(omega)) (O_{t1}^(omega) otimes O_{t2}^(omega)) (|s> otimes |s>).
fn exact_9_item_amplification(t1: usize, t2: usize) -> BigRational {
    let h = gate_h3();
    let d = gate_omega_diffusion();
    let e0 = [Zeta9Ring6::one(), Zeta9Ring6::zero(), Zeta9Ring6::zero()];
    let s = h.apply_vec(&e0); // -i |s>

    let o1 = gate_omega_oracle(t1);
    let o2 = gate_omega_oracle(t2);
    let out1 = d.apply_vec(&o1.apply_vec(&s));
    let out2 = d.apply_vec(&o2.apply_vec(&s));

    // Check full 9-dimensional tensor state: target amplitude is out1[t1] * out2[t2],
    // and all non-target amplitudes must be identically zero.
    let mut target_prob = BigRational::zero();
    for i in 0..3 {
        for j in 0..3 {
            let amp = out1[i].mul(&out2[j]);
            if i == t1 && j == t2 {
                target_prob = amp
                    .abs_sq()
                    .as_rational()
                    .expect("target probability must be exact rational");
            } else {
                assert!(amp.is_zero(), "non-target amplitude must be identically zero");
            }
        }
    }
    target_prob
}

/// Floating-point f64 approximate control for comparison against exact Z[zeta_9][1/6].
#[derive(Clone, Copy)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }
    fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }
    fn add(self, o: Self) -> Self {
        Self::new(self.re + o.re, self.im + o.im)
    }
    fn mul(self, o: Self) -> Self {
        Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    fn conj(self) -> Self {
        Self::new(self.re, -self.im)
    }
    fn abs_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

fn f64_mat_mul(a: &[[C64; 3]; 3], b: &[[C64; 3]; 3]) -> [[C64; 3]; 3] {
    let mut out = [[C64::zero(); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut acc = C64::zero();
            for k in 0..3 {
                acc = acc.add(a[i][k].mul(b[k][j]));
            }
            out[i][j] = acc;
        }
    }
    out
}

fn f64_unitarity_error_frobenius(u: &[[C64; 3]; 3]) -> f64 {
    let mut ud = [[C64::zero(); 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            ud[i][j] = u[j][i].conj();
        }
    }
    let prod = f64_mat_mul(&ud, u);
    let mut err_sq = 0.0;
    for i in 0..3 {
        for j in 0..3 {
            let target = if i == j { C64::one() } else { C64::zero() };
            let dr = prod[i][j].re - target.re;
            let di = prod[i][j].im - target.im;
            err_sq += dr * dr + di * di;
        }
    }
    err_sq.sqrt()
}

fn f64_h3_t3_drift(steps: usize) -> f64 {
    let tau = 2.0 * std::f64::consts::PI;
    let w = C64::new((tau / 3.0).cos(), (tau / 3.0).sin());
    let w2 = C64::new((2.0 * tau / 3.0).cos(), (2.0 * tau / 3.0).sin());
    let z9 = C64::new((tau / 9.0).cos(), (tau / 9.0).sin());
    let z9_8 = z9.conj();
    let inv_s3 = C64::new(0.0, -1.0 / 3.0_f64.sqrt());
    let h = [
        [inv_s3, inv_s3, inv_s3],
        [inv_s3, inv_s3.mul(w), inv_s3.mul(w2)],
        [inv_s3, inv_s3.mul(w2), inv_s3.mul(w)],
    ];
    let t = [
        [C64::one(), C64::zero(), C64::zero()],
        [C64::zero(), z9, C64::zero()],
        [C64::zero(), C64::zero(), z9_8],
    ];
    let step = f64_mat_mul(&h, &t);
    let mut acc = [
        [C64::one(), C64::zero(), C64::zero()],
        [C64::zero(), C64::one(), C64::zero()],
        [C64::zero(), C64::zero(), C64::one()],
    ];
    for _ in 0..steps {
        acc = f64_mat_mul(&acc, &step);
    }
    f64_unitarity_error_frobenius(&acc)
}

/// Approximate 3-item qutrit amplification with phase error eps (f64 control).
fn f64_approx_amplification_leakage(eps: f64) -> f64 {
    let phi = 2.0 * std::f64::consts::PI / 3.0 + eps;
    let w = C64::new(phi.cos(), phi.sin());
    let s = [1.0 / 3.0_f64.sqrt(); 3];
    // Apply O_0^(w) to |s>:
    let mut v = [
        C64::new(s[0], 0.0).mul(w),
        C64::new(s[1], 0.0),
        C64::new(s[2], 0.0),
    ];
    // Apply D_3^(w) = I + (w - 1) |s><s|:
    let mut inner = C64::zero();
    for i in 0..3 {
        inner = inner.add(v[i].mul(C64::new(s[i], 0.0)));
    }
    let wm1 = C64::new(w.re - 1.0, w.im);
    let coeff = wm1.mul(inner);
    for i in 0..3 {
        v[i] = v[i].add(coeff.mul(C64::new(s[i], 0.0)));
    }
    let p_success = v[0].abs_sq();
    (1.0 - p_success).max(0.0)
}

/// Exact [[11, 1, 5]]_3 ternary Golay active-decoded logical error polynomial:
///   p_out(p) = 1 - sum_{w=0}^{11} (A_w_good / 2^w) * (1 - p)^{11 - w} * p^w
/// where A_w_good counts the weight-w vectors in F_3^11 within Hamming distance <= 2
/// of the [11, 5, 6]_3 dual Golay code G_11^perp (weight distribution {0:1, 6:132, 9:110}).
/// Exact cubic noise suppression: p_out(p) = 165 * p^3 * (1 - p)^8 + O(p^4).
fn golay_11_1_5_active_p_out(p: &BigRational) -> BigRational {
    const A_GOOD: [u64; 12] = [
        1, 22, 220, 0, 1980, 4752, 10824, 13200, 14190, 9020, 4400, 440,
    ];
    let one = BigRational::one();
    let q = &one - p;
    let mut p_ok = BigRational::zero();
    for (w, &a_w) in A_GOOD.iter().enumerate() {
        if a_w == 0 {
            continue;
        }
        let coeff = BigRational::new(BigInt::from(a_w), BigInt::from(1u64 << w));
        let term = coeff * q.pow((11 - w) as i32) * p.pow(w as i32);
        p_ok += term;
    }
    one - p_ok
}

/// Exact [[11, 1, 5]]_3 ternary Golay post-selected magic-state distillation polynomial
/// (Anwar-Campbell-Browne 2012):
///   P_good(p) = (1 - p)^11 + 132*(1 - p)^5*(p/2)^6 + 110*(1 - p)^2*(p/2)^9
///   P_bad(p)  = 132*(1 - p)^6*(p/2)^5 + 330*(1 - p)^3*(p/2)^8 + 24*(p/2)^11
///   p_out_post(p) = P_bad(p) / (P_good(p) + P_bad(p)) = (33/8) p^5 + O(p^6).
fn golay_11_1_5_postselected(p: &BigRational) -> (BigRational, BigRational) {
    let one = BigRational::one();
    let q = &one - p;
    let half_p = p / BigRational::from_integer(BigInt::from(2));

    let p_good = q.pow(11)
        + BigRational::from_integer(BigInt::from(132)) * q.pow(5) * half_p.pow(6)
        + BigRational::from_integer(BigInt::from(110)) * q.pow(2) * half_p.pow(9);
    let p_bad = BigRational::from_integer(BigInt::from(132)) * q.pow(6) * half_p.pow(5)
        + BigRational::from_integer(BigInt::from(330)) * q.pow(3) * half_p.pow(8)
        + BigRational::from_integer(BigInt::from(24)) * half_p.pow(11);
    let p_acc = &p_good + &p_bad;
    let p_out = &p_bad / &p_acc;
    (p_out, p_acc)
}

fn rational_to_f64(r: &BigRational) -> f64 {
    // Scale to 10^15 precision for clean f64 readout without overflow on large BigInt.
    let scale = BigInt::from(1_000_000_000_000_000_i64);
    let scaled = (r.numer() * &scale) / r.denom();
    scaled.to_f64().unwrap_or(0.0) / 1e15
}

fn bisect_threshold<F>(f: F, lo_init: BigRational, hi_init: BigRational, iters: usize) -> (BigRational, BigRational)
where
    F: Fn(&BigRational) -> BigRational,
{
    let mut lo = lo_init;
    let mut hi = hi_init;
    let two = BigRational::from_integer(BigInt::from(2));
    for _ in 0..iters {
        let mid = (&lo + &hi) / &two;
        let val = f(&mid);
        if val < mid {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (lo, hi)
}

#[derive(Serialize)]
struct RingVerification {
    zeta9_pow_9_eq_1: bool,
    cyclotomic_phi9_eq_0: bool,
    zeta9_unit_modulus: bool,
    omega_minus_omega2_sq_eq_neg3: bool,
    sde_subadditivity_verified_pairs: usize,
}

#[derive(Serialize)]
struct GateWordRecord {
    word: String,
    t3_count: usize,
    h3_count: usize,
    sde_6: u32,
    exact_unitary_zero_error: bool,
    f64_frobenius_drift: f64,
}

#[derive(Serialize)]
struct AmplificationRecord {
    algorithm: String,
    items: usize,
    exact_prob_rational: String,
    exact_prob_eq_one: bool,
    exact_leakage: String,
}

#[derive(Serialize)]
struct ApproxControlRecord {
    phase_error_radians: f64,
    f64_leakage: f64,
}

#[derive(Serialize)]
struct DistillationGridPoint {
    p_input_rational: String,
    p_input_f64: f64,
    active_p_out_rational: String,
    active_p_out_f64: f64,
    active_ratio_p_out_over_p3: f64,
    active_strict_contraction: bool,
    postselected_p_out_f64: f64,
    postselected_accept_prob_f64: f64,
    postselected_strict_contraction: bool,
}

#[derive(Serialize)]
struct DistillationReport {
    code_parameters: String,
    dual_weight_distribution: String,
    active_leading_order: String,
    active_threshold_lower_f64: f64,
    active_threshold_upper_f64: f64,
    postselected_leading_order: String,
    postselected_threshold_lower_f64: f64,
    postselected_threshold_upper_f64: f64,
    grid: Vec<DistillationGridPoint>,
}

#[derive(Serialize)]
struct ResultsPayload {
    ring_verification: RingVerification,
    generator_unitarity: Vec<GateWordRecord>,
    gate_word_sde_growth: Vec<GateWordRecord>,
    f64_1000_step_drift: f64,
    exact_amplification: Vec<AmplificationRecord>,
    f64_approx_control: Vec<ApproxControlRecord>,
    golay_11_1_5_distillation: DistillationReport,
}

#[derive(Serialize)]
struct FinalResults {
    payload: ResultsPayload,
    payload_sha256: String,
}

fn main() {
    // 1. Exact ring Z[zeta_9][1/6] verification.
    let z = Zeta9Int::zeta_pow(1);
    let mut z_pow_9 = Zeta9Int::one();
    for _ in 0..9 {
        z_pow_9 = z_pow_9.mul(&z);
    }
    let zeta9_pow_9_eq_1 = z_pow_9 == Zeta9Int::one();

    let phi9 = Zeta9Int::zeta_pow(6)
        .add(&Zeta9Int::zeta_pow(3))
        .add(&Zeta9Int::one());
    let cyclotomic_phi9_eq_0 = phi9.is_zero();

    let zeta9_unit_modulus = z.mul(&z.conj()) == Zeta9Int::one();

    let diff = Zeta9Int::zeta_pow(3).sub(&Zeta9Int::zeta_pow(6));
    let omega_minus_omega2_sq_eq_neg3 = diff.mul(&diff) == Zeta9Int::from_i64(-3);

    assert!(zeta9_pow_9_eq_1);
    assert!(cyclotomic_phi9_eq_0);
    assert!(zeta9_unit_modulus);
    assert!(omega_minus_omega2_sq_eq_neg3);

    // Verify sde_6(x * y) <= sde_6(x) + sde_6(y) across 36 deterministic ring element pairs.
    let samples = [
        Zeta9Ring6::from_int(Zeta9Int::from_i64(2), 1),
        Zeta9Ring6::from_int(Zeta9Int::from_i64(3), 1),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(1), 0),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(3).sub(&Zeta9Int::zeta_pow(6)), 1),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(2).add(&Zeta9Int::from_i64(5)), 2),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(5).sub(&Zeta9Int::from_i64(2)), 2),
    ];
    let mut sde_pairs = 0usize;
    for a in &samples {
        for b in &samples {
            assert_eq!(a.add(b).sub(b), *a);
            let prod = a.mul(b);
            assert!(prod.sde <= a.sde + b.sde);
            sde_pairs += 1;
        }
    }

    // 2. Exact 3x3 qutrit unitary gate synthesis & sde(U) growth.
    let h3 = gate_h3();
    let s3 = gate_s3();
    let t3 = gate_t3();
    let x3 = gate_x3();
    let z3 = gate_z3();
    let d3_w = gate_omega_diffusion();

    let generators = [
        ("H3_prime", &h3, 0, 1),
        ("S3", &s3, 0, 0),
        ("T3", &t3, 1, 0),
        ("X3", &x3, 0, 0),
        ("Z3", &z3, 0, 0),
        ("D3_omega", &d3_w, 0, 0),
    ];
    let mut generator_unitarity = Vec::new();
    for (name, mat, tc, hc) in generators {
        let exact_u = mat.is_exact_unitary();
        assert!(exact_u, "generator {} must be exact unitary", name);
        generator_unitarity.push(GateWordRecord {
            word: name.to_string(),
            t3_count: tc,
            h3_count: hc,
            sde_6: mat.sde(),
            exact_unitary_zero_error: exact_u,
            f64_frobenius_drift: 0.0,
        });
    }

    let step = h3.mul(&t3);
    let mut word_mat = Mat3::identity();
    let mut gate_word_sde_growth = Vec::new();
    for m in 1..=8 {
        word_mat = word_mat.mul(&step);
        let exact_u = word_mat.is_exact_unitary();
        assert!(exact_u, "(H3' T3)^{} must be exact unitary", m);
        assert!(word_mat.sde() <= m as u32);
        gate_word_sde_growth.push(GateWordRecord {
            word: format!("(H3' T3)^{}", m),
            t3_count: m,
            h3_count: m,
            sde_6: word_mat.sde(),
            exact_unitary_zero_error: exact_u,
            f64_frobenius_drift: f64_h3_t3_drift(m),
        });
    }
    let f64_1000_step_drift = f64_h3_t3_drift(1000);
    assert!(f64_1000_step_drift > 0.0);

    // 3. Exact probability-1 (1/1 BigRational) phase kickback & 3-item / 9-item amplification.
    let e0 = [Zeta9Ring6::one(), Zeta9Ring6::zero(), Zeta9Ring6::zero()];
    let s_vec = h3.apply_vec(&e0); // -i |s>
    let h3_dag = h3.dagger();

    let mut exact_amplification = Vec::new();

    // 3a. Qutrit phase kickback for a = 0, 1, 2: H3'^\dagger Z3^a H3' |0> = |a>.
    let mut za = Mat3::identity();
    for a in 0..3 {
        let out = h3_dag.apply_vec(&za.apply_vec(&s_vec));
        let p = out[a]
            .abs_sq()
            .as_rational()
            .expect("kickback probability must be exact rational");
        assert_eq!(p, BigRational::one());
        for j in 0..3 {
            if j != a {
                assert!(out[j].is_zero());
            }
        }
        exact_amplification.push(AmplificationRecord {
            algorithm: format!("qutrit_phase_kickback_a={}", a),
            items: 3,
            exact_prob_rational: format!("{}/{}", p.numer(), p.denom()),
            exact_prob_eq_one: p == BigRational::one(),
            exact_leakage: "0/1".to_string(),
        });
        za = za.mul(&z3);
    }

    // 3b. 3-item exact omega-phase-matched amplification for t = 0, 1, 2.
    for t in 0..3 {
        let o_t = gate_omega_oracle(t);
        let out = d3_w.apply_vec(&o_t.apply_vec(&s_vec));
        let p = out[t]
            .abs_sq()
            .as_rational()
            .expect("3-item amplification probability must be exact rational");
        assert_eq!(p, BigRational::one());
        for j in 0..3 {
            if j != t {
                assert!(out[j].is_zero());
            }
        }
        exact_amplification.push(AmplificationRecord {
            algorithm: format!("qutrit_3item_exact_amp_t={}", t),
            items: 3,
            exact_prob_rational: format!("{}/{}", p.numer(), p.denom()),
            exact_prob_eq_one: p == BigRational::one(),
            exact_leakage: "0/1".to_string(),
        });
    }

    // 3c. 9-item (2-qutrit) exact amplification for all 9 targets (t1, t2).
    let mut all_nine_exact_one = true;
    for t1 in 0..3 {
        for t2 in 0..3 {
            let p = exact_9_item_amplification(t1, t2);
            if p != BigRational::one() {
                all_nine_exact_one = false;
            }
        }
    }
    assert!(all_nine_exact_one);
    exact_amplification.push(AmplificationRecord {
        algorithm: "two_qutrit_9item_exact_amp_all_9_targets".to_string(),
        items: 9,
        exact_prob_rational: "1/1".to_string(),
        exact_prob_eq_one: all_nine_exact_one,
        exact_leakage: "0/1".to_string(),
    });

    // f64 approximate control with small phase errors.
    let f64_approx_control: Vec<ApproxControlRecord> = [1e-6_f64, 1e-4, 1e-2, 1e-1]
        .iter()
        .map(|&eps| ApproxControlRecord {
            phase_error_radians: eps,
            f64_leakage: f64_approx_amplification_leakage(eps),
        })
        .collect();

    // 4. Exact [[11, 1, 5]]_3 ternary Golay magic-state distillation polynomial.
    let grid_nums = [1i64, 5, 10, 15, 20, 25];
    let mut grid = Vec::new();
    for &num in &grid_nums {
        let p = BigRational::new(BigInt::from(num), BigInt::from(100));
        let active_out = golay_11_1_5_active_p_out(&p);
        let (post_out, post_acc) = golay_11_1_5_postselected(&p);
        let p_f = rational_to_f64(&p);
        let act_f = rational_to_f64(&active_out);
        let ratio_p3 = act_f / (p_f * p_f * p_f);
        grid.push(DistillationGridPoint {
            p_input_rational: format!("{}/{}", p.numer(), p.denom()),
            p_input_f64: p_f,
            active_p_out_rational: format!("{}/{}", active_out.numer(), active_out.denom()),
            active_p_out_f64: act_f,
            active_ratio_p_out_over_p3: ratio_p3,
            active_strict_contraction: active_out < p,
            postselected_p_out_f64: rational_to_f64(&post_out),
            postselected_accept_prob_f64: rational_to_f64(&post_acc),
            postselected_strict_contraction: post_out < p,
        });
    }

    let (act_lo, act_hi) = bisect_threshold(
        golay_11_1_5_active_p_out,
        BigRational::new(BigInt::from(1), BigInt::from(10)),
        BigRational::new(BigInt::from(15), BigInt::from(100)),
        50,
    );
    let (post_lo, post_hi) = bisect_threshold(
        |p| golay_11_1_5_postselected(p).0,
        BigRational::new(BigInt::from(30), BigInt::from(100)),
        BigRational::new(BigInt::from(50), BigInt::from(100)),
        50,
    );

    let payload = ResultsPayload {
        ring_verification: RingVerification {
            zeta9_pow_9_eq_1,
            cyclotomic_phi9_eq_0,
            zeta9_unit_modulus,
            omega_minus_omega2_sq_eq_neg3,
            sde_subadditivity_verified_pairs: sde_pairs,
        },
        generator_unitarity,
        gate_word_sde_growth,
        f64_1000_step_drift,
        exact_amplification,
        f64_approx_control,
        golay_11_1_5_distillation: DistillationReport {
            code_parameters: "[[11, 1, 5]]_3 ternary Golay CSS".to_string(),
            dual_weight_distribution: "{0: 1, 6: 132, 9: 110} (total 243 = 3^5)".to_string(),
            active_leading_order: "165 * p^3 * (1 - p)^8 + O(p^4)".to_string(),
            active_threshold_lower_f64: rational_to_f64(&act_lo),
            active_threshold_upper_f64: rational_to_f64(&act_hi),
            postselected_leading_order: "(33/8) * p^5 + O(p^6)".to_string(),
            postselected_threshold_lower_f64: rational_to_f64(&post_lo),
            postselected_threshold_upper_f64: rational_to_f64(&post_hi),
            grid,
        },
    };

    let payload_json = serde_json::to_string_pretty(&payload).expect("serialize payload");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    let final_results = FinalResults {
        payload,
        payload_sha256: payload_sha256.clone(),
    };
    let out_json = serde_json::to_string_pretty(&final_results).expect("serialize final results");

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("results.json");
    fs::write(&out_path, &out_json).expect("write results.json");

    println!("Wrote {}", out_path.display());
    println!("payload_sha256 = {}", payload_sha256);
    println!("{}", out_json);
}
