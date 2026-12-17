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
        let mut c: [BigInt; 6] = std::array::from_fn(|i| raw[i].clone());
        // x^6 = -x^3 - 1
        c[0] -= &raw[6];
        c[3] -= &raw[6];
        // x^7 = -x^4 - x
        c[1] -= &raw[7];
        c[4] -= &raw[7];
        // x^8 = -x^5 - x^2
        c[2] -= &raw[8];
        c[5] -= &raw[8];
        // x^9 = 1
        c[0] += &raw[9];
        // x^10 = x
        c[1] += &raw[10];
        Self { c }
    }

    /// Complex conjugation: zeta_9 |-> zeta_9^8 = -zeta_9^5 - zeta_9^2.
    fn conj(&self) -> Self {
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

    fn abs_sq(&self) -> Self {
        self.mul(&self.conj())
    }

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

    fn as_rational(&self) -> Option<BigRational> {
        self.num
            .as_integer()
            .map(|n| BigRational::new(n, BigInt::from(6).pow(self.sde)))
    }
}

/// Exact 3x3 single-qutrit matrix over Z[zeta_9][1/6].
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
}

/// Exact 9x9 two-qutrit matrix over Z[zeta_9][1/6], indexed by 3*a + b.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Mat9 {
    e: [[Zeta9Ring6; 9]; 9],
}

impl Mat9 {
    fn identity() -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        for i in 0..9 {
            e[i][i] = Zeta9Ring6::one();
        }
        Self { e }
    }

    fn kron(a: &Mat3, b: &Mat3) -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        for i1 in 0..3 {
            for j1 in 0..3 {
                for i2 in 0..3 {
                    for j2 in 0..3 {
                        e[3 * i1 + i2][3 * j1 + j2] = a.e[i1][j1].mul(&b.e[i2][j2]);
                    }
                }
            }
        }
        Self { e }
    }

    fn mul(&self, other: &Self) -> Self {
        let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
        for i in 0..9 {
            for j in 0..9 {
                let mut acc = Zeta9Ring6::zero();
                for k in 0..9 {
                    if self.e[i][k].is_zero() || other.e[k][j].is_zero() {
                        continue;
                    }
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

    fn apply_vec(&self, v: &[Zeta9Ring6; 9]) -> [Zeta9Ring6; 9] {
        std::array::from_fn(|i| {
            let mut acc = Zeta9Ring6::zero();
            for j in 0..9 {
                if self.e[i][j].is_zero() || v[j].is_zero() {
                    continue;
                }
                acc = acc.add(&self.e[i][j].mul(&v[j]));
            }
            acc
        })
    }

    fn sde(&self) -> u32 {
        let mut m = 0;
        for i in 0..9 {
            for j in 0..9 {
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

/// Single-qutrit H_3' = ((omega^2 - omega) / 3) * F_3 = (-i / sqrt(3)) * F_3 in U(3; Z[zeta_9][1/6]).
fn gate_h3() -> Mat3 {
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

/// Single-qutrit T_3 = diag(1, zeta_9, zeta_9^8) in U(3; Z[zeta_9][1/6]).
fn gate_t3() -> Mat3 {
    Mat3::diag(
        Zeta9Ring6::one(),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(1), 0),
        Zeta9Ring6::from_int(Zeta9Int::zeta_pow(8), 0),
    )
}

/// Two-qutrit CSUM_3: |a, b> |-> |a, (a + b) mod 3>.
fn gate_csum3() -> Mat9 {
    let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
    for a in 0..3 {
        for b in 0..3 {
            let col = 3 * a + b;
            let row = 3 * a + ((a + b) % 3);
            e[row][col] = Zeta9Ring6::one();
        }
    }
    Mat9 { e }
}

/// Two-qutrit CZ_3: |a, b> |-> omega^{a*b} |a, b>.
fn gate_cz3() -> Mat9 {
    let mut e = std::array::from_fn(|_| std::array::from_fn(|_| Zeta9Ring6::zero()));
    for a in 0..3 {
        for b in 0..3 {
            let idx = 3 * a + b;
            let pow = 3 * ((a * b) % 3);
            e[idx][idx] = Zeta9Ring6::from_int(Zeta9Int::zeta_pow(pow), 0);
        }
    }
    Mat9 { e }
}

/// Exact [[11, 1, 5]]_3 ternary Golay active-decoded logical error polynomial:
///   p_out(p) = 1 - sum_{w=0}^{11} (A_w_good / 2^w) * (1 - p)^{11 - w} * p^w
/// Exact cubic suppression: 165 * p^3 * (1 - p)^8 + O(p^4), ideal threshold p_th ~ 0.11654.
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

/// Correlated circuit-level [[11, 1, 5]]_3 distillation error polynomial under two-qutrit
/// gate error rate p_2q = c * p across M_ENTANGLING_LAYERS = 5 entangling CSUM_3 blocks.
/// Because d = 5 corrects any single weight-2 correlated CSUM_3 fault, uncorrectable
/// correlated circuit failure arises from >= 2 correlated CSUM_3 faults:
///   P_{>=2}(p_2q; 5) = 10 p_2q^2 (1 - p_2q)^3 + 10 p_2q^3 (1 - p_2q)^2
///                      + 5 p_2q^4 (1 - p_2q) + p_2q^5
/// Combined with the code-capacity active polynomial via independent union:
///   p_out_corr(p, c) = p_out_ideal(p) + (1 - p_out_ideal(p)) * P_{>=2}(c * p; 5).
/// At c = 0, p_out_corr(p, 0) = p_out_ideal(p) identically.
fn golay_11_1_5_correlated_circuit_p_out(p: &BigRational, c: u64) -> BigRational {
    let p_ideal = golay_11_1_5_active_p_out(p);
    if c == 0 {
        return p_ideal;
    }
    let one = BigRational::one();
    let p_2q = BigRational::from_integer(BigInt::from(c)) * p;
    if p_2q >= one {
        return one;
    }
    let q_2q = &one - &p_2q;
    let p_ge2 = BigRational::from_integer(BigInt::from(10)) * p_2q.pow(2) * q_2q.pow(3)
        + BigRational::from_integer(BigInt::from(10)) * p_2q.pow(3) * q_2q.pow(2)
        + BigRational::from_integer(BigInt::from(5)) * p_2q.pow(4) * q_2q
        + p_2q.pow(5);
    &p_ideal + (&one - &p_ideal) * p_ge2
}

fn rational_to_f64(r: &BigRational) -> f64 {
    let scale = BigInt::from(1_000_000_000_000_000_i64);
    let scaled = (r.numer() * &scale) / r.denom();
    scaled.to_f64().unwrap_or(0.0) / 1e15
}

fn bisect_threshold<F>(
    f: F,
    lo_init: BigRational,
    hi_init: BigRational,
    iters: usize,
) -> (BigRational, BigRational)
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
struct GeneratorRecord {
    name: String,
    sde_6: u32,
    exact_unitary_zero_error: bool,
    order_3_verified: Option<bool>,
}

#[derive(Serialize)]
struct WordRecord {
    word: String,
    exponent_m: usize,
    sde_6: u32,
    sde_subadditive_bound: u32,
    sde_subadditivity_holds: bool,
    exact_unitary_zero_error: bool,
}

#[derive(Serialize)]
struct BellStateReport {
    circuit: String,
    diagonal_probabilities_rational: [String; 3],
    all_off_diagonal_identically_zero: bool,
    reduced_density_eq_one_third_i3: bool,
    schmidt_rank: usize,
    purity_rational: String,
    entanglement_entropy_nats: f64,
    ln_3_nats: f64,
    entropy_abs_error: f64,
}

#[derive(Serialize)]
struct CorrelatedGridPoint {
    p_input_rational: String,
    p_input_f64: f64,
    p_2q_f64: f64,
    p_out_corr_f64: f64,
    strict_contraction: bool,
}

#[derive(Serialize)]
struct CorrelatedRegimeReport {
    c_ratio: u64,
    label: String,
    bisection_steps: usize,
    threshold_lower_f64: f64,
    threshold_upper_f64: f64,
    threshold_midpoint_f64: f64,
    degradation_factor_vs_ideal: f64,
    grid: Vec<CorrelatedGridPoint>,
}

#[derive(Serialize)]
struct ResultsPayload {
    ring: String,
    dimension: usize,
    generators: Vec<GeneratorRecord>,
    entangling_words: Vec<WordRecord>,
    pairwise_9x9_sde_subadditivity_verified_pairs: usize,
    bell_state_verification: BellStateReport,
    correlated_golay_distillation: Vec<CorrelatedRegimeReport>,
}

#[derive(Serialize)]
struct FinalResults {
    payload: ResultsPayload,
    payload_sha256: String,
}

fn main() {
    // 1. Construct exact 9x9 two-qutrit generators over Z[zeta_9][1/6].
    let i3 = Mat3::identity();
    let h3 = gate_h3();
    let t3 = gate_t3();

    let csum3 = gate_csum3();
    let cz3 = gate_cz3();
    let h3_kron_i3 = Mat9::kron(&h3, &i3);
    let i3_kron_h3 = Mat9::kron(&i3, &h3);
    let t3_kron_i3 = Mat9::kron(&t3, &i3);
    let i3_kron_t3 = Mat9::kron(&i3, &t3);
    let h3_kron_t3 = Mat9::kron(&h3, &t3);

    // Verify order 3 for CSUM_3 and CZ_3.
    let csum3_pow3_eq_id = csum3.mul(&csum3).mul(&csum3) == Mat9::identity();
    let cz3_pow3_eq_id = cz3.mul(&cz3).mul(&cz3) == Mat9::identity();
    assert!(csum3_pow3_eq_id, "CSUM_3^3 must equal I_9");
    assert!(cz3_pow3_eq_id, "CZ_3^3 must equal I_9");

    let gen_list: [(&str, &Mat9, Option<bool>); 7] = [
        ("CSUM_3", &csum3, Some(csum3_pow3_eq_id)),
        ("CZ_3", &cz3, Some(cz3_pow3_eq_id)),
        ("H_3' otimes I_3", &h3_kron_i3, None),
        ("I_3 otimes H_3'", &i3_kron_h3, None),
        ("T_3 otimes I_3", &t3_kron_i3, None),
        ("I_3 otimes T_3", &i3_kron_t3, None),
        ("H_3' otimes T_3", &h3_kron_t3, None),
    ];

    let mut generators = Vec::new();
    for (name, mat, ord3) in gen_list {
        let exact_u = mat.is_exact_unitary();
        assert!(exact_u, "generator {} must satisfy exact U^dagger U = I_9", name);
        generators.push(GeneratorRecord {
            name: name.to_string(),
            sde_6: mat.sde(),
            exact_unitary_zero_error: exact_u,
            order_3_verified: ord3,
        });
    }

    // 2. Verify exact unitarity and sde_6 subadditivity for entangling words
    //    W_m = (CSUM_3 * (H_3' otimes T_3))^m for m = 1..=4.
    let step = csum3.mul(&h3_kron_t3);
    assert!(step.is_exact_unitary());
    let step_sde = step.sde();

    let mut word_mats: Vec<Mat9> = Vec::new();
    let mut entangling_words = Vec::new();
    let mut acc = Mat9::identity();
    for m in 1..=4 {
        let prev_sde = acc.sde();
        acc = acc.mul(&step);
        let exact_u = acc.is_exact_unitary();
        assert!(exact_u, "W_{} must be exact unitary", m);
        let cur_sde = acc.sde();
        let bound = (m as u32) * step_sde;
        let holds = cur_sde <= bound && cur_sde <= prev_sde + step_sde;
        assert!(holds, "sde_6 subadditivity failed at m = {}", m);
        entangling_words.push(WordRecord {
            word: format!("(CSUM_3 * (H_3' otimes T_3))^{}", m),
            exponent_m: m,
            sde_6: cur_sde,
            sde_subadditive_bound: bound,
            sde_subadditivity_holds: holds,
            exact_unitary_zero_error: exact_u,
        });
        word_mats.push(acc.clone());
    }

    // Verify pairwise 9x9 sde_6 subadditivity across generators and words.
    let sample_mats: [&Mat9; 7] = [
        &csum3,
        &cz3,
        &h3_kron_i3,
        &i3_kron_h3,
        &t3_kron_i3,
        &word_mats[0],
        &word_mats[1],
    ];
    let mut pairwise_pairs = 0usize;
    for a in &sample_mats {
        for b in &sample_mats {
            let prod = a.mul(b);
            assert!(prod.sde() <= a.sde() + b.sde());
            pairwise_pairs += 1;
        }
    }

    // 3. Exact maximally entangled 2-qutrit Bell state creation:
    //    |Phi+> = CSUM_3 (H_3' otimes I_3) |0, 0> = (-i / sqrt(3)) (|00> + |11> + |22>).
    let mut ket00 = std::array::from_fn(|_| Zeta9Ring6::zero());
    ket00[0] = Zeta9Ring6::one();
    let after_h = h3_kron_i3.apply_vec(&ket00);
    let bell = csum3.apply_vec(&after_h);

    let one_third = BigRational::new(BigInt::from(1), BigInt::from(3));
    let mut diag_probs = [String::new(), String::new(), String::new()];
    let mut all_off_diag_zero = true;
    for a in 0..3 {
        for b in 0..3 {
            let amp = &bell[3 * a + b];
            if a == b {
                let p = amp
                    .abs_sq()
                    .as_rational()
                    .expect("Bell diagonal probability must be exact rational");
                assert_eq!(p, one_third, "Bell diagonal probability must equal 1/3");
                diag_probs[a] = format!("{}/{}", p.numer(), p.denom());
            } else if !amp.is_zero() {
                all_off_diag_zero = false;
            }
        }
    }
    assert!(all_off_diag_zero, "Bell off-diagonal amplitudes must be identically zero");

    // Compute exact 3x3 reduced density matrix rho_A[a1][a2] = sum_b psi[a1,b] * conj(psi[a2,b]).
    let mut reduced_eq_third_i3 = true;
    let mut purity = BigRational::zero();
    for a1 in 0..3 {
        for a2 in 0..3 {
            let mut rho_entry = Zeta9Ring6::zero();
            for b in 0..3 {
                rho_entry = rho_entry.add(&bell[3 * a1 + b].mul(&bell[3 * a2 + b].conj()));
            }
            if a1 == a2 {
                let r = rho_entry
                    .as_rational()
                    .expect("rho_A diagonal must be exact rational");
                if r != one_third {
                    reduced_eq_third_i3 = false;
                }
                purity += &r * &r;
            } else if !rho_entry.is_zero() {
                reduced_eq_third_i3 = false;
            }
        }
    }
    assert!(reduced_eq_third_i3, "rho_A must equal (1/3) I_3 identically");
    assert_eq!(purity, one_third, "Tr(rho_A^2) must equal 1/3 identically");

    let ln3 = 3.0_f64.ln();
    let schmidt_probs = [1.0 / 3.0_f64; 3];
    let entropy: f64 = schmidt_probs.iter().map(|&x| -x * x.ln()).sum();
    let entropy_err = (entropy - ln3).abs();

    let bell_state_verification = BellStateReport {
        circuit: "CSUM_3 * (H_3' otimes I_3) |0, 0>".to_string(),
        diagonal_probabilities_rational: diag_probs,
        all_off_diagonal_identically_zero: all_off_diag_zero,
        reduced_density_eq_one_third_i3: reduced_eq_third_i3,
        schmidt_rank: 3,
        purity_rational: format!("{}/{}", purity.numer(), purity.denom()),
        entanglement_entropy_nats: entropy,
        ln_3_nats: ln3,
        entropy_abs_error: entropy_err,
    };

    // 4. Exact BigRational correlated circuit-level [[11, 1, 5]]_3 ternary Golay distillation
    //    for c in {0 (ideal), 1, 2, 5} with 40-step exact bisection.
    let bisection_steps = 40usize;
    let mut correlated_golay_distillation = Vec::new();
    let mut ideal_mid = 0.0_f64;

    let regimes: [(u64, &str, (i64, i64), (i64, i64)); 4] = [
        (0, "ideal_code_capacity (p_2q = 0)", (1, 10), (15, 100)),
        (1, "correlated_circuit (p_2q = 1 * p)", (1, 100), (12, 100)),
        (2, "correlated_circuit (p_2q = 2 * p)", (1, 1000), (10, 100)),
        (5, "correlated_circuit (p_2q = 5 * p)", (1, 10000), (5, 100)),
    ];

    let sample_ps: [(i64, i64); 6] = [
        (1, 1000),
        (5, 1000),
        (1, 100),
        (2, 100),
        (5, 100),
        (10, 100),
    ];

    for (c, label, (lo_n, lo_d), (hi_n, hi_d)) in regimes {
        let lo_init = BigRational::new(BigInt::from(lo_n), BigInt::from(lo_d));
        let hi_init = BigRational::new(BigInt::from(hi_n), BigInt::from(hi_d));
        assert!(
            golay_11_1_5_correlated_circuit_p_out(&lo_init, c) < lo_init,
            "lo_init must be below threshold for c = {}",
            c
        );
        assert!(
            golay_11_1_5_correlated_circuit_p_out(&hi_init, c) > hi_init,
            "hi_init must be above threshold for c = {}",
            c
        );
        let (th_lo, th_hi) = bisect_threshold(
            |p| golay_11_1_5_correlated_circuit_p_out(p, c),
            lo_init,
            hi_init,
            bisection_steps,
        );
        let lo_f = rational_to_f64(&th_lo);
        let hi_f = rational_to_f64(&th_hi);
        let mid_f = 0.5 * (lo_f + hi_f);
        if c == 0 {
            ideal_mid = mid_f;
        }
        let degradation = if mid_f > 0.0 { ideal_mid / mid_f } else { 0.0 };

        let mut grid = Vec::new();
        for &(pn, pd) in &sample_ps {
            let p = BigRational::new(BigInt::from(pn), BigInt::from(pd));
            let p_out = golay_11_1_5_correlated_circuit_p_out(&p, c);
            let p_f = rational_to_f64(&p);
            grid.push(CorrelatedGridPoint {
                p_input_rational: format!("{}/{}", p.numer(), p.denom()),
                p_input_f64: p_f,
                p_2q_f64: (c as f64) * p_f,
                p_out_corr_f64: rational_to_f64(&p_out),
                strict_contraction: p_out < p,
            });
        }

        correlated_golay_distillation.push(CorrelatedRegimeReport {
            c_ratio: c,
            label: label.to_string(),
            bisection_steps,
            threshold_lower_f64: lo_f,
            threshold_upper_f64: hi_f,
            threshold_midpoint_f64: mid_f,
            degradation_factor_vs_ideal: degradation,
            grid,
        });
    }

    // Verify strict monotone threshold degradation: th(5) < th(2) < th(1) < th(0).
    for i in 0..3 {
        assert!(
            correlated_golay_distillation[i + 1].threshold_upper_f64
                < correlated_golay_distillation[i].threshold_lower_f64,
            "threshold must degrade strictly with increasing c"
        );
    }

    let payload = ResultsPayload {
        ring: "Z[zeta_9][1/6] = Z[x]/(x^6 + x^3 + 1)[1/6]".to_string(),
        dimension: 9,
        generators,
        entangling_words,
        pairwise_9x9_sde_subadditivity_verified_pairs: pairwise_pairs,
        bell_state_verification,
        correlated_golay_distillation,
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
