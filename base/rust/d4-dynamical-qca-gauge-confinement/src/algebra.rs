#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic double-precision complex linear algebra for discrete-time
//! Quantum-Link Quantum Cellular Automata verification.

use std::ops::{Add, Mul, Sub};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C {
    pub re: f64,
    pub im: f64,
}

impl C {
    pub const ZERO: C = C { re: 0.0, im: 0.0 };
    pub const ONE: C = C { re: 1.0, im: 0.0 };
    pub const I: C = C { re: 0.0, im: 1.0 };

    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn norm2(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn abs(self) -> f64 {
        self.norm2().sqrt()
    }

    pub fn scale(self, s: f64) -> C {
        C {
            re: self.re * s,
            im: self.im * s,
        }
    }

    pub fn exp_i(theta: f64) -> C {
        C {
            re: theta.cos(),
            im: theta.sin(),
        }
    }
}

impl Add for C {
    type Output = C;

    fn add(self, other: C) -> C {
        C {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }
}

impl Sub for C {
    type Output = C;

    fn sub(self, other: C) -> C {
        C {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }
}

impl Mul for C {
    type Output = C;

    fn mul(self, other: C) -> C {
        C {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }
}

pub fn inner_prod(u: &[C], v: &[C]) -> C {
    assert_eq!(u.len(), v.len());
    let mut sum = C::ZERO;
    for (a, b) in u.iter().zip(v.iter()) {
        sum = sum.add(a.conj().mul(*b));
    }
    sum
}

#[derive(Clone, Debug)]
pub struct Mat {
    pub n: usize,
    pub data: Vec<C>,
}

impl Mat {
    pub fn zeros(n: usize) -> Self {
        Self {
            n,
            data: vec![C::ZERO; n * n],
        }
    }

    pub fn eye(n: usize) -> Self {
        let mut m = Self::zeros(n);
        for i in 0..n {
            m.set(i, i, C::ONE);
        }
        m
    }

    pub fn get(&self, i: usize, j: usize) -> C {
        self.data[i * self.n + j]
    }

    pub fn set(&mut self, i: usize, j: usize, v: C) {
        self.data[i * self.n + j] = v;
    }

    pub fn add_at(&mut self, i: usize, j: usize, v: C) {
        let idx = i * self.n + j;
        self.data[idx] = self.data[idx].add(v);
    }

    pub fn dag(&self) -> Self {
        let mut out = Self::zeros(self.n);
        for i in 0..self.n {
            for j in 0..self.n {
                out.set(j, i, self.get(i, j).conj());
            }
        }
        out
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.n, other.n);
        Self {
            n: self.n,
            data: self
                .data
                .iter()
                .zip(other.data.iter())
                .map(|(a, b)| a.add(*b))
                .collect(),
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        assert_eq!(self.n, other.n);
        Self {
            n: self.n,
            data: self
                .data
                .iter()
                .zip(other.data.iter())
                .map(|(a, b)| a.sub(*b))
                .collect(),
        }
    }

    pub fn scale(&self, c: C) -> Self {
        Self {
            n: self.n,
            data: self.data.iter().map(|a| a.mul(c)).collect(),
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        assert_eq!(self.n, other.n);
        let n = self.n;
        let mut out = Self::zeros(n);
        for i in 0..n {
            for k in 0..n {
                let aik = self.get(i, k);
                if aik.norm2() == 0.0 {
                    continue;
                }
                for j in 0..n {
                    let bkj = other.get(k, j);
                    if bkj.norm2() == 0.0 {
                        continue;
                    }
                    out.add_at(i, j, aik.mul(bkj));
                }
            }
        }
        out
    }

    pub fn comm(&self, other: &Self) -> Self {
        self.mul(other).sub(&other.mul(self))
    }

    pub fn frob_norm(&self) -> f64 {
        self.data.iter().map(|c| c.norm2()).sum::<f64>().sqrt()
    }

    pub fn mul_vec(&self, v: &[C]) -> Vec<C> {
        assert_eq!(self.n, v.len());
        let n = self.n;
        let mut out = vec![C::ZERO; n];
        for (i, slot) in out.iter_mut().enumerate() {
            let mut sum = C::ZERO;
            for (j, vj) in v.iter().enumerate() {
                sum = sum.add(self.get(i, j).mul(*vj));
            }
            *slot = sum;
        }
        out
    }

    pub fn kron(a: &Self, b: &Self) -> Self {
        let mut out = Self::zeros(a.n * b.n);
        for i1 in 0..a.n {
            for j1 in 0..a.n {
                let va = a.get(i1, j1);
                if va.norm2() == 0.0 {
                    continue;
                }
                for i2 in 0..b.n {
                    for j2 in 0..b.n {
                        let vb = b.get(i2, j2);
                        if vb.norm2() == 0.0 {
                            continue;
                        }
                        out.set(i1 * b.n + i2, j1 * b.n + j2, va.mul(vb));
                    }
                }
            }
        }
        out
    }

    pub fn kron3(a: &Self, b: &Self, c: &Self) -> Self {
        Self::kron(&Self::kron(a, b), c)
    }

    /// Deterministic scaling-and-squaring matrix exponential.
    pub fn expm(&self) -> Self {
        let n = self.n;
        let norm = self.frob_norm();
        let s = if norm > 0.25 {
            (norm / 0.25).log2().ceil().max(0.0) as u32
        } else {
            0
        };
        let scale = 1.0 / ((1u64 << s) as f64);
        let a = self.scale(C::new(scale, 0.0));
        let mut res = Self::eye(n);
        let mut term = Self::eye(n);
        for k in 1..=30 {
            term = term.mul(&a).scale(C::new(1.0 / (k as f64), 0.0));
            res = res.add(&term);
            if term.frob_norm() < 1e-16 {
                break;
            }
        }
        for _ in 0..s {
            res = res.mul(&res);
        }
        res
    }

    /// Sorted real eigenvalues and eigenvectors for a real symmetric matrix.
    pub fn real_sym_eig(&self) -> (Vec<f64>, Vec<Vec<f64>>) {
        let n = self.n;
        let mut a = vec![vec![0.0f64; n]; n];
        let mut v = vec![vec![0.0f64; n]; n];
        for i in 0..n {
            v[i][i] = 1.0;
            for (j, cell) in a[i].iter_mut().enumerate() {
                *cell = 0.5 * (self.get(i, j).re + self.get(j, i).re);
            }
        }
        jacobi_symmetric_with_vecs(&mut a, &mut v);
        let mut idx: Vec<usize> = (0..n).collect();
        idx.sort_by(|&i, &j| a[i][i].total_cmp(&a[j][j]));
        let evals = idx.iter().map(|&i| a[i][i]).collect();
        let evecs = idx
            .iter()
            .map(|&i| (0..n).map(|r| v[r][i]).collect())
            .collect();
        (evals, evecs)
    }

    /// Sorted real eigenvalues of a Hermitian matrix (real or complex).
    pub fn hermitian_eigenvalues(&self) -> Vec<f64> {
        let n = self.n;
        let max_im = self.data.iter().map(|c| c.im.abs()).fold(0.0f64, f64::max);
        if max_im < 1e-13 {
            let mut a = vec![vec![0.0f64; n]; n];
            for (i, row) in a.iter_mut().enumerate() {
                for (j, cell) in row.iter_mut().enumerate() {
                    *cell = 0.5 * (self.get(i, j).re + self.get(j, i).re);
                }
            }
            let mut evals = jacobi_symmetric_vals(a);
            evals.sort_by(f64::total_cmp);
            return evals;
        }
        let m = 2 * n;
        let mut a = vec![vec![0.0f64; m]; m];
        for i in 0..n {
            for j in 0..n {
                let c = self.get(i, j);
                a[i][j] = c.re;
                a[i + n][j + n] = c.re;
                a[i][j + n] = -c.im;
                a[i + n][j] = c.im;
            }
        }
        let mut evals2 = jacobi_symmetric_vals(a);
        evals2.sort_by(f64::total_cmp);
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(0.5 * (evals2[2 * i] + evals2[2 * i + 1]));
        }
        out
    }
}

pub fn jacobi_symmetric_vals(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![a[0][0]];
    }
    for _ in 0..120 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p][p];
                let aqq = a[q][q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for (r, ar) in a.iter_mut().enumerate().take(n) {
                    if r != p && r != q {
                        let arp = ar[p];
                        let arq = ar[q];
                        ar[p] = c * arp - s * arq;
                        ar[q] = s * arp + c * arq;
                    }
                }
                for r in (0..n).filter(|&r| r != p && r != q) {
                    a[p][r] = a[r][p];
                    a[q][r] = a[r][q];
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    (0..n).map(|i| a[i][i]).collect()
}

fn jacobi_symmetric_with_vecs(a: &mut [Vec<f64>], v: &mut [Vec<f64>]) {
    let n = a.len();
    for _ in 0..120 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let tau = (a[q][q] - a[p][p]) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p][p] -= t * apq;
                a[q][q] += t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for (r, vr) in v.iter_mut().enumerate() {
                    if r != p && r != q {
                        let arp = a[r][p];
                        let arq = a[r][q];
                        a[r][p] = c * arp - s * arq;
                        a[p][r] = a[r][p];
                        a[r][q] = s * arp + c * arq;
                        a[q][r] = a[r][q];
                    }
                    let vrp = vr[p];
                    let vrq = vr[q];
                    vr[p] = c * vrp - s * vrq;
                    vr[q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
}
