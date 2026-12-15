//! Deterministic complex linear algebra, exact Jacobi and Householder-QL Hermitian
//! eigensolvers, reorthogonalized Lanczos, and Euclidean Dirac matrices. Zero PRNG, zero unsafe.

use std::f64::consts::PI;
use std::thread;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };
    pub const I: Self = Self { re: 0.0, im: 1.0 };

    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn conj(self) -> Self {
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
    pub fn add(self, other: Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    #[inline]
    pub fn sub(self, other: Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    #[inline]
    pub fn mul(self, other: Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    #[inline]
    pub fn div(self, other: Self) -> Self {
        let denom = other.norm_sqr();
        Self {
            re: (self.re * other.re + self.im * other.im) / denom,
            im: (self.im * other.re - self.re * other.im) / denom,
        }
    }

    #[inline]
    pub fn scale(self, scalar: f64) -> Self {
        Self {
            re: self.re * scalar,
            im: self.im * scalar,
        }
    }
}

pub fn vec_dot(a: &[C64], b: &[C64]) -> C64 {
    let mut sum = C64::ZERO;
    for i in 0..a.len() {
        sum = sum.add(a[i].conj().mul(b[i]));
    }
    sum
}

pub fn vec_norm(a: &[C64]) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

pub fn euclidean_gammas() -> ([[[C64; 4]; 4]; 4], [f64; 4]) {
    let mut g = [[[C64::ZERO; 4]; 4]; 4];
    g[0][0][2] = C64::ONE;
    g[0][1][3] = C64::ONE;
    g[0][2][0] = C64::ONE;
    g[0][3][1] = C64::ONE;
    g[1][0][3] = C64::new(0.0, -1.0);
    g[1][1][2] = C64::new(0.0, -1.0);
    g[1][2][1] = C64::I;
    g[1][3][0] = C64::I;
    g[2][0][3] = C64::new(-1.0, 0.0);
    g[2][1][2] = C64::ONE;
    g[2][2][1] = C64::ONE;
    g[2][3][0] = C64::new(-1.0, 0.0);
    g[3][0][2] = C64::new(0.0, -1.0);
    g[3][1][3] = C64::I;
    g[3][2][0] = C64::I;
    g[3][3][1] = C64::new(0.0, -1.0);
    (g, [1.0, 1.0, -1.0, -1.0])
}

pub fn mat_mul_sq(n: usize, a: &[C64], b: &[C64]) -> Vec<C64> {
    let mut c = vec![C64::ZERO; n * n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i * n + k];
            if aik.norm_sqr() == 0.0 {
                continue;
            }
            for j in 0..n {
                c[i * n + j] = c[i * n + j].add(aik.mul(b[k * n + j]));
            }
        }
    }
    c
}

pub fn mat_comm_norm(n: usize, a: &[C64], b: &[C64]) -> f64 {
    let ab = mat_mul_sq(n, a, b);
    let ba = mat_mul_sq(n, b, a);
    ab.iter()
        .zip(ba.iter())
        .map(|(x, y)| x.sub(*y).norm_sqr())
        .sum::<f64>()
        .sqrt()
}

pub fn mat_adj(m: usize, n: usize, a: &[C64]) -> Vec<C64> {
    let mut out = vec![C64::ZERO; n * m];
    for i in 0..m {
        for j in 0..n {
            out[j * m + i] = a[i * n + j].conj();
        }
    }
    out
}

pub fn mat_mul_par(m: usize, k: usize, n: usize, a: &[C64], b: &[C64]) -> Vec<C64> {
    let mut bt = vec![C64::ZERO; n * k];
    for r in 0..k {
        for c in 0..n {
            bt[c * k + r] = b[r * n + c];
        }
    }
    let mut out = vec![C64::ZERO; m * n];
    let n_threads = if m * k * n >= 1_000_000 {
        8usize.min(m).max(1)
    } else {
        1usize
    };
    if n_threads == 1 {
        for i in 0..m {
            let ar = &a[i * k..(i + 1) * k];
            let cr = &mut out[i * n..(i + 1) * n];
            for j in 0..n {
                let bc = &bt[j * k..(j + 1) * k];
                let (mut sr, mut si) = (0.0f64, 0.0f64);
                for p in 0..k {
                    sr += ar[p].re * bc[p].re - ar[p].im * bc[p].im;
                    si += ar[p].re * bc[p].im + ar[p].im * bc[p].re;
                }
                cr[j] = C64::new(sr, si);
            }
        }
        return out;
    }
    let chunk_rows = m.div_ceil(n_threads);
    thread::scope(|scope| {
        let bt_ref = &bt;
        for (ti, chunk) in out.chunks_mut(chunk_rows * n).enumerate() {
            let rs = ti * chunk_rows;
            let rh = chunk.len() / n;
            scope.spawn(move || {
                for di in 0..rh {
                    let i = rs + di;
                    let ar = &a[i * k..(i + 1) * k];
                    let cr = &mut chunk[di * n..(di + 1) * n];
                    for j in 0..n {
                        let bc = &bt_ref[j * k..(j + 1) * k];
                        let (mut sr, mut si) = (0.0f64, 0.0f64);
                        for p in 0..k {
                            sr += ar[p].re * bc[p].re - ar[p].im * bc[p].im;
                            si += ar[p].re * bc[p].im + ar[p].im * bc[p].re;
                        }
                        cr[j] = C64::new(sr, si);
                    }
                }
            });
        }
    });
    out
}

pub fn mat_inv_small(n: usize, a_in: &[C64]) -> Vec<C64> {
    let mut a = a_in.to_vec();
    let mut inv = vec![C64::ZERO; n * n];
    for i in 0..n {
        inv[i * n + i] = C64::ONE;
    }
    for col in 0..n {
        let mut pivot = col;
        let mut max_val = a[col * n + col].norm_sqr();
        for r in (col + 1)..n {
            let v = a[r * n + col].norm_sqr();
            if v > max_val {
                max_val = v;
                pivot = r;
            }
        }
        if pivot != col {
            for c in 0..n {
                a.swap(col * n + c, pivot * n + c);
                inv.swap(col * n + c, pivot * n + c);
            }
        }
        let diag = a[col * n + col];
        for c in 0..n {
            a[col * n + c] = a[col * n + c].div(diag);
            inv[col * n + c] = inv[col * n + c].div(diag);
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let factor = a[r * n + col];
            if factor.norm_sqr() == 0.0 {
                continue;
            }
            for c in 0..n {
                a[r * n + c] = a[r * n + c].sub(factor.mul(a[col * n + c]));
                inv[r * n + c] = inv[r * n + c].sub(factor.mul(inv[col * n + c]));
            }
        }
    }
    inv
}

/// Cyclic Jacobi Hermitian eigensolver returning sorted eigenvalues and eigenvectors.
pub fn hermitian_eig_jacobi(n: usize, h_in: &[C64]) -> (Vec<f64>, Vec<Vec<C64>>) {
    let mut a = vec![C64::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            a[i * n + j] = h_in[i * n + j].add(h_in[j * n + i].conj()).scale(0.5);
        }
    }
    let mut v = vec![C64::ZERO; n * n];
    for i in 0..n {
        v[i * n + i] = C64::ONE;
    }
    for _ in 0..120 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                let mag = apq.norm();
                if mag > max_off {
                    max_off = mag;
                }
                if mag < 1e-14 {
                    continue;
                }
                let app = a[p * n + p].re;
                let aqq = a[q * n + q].re;
                let phase = C64::new(apq.re / mag, apq.im / mag);
                let tau = (aqq - app) / (2.0 * mag);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                let sp = phase.scale(s);
                let spc = phase.conj().scale(s);
                for k in 0..n {
                    if k != p && k != q {
                        let akp = a[k * n + p];
                        let akq = a[k * n + q];
                        let np = akp.scale(c).sub(akq.mul(spc));
                        let nq = akp.mul(sp).add(akq.scale(c));
                        a[k * n + p] = np;
                        a[p * n + k] = np.conj();
                        a[k * n + q] = nq;
                        a[q * n + k] = nq.conj();
                    }
                }
                a[p * n + p] = C64::new(app - t * mag, 0.0);
                a[q * n + q] = C64::new(aqq + t * mag, 0.0);
                a[p * n + q] = C64::ZERO;
                a[q * n + p] = C64::ZERO;
                for k in 0..n {
                    let vkp = v[k * n + p];
                    let vkq = v[k * n + q];
                    v[k * n + p] = vkp.scale(c).sub(vkq.mul(spc));
                    v[k * n + q] = vkp.mul(sp).add(vkq.scale(c));
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
    }
    let mut pairs: Vec<(f64, usize)> = (0..n).map(|i| (a[i * n + i].re, i)).collect();
    pairs.sort_by(|x, y| x.0.total_cmp(&y.0));
    let vals: Vec<f64> = pairs.iter().map(|x| x.0).collect();
    let vecs: Vec<Vec<C64>> = pairs
        .iter()
        .map(|&(_, idx)| (0..n).map(|r| v[r * n + idx]).collect())
        .collect();
    (vals, vecs)
}

/// Householder tridiagonalization + implicit QL Hermitian eigensolver returning sorted eigenvalues
/// and column-major eigenvector matrix `Q` (`Q[r * n + k] = q_k[r]`).
pub fn hermitian_eig_fast(n: usize, h_in: &[C64]) -> (Vec<f64>, Vec<C64>) {
    let mut a = vec![C64::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            a[i * n + j] = h_in[i * n + j].add(h_in[j * n + i].conj()).scale(0.5);
        }
    }
    let mut q = vec![C64::ZERO; n * n];
    for i in 0..n {
        q[i * n + i] = C64::ONE;
    }
    let mut d = vec![0.0f64; n];
    let mut e = vec![0.0f64; n];

    for k in 0..n.saturating_sub(1) {
        let mut sigma = 0.0f64;
        for i in (k + 1)..n {
            sigma += a[i * n + k].norm_sqr();
        }
        let norm_x = sigma.sqrt();
        if norm_x < 1e-15 {
            e[k] = 0.0;
            continue;
        }
        let x0 = a[(k + 1) * n + k];
        let x0_mag = x0.norm();
        let ph = if x0_mag > 1e-30 {
            C64::new(x0.re / x0_mag, x0.im / x0_mag)
        } else {
            C64::ONE
        };
        let m = n - (k + 1);
        let mut v = vec![C64::ZERO; m];
        v[0] = x0.add(ph.scale(norm_x));
        for i in 1..m {
            v[i] = a[(k + 1 + i) * n + k];
        }
        let v_norm2: f64 = v.iter().map(|z| z.norm_sqr()).sum();
        let beta = 2.0 / v_norm2;

        let mut p = vec![C64::ZERO; m];
        for i in 0..m {
            let mut s = C64::ZERO;
            let row = &a[(k + 1 + i) * n + (k + 1)..(k + 1 + i) * n + n];
            for j in 0..m {
                s = s.add(row[j].mul(v[j]));
            }
            p[i] = s.scale(beta);
        }
        let mut vdp = 0.0f64;
        for i in 0..m {
            vdp += v[i].conj().mul(p[i]).re;
        }
        let alpha = 0.5 * beta * vdp;
        let mut w = vec![C64::ZERO; m];
        for i in 0..m {
            w[i] = p[i].sub(v[i].scale(alpha));
        }

        for i in 0..m {
            let ri = k + 1 + i;
            let vi = v[i];
            let wi = w[i];
            for j in i..m {
                let cj = k + 1 + j;
                let upd = a[ri * n + cj]
                    .sub(vi.mul(w[j].conj()))
                    .sub(wi.mul(v[j].conj()));
                a[ri * n + cj] = upd;
                if i != j {
                    a[cj * n + ri] = upd.conj();
                } else {
                    a[ri * n + ri].im = 0.0;
                }
            }
        }
        for r in 0..n {
            let mut dot = C64::ZERO;
            for j in 0..m {
                dot = dot.add(q[r * n + (k + 1 + j)].mul(v[j]));
            }
            let sc = dot.scale(beta);
            for j in 0..m {
                q[r * n + (k + 1 + j)] = q[r * n + (k + 1 + j)].sub(sc.mul(v[j].conj()));
            }
        }
        let rot = ph.scale(-1.0);
        let rotc = rot.conj();
        for j in (k + 2)..n {
            let val = a[(k + 1) * n + j].mul(rotc);
            a[(k + 1) * n + j] = val;
            a[j * n + (k + 1)] = val.conj();
        }
        for r in 0..n {
            q[r * n + (k + 1)] = q[r * n + (k + 1)].mul(rot);
        }
        e[k] = norm_x;
    }
    for i in 0..n {
        d[i] = a[i * n + i].re;
    }

    let mut z = vec![0.0f64; n * n];
    for i in 0..n {
        z[i * n + i] = 1.0;
    }
    e[n - 1] = 0.0;
    for l in 0..n {
        let mut iter = 0usize;
        loop {
            let mut m = l;
            while m < n - 1 {
                let dd = d[m].abs() + d[m + 1].abs();
                if e[m].abs() <= 1e-15 * dd {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            iter += 1;
            assert!(iter < 100, "implicit QL did not converge");
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let r = g.hypot(1.0);
            g = d[m] - d[l] + e[l] / (g + if g >= 0.0 { r } else { -r });
            let mut s = 1.0;
            let mut c = 1.0;
            let mut p = 0.0;
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                let r2 = f.hypot(g);
                e[i + 1] = r2;
                if r2 == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    break;
                }
                s = f / r2;
                c = g / r2;
                g = d[i + 1] - p;
                let r3 = (d[i] - g) * s + 2.0 * c * b;
                p = s * r3;
                d[i + 1] = g + p;
                g = c * r3 - b;
                for k in 0..n {
                    let fk = z[k * n + (i + 1)];
                    let gk = z[k * n + i];
                    z[k * n + (i + 1)] = s * gk + c * fk;
                    z[k * n + i] = c * gk - s * fk;
                }
            }
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| d[i].total_cmp(&d[j]));
    let evals: Vec<f64> = order.iter().map(|&i| d[i]).collect();
    let mut zt = vec![0.0f64; n * n];
    for k in 0..n {
        let orig = order[k];
        for p in 0..n {
            zt[k * n + p] = z[p * n + orig];
        }
    }
    let mut q_final = vec![C64::ZERO; n * n];
    let n_threads = if n >= 256 { 8usize.min(n).max(1) } else { 1usize };
    let chunk_rows = n.div_ceil(n_threads);
    thread::scope(|scope| {
        let q_ref = &q;
        let zt_ref = &zt;
        for (ti, chunk) in q_final.chunks_mut(chunk_rows * n).enumerate() {
            let rs = ti * chunk_rows;
            let rh = chunk.len() / n;
            scope.spawn(move || {
                for di in 0..rh {
                    let r = rs + di;
                    let qrow = &q_ref[r * n..(r + 1) * n];
                    let crow = &mut chunk[di * n..(di + 1) * n];
                    for k in 0..n {
                        let zcol = &zt_ref[k * n..(k + 1) * n];
                        let (mut sr, mut si) = (0.0f64, 0.0f64);
                        for p in 0..n {
                            let zp = zcol[p];
                            sr += qrow[p].re * zp;
                            si += qrow[p].im * zp;
                        }
                        crow[k] = C64::new(sr, si);
                    }
                }
            });
        }
    });
    (evals, q_final)
}

/// Deterministic two-pass reorthogonalized Lanczos eigensolver returning the lowest `k_want`
/// Ritz pairs. Uses golden-ratio irrational phases for the initial vector (zero PRNG).
pub fn lanczos_lowest<F>(
    dim: usize,
    max_iter: usize,
    k_want: usize,
    phase_index: usize,
    matvec: F,
) -> (Vec<f64>, Vec<Vec<C64>>)
where
    F: Fn(&[C64], &mut [C64]),
{
    let m = max_iter.min(dim);
    let mut basis: Vec<Vec<C64>> = Vec::with_capacity(m);
    let mut v0 = vec![C64::ZERO; dim];
    for i in 0..dim {
        let x = ((i + 1 + phase_index * 13) as f64) * 0.6180339887498949;
        v0[i] = C64::new(
            (2.0 * PI * x).cos(),
            0.37 * (2.0 * PI * x * 1.32471795).sin(),
        );
    }
    let n0 = vec_norm(&v0);
    for z in &mut v0 {
        *z = z.scale(1.0 / n0);
    }
    basis.push(v0);

    let mut alpha = Vec::with_capacity(m);
    let mut beta = Vec::with_capacity(m);
    let mut w = vec![C64::ZERO; dim];

    for j in 0..m {
        for z in &mut w {
            *z = C64::ZERO;
        }
        matvec(&basis[j], &mut w);
        let aj = vec_dot(&basis[j], &w).re;
        alpha.push(aj);
        for i in 0..dim {
            w[i] = w[i].sub(basis[j][i].scale(aj));
            if j > 0 {
                w[i] = w[i].sub(basis[j - 1][i].scale(beta[j - 1]));
            }
        }
        for _ in 0..2 {
            for b in &basis {
                let d = vec_dot(b, &w);
                for i in 0..dim {
                    w[i] = w[i].sub(b[i].mul(d));
                }
            }
        }
        let bj = vec_norm(&w);
        if j + 1 < m {
            if bj < 1e-13 {
                let mut vn = vec![C64::ZERO; dim];
                for i in 0..dim {
                    let x =
                        ((i + 17 * (j + 2) + phase_index * 29) as f64) * 0.7548776662466927;
                    vn[i] = C64::new(
                        (2.0 * PI * x).sin(),
                        0.51 * (2.0 * PI * x * 1.4142135).cos(),
                    );
                }
                for _ in 0..2 {
                    for b in &basis {
                        let d = vec_dot(b, &vn);
                        for i in 0..dim {
                            vn[i] = vn[i].sub(b[i].mul(d));
                        }
                    }
                }
                let nn = vec_norm(&vn);
                if nn < 1e-13 {
                    break;
                }
                for z in &mut vn {
                    *z = z.scale(1.0 / nn);
                }
                beta.push(0.0);
                basis.push(vn);
            } else {
                beta.push(bj);
                let mut vn = vec![C64::ZERO; dim];
                for i in 0..dim {
                    vn[i] = w[i].scale(1.0 / bj);
                }
                basis.push(vn);
            }
        }
    }

    let k = basis.len();
    let mut tmat = vec![C64::ZERO; k * k];
    for j in 0..k {
        tmat[j * k + j] = C64::new(alpha[j], 0.0);
        if j + 1 < k {
            tmat[j * k + (j + 1)] = C64::new(beta[j], 0.0);
            tmat[(j + 1) * k + j] = C64::new(beta[j], 0.0);
        }
    }
    let (evals, evecs_t) = hermitian_eig_jacobi(k, &tmat);
    let take = k_want.min(k);
    let mut ritz_vecs = Vec::with_capacity(take);
    for idx in 0..take {
        let mut rv = vec![C64::ZERO; dim];
        for j in 0..k {
            let c = evecs_t[idx][j];
            for i in 0..dim {
                rv[i] = rv[i].add(basis[j][i].mul(c));
            }
        }
        let nm = vec_norm(&rv);
        for z in &mut rv {
            *z = z.scale(1.0 / nm);
        }
        ritz_vecs.push(rv);
    }
    (evals[..take].to_vec(), ritz_vecs)
}
