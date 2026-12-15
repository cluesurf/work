#![forbid(unsafe_code)]
#![deny(warnings)]

//! Shared deterministic complex linear algebra, Euclidean chiral gamma matrices,
//! 4D `Z^4` / `D_4` torus builders, `SU(5)` representations, and Shamir/overlap kernels.
//! Zero unsafe code, zero PRNG, zero non-deterministic map iteration.

use std::collections::BTreeMap;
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
    pub fn scale(self, factor: f64) -> Self {
        Self {
            re: self.re * factor,
            im: self.im * factor,
        }
    }
}

pub fn vdot(a: &[C64], b: &[C64]) -> C64 {
    let mut sum = C64::ZERO;
    for i in 0..a.len() {
        sum = sum.add(a[i].conj().mul(b[i]));
    }
    sum
}

pub fn vnorm(a: &[C64]) -> f64 {
    a.iter().map(|x| x.norm_sqr()).sum::<f64>().sqrt()
}

pub fn vaxpy(y: &mut [C64], alpha: C64, x: &[C64]) {
    for i in 0..y.len() {
        y[i] = y[i].add(alpha.mul(x[i]));
    }
}

pub fn mat_mul(m: usize, k: usize, n: usize, a: &[C64], b: &[C64]) -> Vec<C64> {
    if m * k * n >= 2_000_000 {
        return mat_mul_par(m, k, n, a, b);
    }
    let mut out = vec![C64::ZERO; m * n];
    for i in 0..m {
        for p in 0..k {
            let av = a[i * k + p];
            if av.re == 0.0 && av.im == 0.0 {
                continue;
            }
            for j in 0..n {
                out[i * n + j] = out[i * n + j].add(av.mul(b[p * n + j]));
            }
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
    let n_threads = if m * k * n >= 2_000_000 {
        8usize.min(m)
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

pub fn mat_adj(m: usize, n: usize, a: &[C64]) -> Vec<C64> {
    let mut out = vec![C64::ZERO; n * m];
    for i in 0..m {
        for j in 0..n {
            out[j * m + i] = a[i * n + j].conj();
        }
    }
    out
}

pub fn mat_frob(a: &[C64]) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

pub fn mat_frob_diff(a: &[C64], b: &[C64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| x.sub(*y).norm_sqr())
        .sum::<f64>()
        .sqrt()
}

pub fn mat_trace(n: usize, a: &[C64]) -> C64 {
    let mut sum = C64::ZERO;
    for i in 0..n {
        sum = sum.add(a[i * n + i]);
    }
    sum
}

pub fn mat_exp_small(n: usize, x: &[C64]) -> Vec<C64> {
    let norm = mat_frob(x);
    let mut squarings = 0u32;
    let mut scale = 1.0f64;
    while norm * scale > 0.25 {
        scale *= 0.5;
        squarings += 1;
    }
    let xs: Vec<C64> = x.iter().map(|z| z.scale(scale)).collect();
    let mut res = vec![C64::ZERO; n * n];
    let mut term = vec![C64::ZERO; n * n];
    for i in 0..n {
        res[i * n + i] = C64::ONE;
        term[i * n + i] = C64::ONE;
    }
    for k in 1..=16 {
        term = mat_mul(n, n, n, &term, &xs);
        let inv_k = 1.0 / (k as f64);
        for z in &mut term {
            *z = z.scale(inv_k);
        }
        for i in 0..(n * n) {
            res[i] = res[i].add(term[i]);
        }
        if mat_frob(&term) < 1e-16 {
            break;
        }
    }
    for _ in 0..squarings {
        res = mat_mul(n, n, n, &res, &res);
    }
    res
}

pub fn mat_inv(n: usize, a_in: &[C64]) -> Vec<C64> {
    let mut a = a_in.to_vec();
    let mut inv = vec![C64::ZERO; n * n];
    for i in 0..n {
        inv[i * n + i] = C64::ONE;
    }
    for col in 0..n {
        let mut piv = col;
        let mut max_v = a[col * n + col].norm();
        for r in (col + 1)..n {
            let v = a[r * n + col].norm();
            if v > max_v {
                max_v = v;
                piv = r;
            }
        }
        assert!(max_v > 1e-13, "singular matrix in mat_inv at column {col}");
        if piv != col {
            for c in 0..n {
                a.swap(col * n + c, piv * n + c);
                inv.swap(col * n + c, piv * n + c);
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
            let f = a[r * n + col];
            if f.re == 0.0 && f.im == 0.0 {
                continue;
            }
            for c in 0..n {
                let av = a[col * n + c];
                let iv = inv[col * n + c];
                a[r * n + c] = a[r * n + c].sub(f.mul(av));
                inv[r * n + c] = inv[r * n + c].sub(f.mul(iv));
            }
        }
    }
    inv
}

pub fn mat_log_det(n: usize, a_in: &[C64]) -> (f64, f64) {
    let mut a = a_in.to_vec();
    let mut sign_det = 1.0f64;
    let mut log_abs = 0.0f64;
    let mut arg_sum = 0.0f64;
    for k in 0..n {
        let mut piv = k;
        let mut max_v = a[k * n + k].norm();
        for i in (k + 1)..n {
            let v = a[i * n + k].norm();
            if v > max_v {
                max_v = v;
                piv = i;
            }
        }
        if max_v < 1e-15 {
            return (f64::NEG_INFINITY, 0.0);
        }
        if piv != k {
            sign_det = -sign_det;
            for j in k..n {
                a.swap(k * n + j, piv * n + j);
            }
        }
        let diag = a[k * n + k];
        log_abs += diag.norm().ln();
        arg_sum += diag.im.atan2(diag.re);
        for i in (k + 1)..n {
            let f = a[i * n + k].div(diag);
            if f.re == 0.0 && f.im == 0.0 {
                continue;
            }
            for j in (k + 1)..n {
                a[i * n + j] = a[i * n + j].sub(f.mul(a[k * n + j]));
            }
        }
    }
    if sign_det < 0.0 {
        arg_sum += PI;
    }
    let mut wrapped = (arg_sum + PI).rem_euclid(2.0 * PI) - PI;
    if wrapped <= -PI {
        wrapped += 2.0 * PI;
    }
    (log_abs, wrapped)
}

pub fn hermitian_eig(n: usize, h_in: &[C64]) -> (Vec<f64>, Vec<Vec<C64>>) {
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
    for _sweep in 0..120 {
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

pub fn hermitian_sign(n: usize, hw: &[C64]) -> (Vec<C64>, f64) {
    let (vals, vecs) = hermitian_eig(n, hw);
    let min_abs = vals.iter().map(|x| x.abs()).fold(f64::INFINITY, f64::min);
    let mut sgn = vec![C64::ZERO; n * n];
    for (k, &lam) in vals.iter().enumerate() {
        let s = if lam >= 0.0 { 1.0 } else { -1.0 };
        let vk = &vecs[k];
        for i in 0..n {
            let vi = vk[i].scale(s);
            for j in 0..n {
                sgn[i * n + j] = sgn[i * n + j].add(vi.mul(vk[j].conj()));
            }
        }
    }
    (sgn, min_abs)
}

pub fn overlap_projector_ns(n: usize, hw: &[C64]) -> (Vec<C64>, Vec<C64>, f64, i32, f64) {
    let mut v = vec![C64::ZERO; n];
    for i in 0..n {
        let x = ((i + 1) as f64) * 0.6180339887498949;
        v[i] = C64::new((2.0 * PI * x).cos(), 0.3 * (2.0 * PI * x * 1.3247).sin());
    }
    let vn = vnorm(&v);
    for z in &mut v {
        *z = z.scale(1.0 / vn);
    }
    let mut lmax = 1.0f64;
    for _ in 0..18 {
        let mut w = vec![C64::ZERO; n];
        for i in 0..n {
            let mut s = C64::ZERO;
            let row = &hw[i * n..(i + 1) * n];
            for j in 0..n {
                s = s.add(row[j].mul(v[j]));
            }
            w[i] = s;
        }
        let wn = vnorm(&w);
        lmax = wn;
        for i in 0..n {
            v[i] = w[i].scale(1.0 / wn);
        }
    }
    let scale = 1.0 / (1.05 * lmax);
    let mut y: Vec<C64> = hw.iter().map(|z| z.scale(scale)).collect();
    let mut s2_err = 1.0;
    for _it in 0..55 {
        let y2 = mat_mul_par(n, n, n, &y, &y);
        let mut diff_sq = 0.0;
        let mut rhs = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let id = if i == j { 1.0 } else { 0.0 };
                let e = C64::new(id - y2[i * n + j].re, -y2[i * n + j].im);
                diff_sq += e.norm_sqr();
                rhs[i * n + j] = C64::new(
                    if i == j { 3.0 } else { 0.0 } - y2[i * n + j].re,
                    -y2[i * n + j].im,
                );
            }
        }
        s2_err = diff_sq.sqrt();
        if s2_err < 1e-12 {
            break;
        }
        let yn = mat_mul_par(n, n, n, &y, &rhs);
        for i in 0..n {
            for j in i..n {
                let avg = yn[i * n + j].add(yn[j * n + i].conj()).scale(0.25);
                y[i * n + j] = avg;
                y[j * n + i] = avg.conj();
            }
        }
    }
    let abs_hw = mat_mul_par(n, n, n, &y, hw);
    let shift = 1.05 * lmax;
    let mut u = vec![C64::ZERO; n];
    for i in 0..n {
        let x = ((i + 7) as f64) * 0.6180339887498949;
        u[i] = C64::new((2.0 * PI * x).cos(), 0.4 * (2.0 * PI * x * 1.618).sin());
    }
    let un = vnorm(&u);
    for z in &mut u {
        *z = z.scale(1.0 / un);
    }
    let mut lmin = lmax;
    for _ in 0..25 {
        let mut w = vec![C64::ZERO; n];
        for i in 0..n {
            let mut s = u[i].scale(shift);
            let row = &abs_hw[i * n..(i + 1) * n];
            for j in 0..n {
                s = s.sub(row[j].mul(u[j]));
            }
            w[i] = s;
        }
        let rq = vdot(&u, &w).re;
        lmin = (shift - rq).max(0.0);
        let wn = vnorm(&w);
        if wn < 1e-14 {
            break;
        }
        for i in 0..n {
            u[i] = w[i].scale(1.0 / wn);
        }
    }
    let tr = mat_trace(n, &y).re;
    let ind = (-0.5 * tr).round() as i32;
    let mut p_plus = vec![C64::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            let mut val = y[i * n + j].scale(-0.5);
            if i == j {
                val = val.add(C64::new(0.5, 0.0));
            }
            p_plus[i * n + j] = val;
        }
    }
    (p_plus, y, s2_err, ind, lmin)
}

pub fn projector_basis(n: usize, p_plus: &[C64]) -> (usize, Vec<Vec<C64>>) {
    let rank = mat_trace(n, p_plus).re.round() as usize;
    let mut cols: Vec<(f64, usize)> = (0..n)
        .map(|j| {
            let mut n2 = 0.0;
            for i in 0..n {
                n2 += p_plus[i * n + j].norm_sqr();
            }
            (n2, j)
        })
        .collect();
    cols.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut basis: Vec<Vec<C64>> = Vec::with_capacity(rank);
    for &(_, j) in &cols {
        if basis.len() == rank {
            break;
        }
        let mut v: Vec<C64> = (0..n).map(|i| p_plus[i * n + j]).collect();
        for _ in 0..2 {
            for b in &basis {
                let d = vdot(b, &v);
                vaxpy(&mut v, d.scale(-1.0), b);
            }
        }
        let nm = vnorm(&v);
        if nm > 1e-6 {
            for z in &mut v {
                *z = z.scale(1.0 / nm);
            }
            basis.push(v);
        }
    }
    assert_eq!(basis.len(), rank);
    (rank, basis)
}

pub fn twisted_loop_holonomy(
    n: usize,
    projectors: &[Vec<C64>],
    g_close: Option<&[C64]>,
) -> (f64, f64, C64) {
    let m = projectors.len();
    let bases: Vec<(usize, Vec<Vec<C64>>)> =
        projectors.iter().map(|p| projector_basis(n, p)).collect();
    let r = bases[0].0;
    for b in &bases {
        assert_eq!(b.0, r, "topological sector jumped along loop");
    }
    let mut tot_la = 0.0;
    let mut tot_ag = 0.0;
    for k in 0..m {
        let v1 = &bases[k].1;
        let v2_owned: Vec<Vec<C64>>;
        let v2: &[Vec<C64>] = if k + 1 < m {
            &bases[k + 1].1
        } else if let Some(gc) = g_close {
            v2_owned = bases[0]
                .1
                .iter()
                .map(|vec0| {
                    let mut out = vec![C64::ZERO; n];
                    for row in 0..n {
                        let mut s = C64::ZERO;
                        let gr = &gc[row * n..(row + 1) * n];
                        for col in 0..n {
                            s = s.add(gr[col].mul(vec0[col]));
                        }
                        out[row] = s;
                    }
                    out
                })
                .collect();
            &v2_owned
        } else {
            &bases[0].1
        };
        let mut ov = vec![C64::ZERO; r * r];
        for i in 0..r {
            for j in 0..r {
                ov[i * r + j] = vdot(&v1[i], &v2[j]);
            }
        }
        let (la, ag) = mat_log_det(r, &ov);
        tot_la += la;
        tot_ag += ag;
    }
    let mut wrapped = (tot_ag + PI).rem_euclid(2.0 * PI) - PI;
    if wrapped <= -PI {
        wrapped += 2.0 * PI;
    }
    (tot_la, wrapped, C64::new(wrapped.cos(), wrapped.sin()))
}

pub fn euclidean_gammas() -> ([[[C64; 4]; 4]; 4], [f64; 4]) {
    let mut g = [[[C64::ZERO; 4]; 4]; 4];
    g[0][0][2] = C64::ONE;
    g[0][1][3] = C64::ONE;
    g[0][2][0] = C64::ONE;
    g[0][3][1] = C64::ONE;

    g[1][0][3] = C64::new(0.0, -1.0);
    g[1][1][2] = C64::new(0.0, -1.0);
    g[1][2][1] = C64::new(0.0, 1.0);
    g[1][3][0] = C64::new(0.0, 1.0);

    g[2][0][3] = C64::new(-1.0, 0.0);
    g[2][1][2] = C64::new(1.0, 0.0);
    g[2][2][1] = C64::new(1.0, 0.0);
    g[2][3][0] = C64::new(-1.0, 0.0);

    g[3][0][2] = C64::new(0.0, -1.0);
    g[3][1][3] = C64::new(0.0, 1.0);
    g[3][2][0] = C64::new(0.0, 1.0);
    g[3][3][1] = C64::new(0.0, -1.0);

    (g, [1.0, 1.0, -1.0, -1.0])
}

pub fn extract_sub(dim: usize, m: &[C64], idx: &[usize]) -> Vec<C64> {
    let k = idx.len();
    let mut out = vec![C64::ZERO; k * k];
    for (r, &ri) in idx.iter().enumerate() {
        for (c, &ci) in idx.iter().enumerate() {
            out[r * k + c] = m[ri * dim + ci];
        }
    }
    out
}

pub fn gamma_r_mat(t_len: usize, block: usize) -> Vec<C64> {
    let (gammas, _) = euclidean_gammas();
    let dim = t_len * block;
    let n_int = block / 4;
    let mut gr = vec![C64::ZERO; dim * dim];
    for t in 0..t_len {
        let rt = t_len - 1 - t;
        for k in 0..n_int {
            for sa in 0..4 {
                for sb in 0..4 {
                    let gv = gammas[0][sa][sb];
                    if gv.norm_sqr() > 0.0 {
                        let row = (t * n_int + k) * 4 + sa;
                        let col = (rt * n_int + k) * 4 + sb;
                        gr[row * dim + col] = gv;
                    }
                }
            }
        }
    }
    gr
}

pub fn d4_pos_roots_12() -> [[i32; 4]; 12] {
    [
        [1, 1, 0, 0],
        [1, -1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, -1],
        [1, 0, 1, 0],
        [1, 0, -1, 0],
        [0, 1, 0, 1],
        [0, 1, 0, -1],
        [1, 0, 0, 1],
        [1, 0, 0, -1],
        [0, 1, 1, 0],
        [0, 1, -1, 0],
    ]
}

pub fn d4_to_basis(x: [i32; 4]) -> [i32; 4] {
    let c3 = x[3];
    let c2 = x[2] - c3;
    let diff = x[1] - c2;
    let sum = x[0];
    [(sum + diff) / 2, (sum - diff) / 2, c2, c3]
}

pub struct LatticeTorus {
    pub n_sites: usize,
    pub is_d4: bool,
    pub l_side: i32,
    pub basis_coords: Vec<[i32; 4]>,
    pub theta_coords: Vec<[f64; 4]>,
    pub hops: Vec<Vec<(usize, [i32; 4], [i32; 4], [f64; 4])>>,
}

pub fn build_d4_torus(l: i32) -> LatticeTorus {
    let d4_basis = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]];
    let mut basis_coords = Vec::new();
    let mut theta_coords = Vec::new();
    let mut idx = BTreeMap::new();
    for c0 in 0..l {
        for c1 in 0..l {
            for c2 in 0..l {
                for c3 in 0..l {
                    let id = basis_coords.len();
                    let c = [c0, c1, c2, c3];
                    let mut th = [0.0; 4];
                    for k in 0..4 {
                        for mu in 0..4 {
                            th[mu] += (c[k] * d4_basis[k][mu]) as f64 * (PI / (l as f64));
                        }
                    }
                    basis_coords.push(c);
                    theta_coords.push(th);
                    idx.insert(c, id);
                }
            }
        }
    }
    let n_sites = basis_coords.len();
    let roots = d4_pos_roots_12();
    let mut hops = vec![Vec::with_capacity(12); n_sites];
    for sid in 0..n_sites {
        let c = basis_coords[sid];
        for &r in &roots {
            let dc = d4_to_basis(r);
            let cn = [
                (c[0] + dc[0]).rem_euclid(l),
                (c[1] + dc[1]).rem_euclid(l),
                (c[2] + dc[2]).rem_euclid(l),
                (c[3] + dc[3]).rem_euclid(l),
            ];
            let dth = [
                (r[0] as f64) * (PI / (l as f64)),
                (r[1] as f64) * (PI / (l as f64)),
                (r[2] as f64) * (PI / (l as f64)),
                (r[3] as f64) * (PI / (l as f64)),
            ];
            hops[sid].push((idx[&cn], r, dc, dth));
        }
    }
    LatticeTorus {
        n_sites,
        is_d4: true,
        l_side: l,
        basis_coords,
        theta_coords,
        hops,
    }
}

pub fn build_z4_torus(l: i32) -> LatticeTorus {
    let mut basis_coords = Vec::new();
    let mut theta_coords = Vec::new();
    let mut idx = BTreeMap::new();
    for x0 in 0..l {
        for x1 in 0..l {
            for x2 in 0..l {
                for x3 in 0..l {
                    let id = basis_coords.len();
                    let c = [x0, x1, x2, x3];
                    let th = [
                        (x0 as f64) * (2.0 * PI / (l as f64)),
                        (x1 as f64) * (2.0 * PI / (l as f64)),
                        (x2 as f64) * (2.0 * PI / (l as f64)),
                        (x3 as f64) * (2.0 * PI / (l as f64)),
                    ];
                    basis_coords.push(c);
                    theta_coords.push(th);
                    idx.insert(c, id);
                }
            }
        }
    }
    let n_sites = basis_coords.len();
    let dirs = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
    let mut hops = vec![Vec::with_capacity(4); n_sites];
    for sid in 0..n_sites {
        let c = basis_coords[sid];
        for &r in &dirs {
            let cn = [
                (c[0] + r[0]).rem_euclid(l),
                (c[1] + r[1]).rem_euclid(l),
                (c[2] + r[2]).rem_euclid(l),
                (c[3] + r[3]).rem_euclid(l),
            ];
            let dth = [
                (r[0] as f64) * (2.0 * PI / (l as f64)),
                (r[1] as f64) * (2.0 * PI / (l as f64)),
                (r[2] as f64) * (2.0 * PI / (l as f64)),
                (r[3] as f64) * (2.0 * PI / (l as f64)),
            ];
            hops[sid].push((idx[&cn], r, r, dth));
        }
    }
    LatticeTorus {
        n_sites,
        is_d4: false,
        l_side: l,
        basis_coords,
        theta_coords,
        hops,
    }
}

pub fn build_hw<F>(torus: &LatticeTorus, nc: usize, r_w: f64, m_bare: f64, link_rep: F) -> Vec<C64>
where
    F: Fn(usize, usize, usize, [i32; 4], [i32; 4], [f64; 4]) -> Vec<C64>,
{
    let (gammas, g5) = euclidean_gammas();
    let dim = torus.n_sites * 4 * nc;
    let mut dw = vec![C64::ZERO; dim * dim];
    let (ww, wd, n_pos) = if torus.is_d4 {
        (r_w / 6.0, 1.0 / 6.0, 12.0)
    } else {
        (r_w, 1.0, 4.0)
    };
    let dm = n_pos * ww - m_bare;
    for x in 0..torus.n_sites {
        for s in 0..4 {
            for c in 0..nc {
                let i = (x * 4 + s) * nc + c;
                dw[i * dim + i] = C64::new(dm, 0.0);
            }
        }
        for (h_idx, &(y, r, dc, dth)) in torus.hops[x].iter().enumerate() {
            let ur = link_rep(x, y, h_idx, r, dc, dth);
            let ua = mat_adj(nc, nc, &ur);
            let mut rs = [[C64::ZERO; 4]; 4];
            for mu in 0..4 {
                if r[mu] != 0 {
                    for sa in 0..4 {
                        for sb in 0..4 {
                            rs[sa][sb] = rs[sa][sb].add(gammas[mu][sa][sb].scale(r[mu] as f64));
                        }
                    }
                }
            }
            for sa in 0..4 {
                for sb in 0..4 {
                    let id = if sa == sb {
                        C64::new(ww, 0.0)
                    } else {
                        C64::ZERO
                    };
                    let sf = rs[sa][sb].scale(wd).sub(id).scale(0.5);
                    let sbw = rs[sa][sb].scale(-wd).sub(id).scale(0.5);
                    if sf.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (x * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (y * 4 + sb) * nc + cb;
                                dw[row * dim + col] =
                                    dw[row * dim + col].add(sf.mul(ur[ca * nc + cb]));
                            }
                        }
                    }
                    if sbw.norm_sqr() > 0.0 {
                        for ca in 0..nc {
                            let row = (y * 4 + sa) * nc + ca;
                            for cb in 0..nc {
                                let col = (x * 4 + sb) * nc + cb;
                                dw[row * dim + col] =
                                    dw[row * dim + col].add(sbw.mul(ua[ca * nc + cb]));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut hw = vec![C64::ZERO; dim * dim];
    for x in 0..torus.n_sites {
        for s in 0..4 {
            let sg = g5[s];
            for c in 0..nc {
                let row = (x * 4 + s) * nc + c;
                for col in 0..dim {
                    hw[row * dim + col] = dw[row * dim + col].scale(sg);
                }
            }
        }
    }
    hw
}

pub fn su5_generators() -> Vec<Vec<C64>> {
    let mut gens = Vec::with_capacity(24);
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut g_sym = vec![C64::ZERO; 25];
            g_sym[a * 5 + b] = C64::I;
            g_sym[b * 5 + a] = C64::I;
            gens.push(g_sym);
            let mut g_anti = vec![C64::ZERO; 25];
            g_anti[a * 5 + b] = C64::ONE;
            g_anti[b * 5 + a] = C64::new(-1.0, 0.0);
            gens.push(g_anti);
        }
    }
    for k in 1..5usize {
        let mut g_cart = vec![C64::ZERO; 25];
        let norm = (2.0 / ((k * (k + 1)) as f64)).sqrt();
        for j in 0..k {
            g_cart[j * 5 + j] = C64::new(0.0, norm);
        }
        g_cart[k * 5 + k] = C64::new(0.0, -(k as f64) * norm);
        gens.push(g_cart);
    }
    gens
}

pub fn su5_rep_fivebar_grp(u5: &[C64]) -> Vec<C64> {
    u5.iter().map(|z| z.conj()).collect()
}

pub fn su5_rep_ten_grp(u5: &[C64]) -> Vec<C64> {
    let mut pairs = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            pairs.push((i, j));
        }
    }
    let mut out = vec![C64::ZERO; 100];
    for (r, &(i, j)) in pairs.iter().enumerate() {
        for (c, &(k, l)) in pairs.iter().enumerate() {
            out[r * 10 + c] = u5[i * 5 + k]
                .mul(u5[j * 5 + l])
                .sub(u5[i * 5 + l].mul(u5[j * 5 + k]));
        }
    }
    out
}

pub fn su5_rep_fivebar_alg(x5: &[C64]) -> Vec<C64> {
    x5.iter().map(|z| z.conj()).collect()
}

pub fn su5_rep_ten_alg(x5: &[C64]) -> Vec<C64> {
    let mut pairs = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            pairs.push((i, j));
        }
    }
    let mut out = vec![C64::ZERO; 100];
    for (r, &(i, j)) in pairs.iter().enumerate() {
        for (c, &(k, l)) in pairs.iter().enumerate() {
            let mut v = C64::ZERO;
            if j == l {
                v = v.add(x5[i * 5 + k]);
            }
            if i == k {
                v = v.add(x5[j * 5 + l]);
            }
            if j == k {
                v = v.sub(x5[i * 5 + l]);
            }
            if i == l {
                v = v.sub(x5[j * 5 + k]);
            }
            out[r * 10 + c] = v;
        }
    }
    out
}

pub fn d4_16_flux_phase(c: [i32; 4], dc: [i32; 4], m01: i32, m23: i32) -> f64 {
    let cn = [c[0] + dc[0], c[1] + dc[1], c[2] + dc[2], c[3] + dc[3]];
    let nw = [
        cn[0].div_euclid(2),
        cn[1].div_euclid(2),
        cn[2].div_euclid(2),
        cn[3].div_euclid(2),
    ];
    let cm = [
        cn[0].rem_euclid(2),
        cn[1].rem_euclid(2),
        cn[2].rem_euclid(2),
        cn[3].rem_euclid(2),
    ];
    let phi01 = 0.5 * PI * (m01 as f64);
    let phi23 = 0.5 * PI * (m23 as f64);
    let th01 = -(phi01 * (c[0] as f64 + 0.5 * dc[0] as f64) * (dc[1] as f64)
        - PI * (m01 * nw[0] * cm[1]) as f64);
    let th23 = phi23 * (c[2] as f64 + 0.5 * dc[2] as f64) * (dc[3] as f64)
        - PI * (m23 * nw[2] * cm[3]) as f64;
    th01 + th23
}

pub fn eval_continuum_a(
    gens: &[Vec<C64>],
    p: [f64; 4],
    lambda: f64,
    s1: f64,
    s2: f64,
) -> [Vec<C64>; 4] {
    let mut a_mu = [
        vec![C64::ZERO; 25],
        vec![C64::ZERO; 25],
        vec![C64::ZERO; 25],
        vec![C64::ZERO; 25],
    ];
    let add_g = |dst: &mut [C64], gi: usize, cf: f64| {
        for k in 0..25 {
            dst[k] = dst[k].add(gens[gi][k].scale(cf));
        }
    };
    add_g(&mut a_mu[0], 0, lambda * (0.14 * p[1].cos() + 0.25 * s1));
    add_g(&mut a_mu[1], 1, lambda * (0.12 * p[2].sin() + 0.22 * s2));
    add_g(&mut a_mu[2], 3, lambda * (0.13 * p[3].cos() - 0.20 * s1));
    add_g(&mut a_mu[3], 6, lambda * (0.15 * p[0].sin() + 0.24 * s2));
    add_g(&mut a_mu[0], 6, lambda * (0.15 * p[0].sin()));
    add_g(&mut a_mu[1], 7, lambda * (0.11 * (p[0] + p[3]).cos()));
    add_g(&mut a_mu[2], 7, lambda * (-0.11 * (p[0] + p[3]).cos()));
    add_g(&mut a_mu[3], 10, lambda * (0.13 * (p[1] + p[2]).sin()));
    add_g(&mut a_mu[1], 10, lambda * (0.18 * s1));
    add_g(&mut a_mu[2], 14, lambda * (0.14 * p[2].cos()));
    add_g(&mut a_mu[0], 14, lambda * (-0.14 * p[2].cos() + 0.21 * s2));
    add_g(&mut a_mu[1], 15, lambda * (0.12 * p[1].sin()));
    add_g(&mut a_mu[3], 15, lambda * (0.12 * p[1].sin()));
    add_g(&mut a_mu[2], 18, lambda * (0.13 * (p[0] - p[2]).cos() - 0.19 * s2));
    add_g(&mut a_mu[0], 19, lambda * (0.11 * (p[1] - p[3]).sin()));
    add_g(&mut a_mu[3], 19, lambda * (0.17 * s1));
    add_g(&mut a_mu[0], 23, lambda * (0.16 * (0.5 + 0.5 * p[0].cos())));
    add_g(&mut a_mu[1], 23, lambda * (0.16 * (0.5 + 0.5 * p[0].cos())));
    add_g(&mut a_mu[2], 23, lambda * (0.16 * (0.5 + 0.5 * p[0].cos()) + 0.20 * s1));
    add_g(&mut a_mu[3], 23, lambda * (-0.16 * (0.5 + 0.5 * p[0].cos()) + 0.20 * s2));
    a_mu
}

#[allow(clippy::too_many_arguments)]
pub fn make_matched_link(
    torus: &LatticeTorus,
    gens: &[Vec<C64>],
    q_mode: usize,
    lambda: f64,
    s1: f64,
    s2: f64,
    x: usize,
    r: [i32; 4],
    dc: [i32; 4],
    dth: [f64; 4],
) -> Vec<C64> {
    let mut u_topo = vec![C64::ZERO; 25];
    if q_mode == 0 {
        for i in 0..5 {
            u_topo[i * 5 + i] = C64::ONE;
        }
    } else {
        let th = d4_16_flux_phase(torus.basis_coords[x], dc, 1, 1);
        let ep = C64::new(th.cos(), th.sin());
        let em = ep.conj();
        u_topo[0] = ep;
        u_topo[6] = em;
        u_topo[12] = C64::ONE;
        u_topo[18] = C64::ONE;
        u_topo[24] = C64::ONE;
    }
    if lambda == 0.0 && s1 == 0.0 && s2 == 0.0 {
        return u_topo;
    }
    let base_th = torus.theta_coords[x];
    let shift = [0.23, 0.41, 0.59, 0.77];
    let mid = [
        base_th[0] + 0.5 * dth[0] + shift[0],
        base_th[1] + 0.5 * dth[1] + shift[1],
        base_th[2] + 0.5 * dth[2] + shift[2],
        base_th[3] + 0.5 * dth[3] + shift[3],
    ];
    let a_mu = eval_continuum_a(gens, mid, lambda, s1, s2);
    let mut x_alg = vec![C64::ZERO; 25];
    for mu in 0..4 {
        if r[mu] != 0 {
            let rf = r[mu] as f64;
            for k in 0..25 {
                x_alg[k] = x_alg[k].add(a_mu[mu][k].scale(rf));
            }
        }
    }
    let u_def = mat_exp_small(5, &x_alg);
    mat_mul(5, 5, 5, &u_topo, &u_def)
}
