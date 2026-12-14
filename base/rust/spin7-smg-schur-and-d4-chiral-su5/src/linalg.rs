//! Deterministic complex linear algebra, parallel matrix multiplication, scaling-and-squaring
//! matrix exponential, Hermitian Jacobi eigensolver, Newton-Schulz overlap sign function, and
//! gauge-invariant Pancharatnam-Berry loop holonomy. Zero unsafe code, zero PRNG.

use std::f64::consts::PI;
use std::thread;

/// Double-precision complex number.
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
    pub fn from_polar(r: f64, theta: f64) -> Self {
        Self {
            re: r * theta.cos(),
            im: r * theta.sin(),
        }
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
    pub fn add(self, o: Self) -> Self {
        Self {
            re: self.re + o.re,
            im: self.im + o.im,
        }
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self {
            re: self.re - o.re,
            im: self.im - o.im,
        }
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }

    #[inline]
    pub fn div(self, o: Self) -> Self {
        let d = o.norm_sqr();
        Self {
            re: (self.re * o.re + self.im * o.im) / d,
            im: (self.im * o.re - self.re * o.im) / d,
        }
    }

    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

/// Deterministic inner product `<a | b> = sum_i conj(a_i) * b_i`.
pub fn vdot(a: &[C64], b: &[C64]) -> C64 {
    let mut s = C64::ZERO;
    for i in 0..a.len() {
        s = s.add(a[i].conj().mul(b[i]));
    }
    s
}

/// Euclidean 2-norm of a complex vector.
pub fn vnorm(a: &[C64]) -> f64 {
    a.iter().map(|x| x.norm_sqr()).sum::<f64>().sqrt()
}

/// Scales a complex vector by a real scalar.
pub fn vscale(a: &[C64], s: f64) -> Vec<C64> {
    a.iter().map(|&x| x.scale(s)).collect()
}

/// In-place `y += alpha * x`.
pub fn vaxpy(y: &mut [C64], alpha: C64, x: &[C64]) {
    for i in 0..y.len() {
        y[i] = y[i].add(alpha.mul(x[i]));
    }
}

/// Deterministic normalized starting vector with zero PRNG.
pub fn deterministic_start(n: usize, seed_shift: usize) -> Vec<C64> {
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        let x = ((i + seed_shift) as f64) * 0.6180339887498949;
        let re = (2.0 * PI * x).cos()
            + 0.37 * (3.1415926535 * ((i * 7 + seed_shift) as f64) * 0.13).sin();
        let im = (2.0 * PI * x * 1.3247179572).sin() * 0.5;
        v.push(C64::new(re, im));
    }
    let nm = vnorm(&v);
    vscale(&v, 1.0 / nm)
}

/// Deterministic parallel row-major complex matrix multiplication `A (m x k) * B (k x n)`.
/// Each output entry is computed in fixed inner-loop order `p = 0..k`, guaranteeing bit-exact
/// determinism independent of thread scheduling.
pub fn mat_mul_par(m: usize, k: usize, n: usize, a: &[C64], b: &[C64]) -> Vec<C64> {
    let mut bt = vec![C64::ZERO; n * k];
    for r in 0..k {
        for c in 0..n {
            bt[c * k + r] = b[r * n + c];
        }
    }
    let mut out = vec![C64::ZERO; m * n];
    let n_threads = if m * k * n >= 2_000_000 { 8usize.min(m) } else { 1usize };
    if n_threads == 1 {
        for i in 0..m {
            let a_row = &a[i * k..(i + 1) * k];
            let c_row = &mut out[i * n..(i + 1) * n];
            for j in 0..n {
                let b_col = &bt[j * k..(j + 1) * k];
                let mut sr = 0.0f64;
                let mut si = 0.0f64;
                for p in 0..k {
                    let av = a_row[p];
                    let bv = b_col[p];
                    sr += av.re * bv.re - av.im * bv.im;
                    si += av.re * bv.im + av.im * bv.re;
                }
                c_row[j] = C64::new(sr, si);
            }
        }
        return out;
    }
    let chunk_rows = m.div_ceil(n_threads);
    thread::scope(|s| {
        let bt_ref = &bt;
        for (t_idx, chunk) in out.chunks_mut(chunk_rows * n).enumerate() {
            let row_start = t_idx * chunk_rows;
            let rows_here = chunk.len() / n;
            s.spawn(move || {
                for di in 0..rows_here {
                    let i = row_start + di;
                    let a_row = &a[i * k..(i + 1) * k];
                    let c_row = &mut chunk[di * n..(di + 1) * n];
                    for j in 0..n {
                        let b_col = &bt_ref[j * k..(j + 1) * k];
                        let mut sr = 0.0f64;
                        let mut si = 0.0f64;
                        for p in 0..k {
                            let av = a_row[p];
                            let bv = b_col[p];
                            sr += av.re * bv.re - av.im * bv.im;
                            si += av.re * bv.im + av.im * bv.re;
                        }
                        c_row[j] = C64::new(sr, si);
                    }
                }
            });
        }
    });
    out
}

/// Conjugate transpose of an `m x n` row-major complex matrix.
pub fn mat_adj(m: usize, n: usize, a: &[C64]) -> Vec<C64> {
    let mut out = vec![C64::ZERO; n * m];
    for i in 0..m {
        for j in 0..n {
            out[j * m + i] = a[i * n + j].conj();
        }
    }
    out
}

/// Frobenius norm of a complex matrix.
pub fn mat_frob(a: &[C64]) -> f64 {
    a.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Trace of an `n x n` row-major complex matrix.
pub fn mat_trace(n: usize, a: &[C64]) -> C64 {
    let mut s = C64::ZERO;
    for i in 0..n {
        s = s.add(a[i * n + i]);
    }
    s
}

/// Frobenius norm of the commutator `A B - B A`.
pub fn mat_comm_norm(n: usize, a: &[C64], b: &[C64]) -> f64 {
    let ab = mat_mul_par(n, n, n, a, b);
    let ba = mat_mul_par(n, n, n, b, a);
    let mut s = 0.0;
    for i in 0..(n * n) {
        s += ab[i].sub(ba[i]).norm_sqr();
    }
    s.sqrt()
}

/// Exact matrix exponential `exp(X)` via scaling-and-squaring plus degree-16 Taylor series.
pub fn mat_exp_small(n: usize, x: &[C64]) -> Vec<C64> {
    let norm = mat_frob(x);
    let mut s_pow = 0u32;
    let mut scale = 1.0f64;
    while norm * scale > 0.25 {
        scale *= 0.5;
        s_pow += 1;
    }
    let xs: Vec<C64> = x.iter().map(|z| z.scale(scale)).collect();
    let mut res = vec![C64::ZERO; n * n];
    let mut term = vec![C64::ZERO; n * n];
    for i in 0..n {
        res[i * n + i] = C64::ONE;
        term[i * n + i] = C64::ONE;
    }
    for k in 1..=16 {
        term = mat_mul_par(n, n, n, &term, &xs);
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
    for _ in 0..s_pow {
        res = mat_mul_par(n, n, n, &res, &res);
    }
    res
}

/// Deterministic Hermitian Jacobi eigensolver returning `(evals_ascending, evecs_col_major)`.
pub fn mat_hermitian_eigen(n: usize, a_in: &[C64]) -> (Vec<f64>, Vec<C64>) {
    let mut a = a_in.to_vec();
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
                if mag < 1e-15 {
                    continue;
                }
                let app = a[p * n + p].re;
                let aqq = a[q * n + q].re;
                let phase = apq.scale(1.0 / mag);
                let tau = (aqq - app) / (2.0 * mag);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                let s_ph = phase.scale(s);
                let s_phc = phase.conj().scale(s);
                for r in 0..n {
                    if r == p || r == q {
                        continue;
                    }
                    let arp = a[r * n + p];
                    let arq = a[r * n + q];
                    let nrp = arp.scale(c).sub(arq.mul(s_phc));
                    let nrq = arp.mul(s_ph).add(arq.scale(c));
                    a[r * n + p] = nrp;
                    a[p * n + r] = nrp.conj();
                    a[r * n + q] = nrq;
                    a[q * n + r] = nrq.conj();
                }
                a[p * n + p] = C64::new(app - t * mag, 0.0);
                a[q * n + q] = C64::new(aqq + t * mag, 0.0);
                a[p * n + q] = C64::ZERO;
                a[q * n + p] = C64::ZERO;
                for r in 0..n {
                    let vp = v[p * n + r];
                    let vq = v[q * n + r];
                    v[p * n + r] = vp.scale(c).sub(vq.mul(s_phc));
                    v[q * n + r] = vp.mul(s_ph).add(vq.scale(c));
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| a[i * n + i].re.total_cmp(&a[j * n + j].re));
    let mut evals = Vec::with_capacity(n);
    let mut evecs = vec![C64::ZERO; n * n];
    for (new_c, &old_c) in order.iter().enumerate() {
        evals.push(a[old_c * n + old_c].re);
        for r in 0..n {
            evecs[new_c * n + r] = v[old_c * n + r];
        }
    }
    (evals, evecs)
}

/// Computes `P_+ = (I - sgn(H_W)) / 2` via adaptive 3rd/5th-order Newton-Schulz iteration with
/// explicit assertions `||S^2 - I||_F < 1e-11` and `||[S, H]||_F / ||H||_F < 1e-11`.
/// Returns `(p_plus, s2_err, comm_err, index, est_lmin_hw2)`.
pub fn overlap_projector_ns(n: usize, hw: &[C64]) -> (Vec<C64>, f64, f64, i32, f64) {
    let mut v = vec![C64::ZERO; n];
    for i in 0..n {
        let f = (i as f64 + 1.0) * 0.61803398875;
        v[i] = C64::new((2.0 * PI * f).cos(), 0.3 * (2.0 * PI * f * 1.4142).sin());
    }
    let mut nm = vnorm(&v);
    for z in &mut v {
        *z = z.scale(1.0 / nm);
    }
    let mut spec_max = 1.0f64;
    for _ in 0..16 {
        let mut w = vec![C64::ZERO; n];
        for i in 0..n {
            let mut s = C64::ZERO;
            for j in 0..n {
                s = s.add(hw[i * n + j].mul(v[j]));
            }
            w[i] = s;
        }
        nm = vnorm(&w);
        spec_max = nm;
        for i in 0..n {
            v[i] = w[i].scale(1.0 / nm);
        }
    }
    let inv_s = 1.0 / (1.05 * spec_max);
    let mut x: Vec<C64> = hw.iter().map(|z| z.scale(inv_s)).collect();

    let mut s2_err = f64::INFINITY;
    for _iter in 0..32 {
        let x2 = mat_mul_par(n, n, n, &x, &x);
        let mut err2 = 0.0;
        for i in 0..n {
            for j in 0..n {
                let d = if i == j {
                    x2[i * n + j].sub(C64::ONE)
                } else {
                    x2[i * n + j]
                };
                err2 += d.norm_sqr();
            }
        }
        s2_err = err2.sqrt();
        if s2_err < 1e-12 {
            break;
        }
        if s2_err > 1.0 {
            let mut poly = vec![C64::ZERO; n * n];
            for i in 0..n {
                for j in 0..n {
                    let diag = if i == j { C64::new(3.0, 0.0) } else { C64::ZERO };
                    poly[i * n + j] = diag.sub(x2[i * n + j]).scale(0.5);
                }
            }
            x = mat_mul_par(n, n, n, &x, &poly);
        } else {
            let x4 = mat_mul_par(n, n, n, &x2, &x2);
            let mut poly = vec![C64::ZERO; n * n];
            for i in 0..n {
                for j in 0..n {
                    let diag = if i == j { C64::new(15.0, 0.0) } else { C64::ZERO };
                    poly[i * n + j] = diag
                        .sub(x2[i * n + j].scale(10.0))
                        .add(x4[i * n + j].scale(3.0))
                        .scale(0.125);
                }
            }
            x = mat_mul_par(n, n, n, &x, &poly);
        }
        for i in 0..n {
            x[i * n + i] = C64::new(x[i * n + i].re, 0.0);
            for j in (i + 1)..n {
                let avg = x[i * n + j].add(x[j * n + i].conj()).scale(0.5);
                x[i * n + j] = avg;
                x[j * n + i] = avg.conj();
            }
        }
    }

    let sh = mat_mul_par(n, n, n, &x, hw);
    let hs = mat_mul_par(n, n, n, hw, &x);
    let mut c2 = 0.0;
    for i in 0..(n * n) {
        c2 += sh[i].sub(hs[i]).norm_sqr();
    }
    let comm_err = c2.sqrt() / mat_frob(hw).max(1e-30);

    assert!(
        s2_err < 1e-11,
        "Newton-Schulz sign involution residual exceeded 1e-11: {s2_err:.3e}"
    );
    assert!(
        comm_err < 1e-11,
        "Newton-Schulz commutator residual exceeded 1e-11: {comm_err:.3e}"
    );

    // Shifted power iteration for spectral gap estimate lambda_min(H_W^2)
    let s_max2 = (1.02 * spec_max) * (1.02 * spec_max);
    let mut u = vec![C64::ZERO; n];
    for i in 0..n {
        let f = (i as f64 + 3.0) * 0.7548776662;
        u[i] = C64::new((2.0 * PI * f).cos(), 0.25 * (2.0 * PI * f * 1.732).sin());
    }
    let mut unm = vnorm(&u);
    for z in &mut u {
        *z = z.scale(1.0 / unm);
    }
    let mut lmin_est = s_max2;
    for _ in 0..40 {
        let mut t1 = vec![C64::ZERO; n];
        for i in 0..n {
            let mut s = C64::ZERO;
            for j in 0..n {
                s = s.add(hw[i * n + j].mul(u[j]));
            }
            t1[i] = s;
        }
        let mut t2 = vec![C64::ZERO; n];
        for i in 0..n {
            let mut s = C64::ZERO;
            for j in 0..n {
                s = s.add(hw[i * n + j].mul(t1[j]));
            }
            t2[i] = s;
        }
        let mut ray = 0.0;
        let mut w = vec![C64::ZERO; n];
        for i in 0..n {
            ray += u[i].conj().mul(t2[i]).re;
            w[i] = u[i].scale(s_max2).sub(t2[i]);
        }
        lmin_est = ray;
        unm = vnorm(&w);
        for i in 0..n {
            u[i] = w[i].scale(1.0 / unm);
        }
    }

    let tr_s = mat_trace(n, &x).re;
    let index = (-0.5 * tr_s).round() as i32;
    let mut p_plus = vec![C64::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            let diag = if i == j { C64::ONE } else { C64::ZERO };
            p_plus[i * n + j] = diag.sub(x[i * n + j]).scale(0.5);
        }
    }
    (p_plus, s2_err, comm_err, index, lmin_est)
}

/// Extracts an orthonormal basis `V` of `Im(P_+)` via column-pivoted two-pass Gram-Schmidt.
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
        for _pass in 0..2 {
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
    assert_eq!(
        basis.len(),
        rank,
        "projector basis rank mismatch: got {} expected {}",
        basis.len(),
        rank
    );
    (rank, basis)
}

/// Exact complex `(log|det M|, arg det M in (-pi, pi])` via partial-pivoting LU decomposition.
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

/// Gauge-invariant Pancharatnam-Berry holonomy `arg det prod_m (V_m^dag V_{m+1})` around a closed
/// projector loop in a fixed topological sector.
pub fn closed_loop_berry_holonomy(n: usize, projectors: &[Vec<C64>]) -> (f64, f64) {
    let m = projectors.len();
    let bases: Vec<(usize, Vec<Vec<C64>>)> =
        projectors.iter().map(|p| projector_basis(n, p)).collect();
    let r = bases[0].0;
    for b in &bases {
        assert_eq!(
            b.0, r,
            "all projectors along loop must lie in the same topological sector"
        );
    }
    let mut total_log_abs = 0.0;
    let mut total_arg = 0.0;
    for k in 0..m {
        let kn = (k + 1) % m;
        let v1 = &bases[k].1;
        let v2 = &bases[kn].1;
        let mut ov = vec![C64::ZERO; r * r];
        for i in 0..r {
            for j in 0..r {
                ov[i * r + j] = vdot(&v1[i], &v2[j]);
            }
        }
        let (la, ag) = mat_log_det(r, &ov);
        total_log_abs += la;
        total_arg += ag;
    }
    let mut wrapped = (total_arg + PI).rem_euclid(2.0 * PI) - PI;
    if wrapped <= -PI {
        wrapped += 2.0 * PI;
    }
    (total_log_abs, wrapped)
}

/// Exact `2 x 2` complex matrix inverse `(det, inv)`.
pub fn inv_2x2(m: [[C64; 2]; 2]) -> (C64, [[C64; 2]; 2]) {
    let det = m[0][0].mul(m[1][1]).sub(m[0][1].mul(m[1][0]));
    let inv = [
        [m[1][1].div(det), m[0][1].scale(-1.0).div(det)],
        [m[1][0].scale(-1.0).div(det), m[0][0].div(det)],
    ];
    (det, inv)
}

/// Chiral-basis 4D Euclidean Hermitian Dirac matrices `(gammas[0..4], gamma5_diag)`.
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
