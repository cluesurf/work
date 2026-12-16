//! Independent verification crate for `E_8 = D_4 ⊕ D_4*` glued by `D_4` triality,
//! exact `E_8 ⊃ E_6 × SU(3)_F ⊃ Spin(10) × U(1)_ψ × SU(3)_F` three-generation chiral
//! branching (`3 × 16_L`), Cayley-Dickson octonions `𝕆`, and the 27-dimensional
//! Albert algebra `J_3(𝕆)` with Freudenthal cubic determinant and Koide cone audit.

/// Doubled `D_4` root coordinates `2r ∈ ℤ^4` (`‖2r‖² = 8`).
pub fn d4_roots_doubled() -> Vec<[i32; 4]> {
    let mut roots = Vec::with_capacity(24);
    for i in 0..4 {
        for j in (i + 1)..4 {
            for &si in &[2, -2] {
                for &sj in &[2, -2] {
                    let mut v = [0; 4];
                    v[i] = si;
                    v[j] = sj;
                    roots.push(v);
                }
            }
        }
    }
    roots
}

/// Minimal `D_4*` vector coset `8_v` in doubled coordinates (`‖2w‖² = 4`).
pub fn coset_v_doubled() -> Vec<[i32; 4]> {
    let mut out = Vec::with_capacity(8);
    for i in 0..4 {
        for &s in &[2, -2] {
            let mut v = [0; 4];
            v[i] = s;
            out.push(v);
        }
    }
    out
}

/// Minimal `D_4*` spinor coset `8_s` (even minus count) in doubled coordinates (`‖2w‖² = 4`).
pub fn coset_s_doubled() -> Vec<[i32; 4]> {
    let mut out = Vec::with_capacity(8);
    for mask in 0u8..16 {
        if mask.count_ones() % 2 == 0 {
            let mut v = [1; 4];
            for i in 0..4 {
                if (mask >> i) & 1 == 1 {
                    v[i] = -1;
                }
            }
            out.push(v);
        }
    }
    out
}

/// Minimal `D_4*` cospinor coset `8_c` (odd minus count) in doubled coordinates (`‖2w‖² = 4`).
pub fn coset_c_doubled() -> Vec<[i32; 4]> {
    let mut out = Vec::with_capacity(8);
    for mask in 0u8..16 {
        if mask.count_ones() % 2 == 1 {
            let mut v = [1; 4];
            for i in 0..4 {
                if (mask >> i) & 1 == 1 {
                    v[i] = -1;
                }
            }
            out.push(v);
        }
    }
    out
}

/// Pair two 4D integer vectors into an 8D vector `(u, v) ∈ ℤ^4 ⊕ ℤ^4`.
pub fn pair4(u: [i32; 4], v: [i32; 4]) -> [i32; 8] {
    [u[0], u[1], u[2], u[3], v[0], v[1], v[2], v[3]]
}

/// Construct all 240 `E_8` roots in doubled coordinates from `D_4 ⊕ D_4` glued by triality.
pub fn e8_roots_from_d4_triality() -> Vec<[i32; 8]> {
    let d4 = d4_roots_doubled();
    let cv = coset_v_doubled();
    let cs = coset_s_doubled();
    let cc = coset_c_doubled();
    let zero = [0; 4];

    let mut roots = Vec::with_capacity(240);
    for &r in &d4 {
        roots.push(pair4(r, zero));
    }
    for &r in &d4 {
        roots.push(pair4(zero, r));
    }
    for &a in &cv {
        for &b in &cv {
            roots.push(pair4(a, b));
        }
    }
    for &a in &cs {
        for &b in &cs {
            roots.push(pair4(a, b));
        }
    }
    for &a in &cc {
        for &b in &cc {
            roots.push(pair4(a, b));
        }
    }
    roots
}

/// Apply the order-3 `D_4` triality operator `T` (`2T ∈ M_4(ℤ)`) to a doubled 4D vector.
pub fn apply_triality_4(v: [i32; 4]) -> [i32; 4] {
    const M: [[i32; 4]; 4] = [
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 1, -1],
        [-1, 1, 1, -1],
    ];
    let mut out = [0; 4];
    for i in 0..4 {
        let sum: i32 = (0..4).map(|j| M[i][j] * v[j]).sum();
        assert_eq!(sum % 2, 0, "triality output must be divisible by 2");
        out[i] = sum / 2;
    }
    out
}

/// Apply simultaneous diagonal triality `T ⊕ T` to an 8D vector.
pub fn apply_triality_8(x: [i32; 8]) -> [i32; 8] {
    let u = apply_triality_4([x[0], x[1], x[2], x[3]]);
    let v = apply_triality_4([x[4], x[5], x[6], x[7]]);
    pair4(u, v)
}

/// Dot product in `ℤ^8`.
pub fn dot8(a: [i32; 8], b: [i32; 8]) -> i32 {
    (0..8).map(|i| a[i] * b[i]).sum()
}

/// `SU(3)_F` Dynkin weight `(w_1, w_2) = ((x_5 - x_6)/2, (x_6 - x_7)/2)`.
pub fn su3_weight(x: [i32; 8]) -> (i32, i32) {
    assert_eq!((x[5] - x[6]) % 2, 0);
    assert_eq!((x[6] - x[7]) % 2, 0);
    ((x[5] - x[6]) / 2, (x[6] - x[7]) / 2)
}

/// `U(1)_ψ` charge `q_ψ = -(x_5 + x_6 + x_7)`.
pub fn q_psi(x: [i32; 8]) -> i32 {
    -(x[5] + x[6] + x[7])
}

/// `Spin(10)` projection `(x_0, x_1, x_2, x_3, x_4)`.
pub fn spin10_weight(x: [i32; 8]) -> [i32; 5] {
    [x[0], x[1], x[2], x[3], x[4]]
}

/// Hamilton quaternion over `f64`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Quat {
    pub a: [f64; 4],
}

impl Quat {
    pub fn add(self, o: Self) -> Self {
        Self {
            a: [
                self.a[0] + o.a[0],
                self.a[1] + o.a[1],
                self.a[2] + o.a[2],
                self.a[3] + o.a[3],
            ],
        }
    }

    pub fn sub(self, o: Self) -> Self {
        Self {
            a: [
                self.a[0] - o.a[0],
                self.a[1] - o.a[1],
                self.a[2] - o.a[2],
                self.a[3] - o.a[3],
            ],
        }
    }

    pub fn neg(self) -> Self {
        Self {
            a: [-self.a[0], -self.a[1], -self.a[2], -self.a[3]],
        }
    }

    pub fn smul(self, c: f64) -> Self {
        Self {
            a: [c * self.a[0], c * self.a[1], c * self.a[2], c * self.a[3]],
        }
    }

    pub fn conj(self) -> Self {
        Self {
            a: [self.a[0], -self.a[1], -self.a[2], -self.a[3]],
        }
    }

    pub fn mul(self, o: Self) -> Self {
        let [a0, a1, a2, a3] = self.a;
        let [b0, b1, b2, b3] = o.a;
        Self {
            a: [
                a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
            ],
        }
    }

    pub fn norm_sq(self) -> f64 {
        self.a.iter().map(|v| v * v).sum()
    }
}

/// Cayley-Dickson octonion `𝕆 = ℍ ⊕ ℍ` over `f64`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Oct {
    pub p: Quat,
    pub q: Quat,
}

impl Oct {
    pub fn from_array(v: [f64; 8]) -> Self {
        Self {
            p: Quat { a: [v[0], v[1], v[2], v[3]] },
            q: Quat { a: [v[4], v[5], v[6], v[7]] },
        }
    }

    pub fn add(self, o: Self) -> Self {
        Self { p: self.p.add(o.p), q: self.q.add(o.q) }
    }

    pub fn sub(self, o: Self) -> Self {
        Self { p: self.p.sub(o.p), q: self.q.sub(o.q) }
    }

    pub fn smul(self, c: f64) -> Self {
        Self { p: self.p.smul(c), q: self.q.smul(c) }
    }

    pub fn conj(self) -> Self {
        Self { p: self.p.conj(), q: self.q.neg() }
    }

    pub fn mul(self, o: Self) -> Self {
        Self {
            p: self.p.mul(o.p).sub(o.q.conj().mul(self.q)),
            q: o.q.mul(self.p).add(self.q.mul(o.p.conj())),
        }
    }

    pub fn re(self) -> f64 {
        self.p.a[0]
    }

    pub fn norm_sq(self) -> f64 {
        self.p.norm_sq() + self.q.norm_sq()
    }
}

/// Element of the 27-dimensional Albert algebra `J_3(𝕆)` of `3 × 3` Hermitian octonionic matrices.
#[derive(Clone, Copy, Debug, Default)]
pub struct Albert {
    pub d1: f64,
    pub d2: f64,
    pub d3: f64,
    pub x1: Oct,
    pub x2: Oct,
    pub x3: Oct,
}

impl Albert {
    pub fn one() -> Self {
        Self {
            d1: 1.0,
            d2: 1.0,
            d3: 1.0,
            x1: Oct::default(),
            x2: Oct::default(),
            x3: Oct::default(),
        }
    }

    pub fn add(self, o: Self) -> Self {
        Self {
            d1: self.d1 + o.d1,
            d2: self.d2 + o.d2,
            d3: self.d3 + o.d3,
            x1: self.x1.add(o.x1),
            x2: self.x2.add(o.x2),
            x3: self.x3.add(o.x3),
        }
    }

    pub fn sub(self, o: Self) -> Self {
        Self {
            d1: self.d1 - o.d1,
            d2: self.d2 - o.d2,
            d3: self.d3 - o.d3,
            x1: self.x1.sub(o.x1),
            x2: self.x2.sub(o.x2),
            x3: self.x3.sub(o.x3),
        }
    }

    pub fn smul(self, c: f64) -> Self {
        Self {
            d1: c * self.d1,
            d2: c * self.d2,
            d3: c * self.d3,
            x1: self.x1.smul(c),
            x2: self.x2.smul(c),
            x3: self.x3.smul(c),
        }
    }

    pub fn trace(self) -> f64 {
        self.d1 + self.d2 + self.d3
    }

    pub fn quad_inv(self) -> f64 {
        self.d1 * self.d2 + self.d2 * self.d3 + self.d3 * self.d1
            - self.x1.norm_sq()
            - self.x2.norm_sq()
            - self.x3.norm_sq()
    }

    pub fn det(self) -> f64 {
        self.d1 * self.d2 * self.d3
            - self.d1 * self.x1.norm_sq()
            - self.d2 * self.x2.norm_sq()
            - self.d3 * self.x3.norm_sq()
            + 2.0 * self.x1.mul(self.x2).mul(self.x3).re()
    }

    /// Jordan product `X ∘ Y = (X Y + Y X) / 2` in `J_3(𝕆)`.
    pub fn jordan_mul(self, o: Self) -> Self {
        let d1 = self.d1 * o.d1
            + self.x3.mul(o.x3.conj()).re()
            + self.x2.conj().mul(o.x2).re();
        let d2 = self.d2 * o.d2
            + self.x3.conj().mul(o.x3).re()
            + self.x1.mul(o.x1.conj()).re();
        let d3 = self.d3 * o.d3
            + self.x2.mul(o.x2.conj()).re()
            + self.x1.conj().mul(o.x1).re();

        // (X Y + Y X)_{23} / 2 = ((d2+d3) y1 + (o.d2+o.d3) x1 + x3̄ y2̄ + y3̄ x2̄) / 2
        let x1 = self
            .x1
            .smul(o.d2 + o.d3)
            .add(o.x1.smul(self.d2 + self.d3))
            .add(self.x3.conj().mul(o.x2.conj()))
            .add(o.x3.conj().mul(self.x2.conj()))
            .smul(0.5);
        let x2 = self
            .x2
            .smul(o.d3 + o.d1)
            .add(o.x2.smul(self.d3 + self.d1))
            .add(self.x1.conj().mul(o.x3.conj()))
            .add(o.x1.conj().mul(self.x3.conj()))
            .smul(0.5);
        let x3 = self
            .x3
            .smul(o.d1 + o.d2)
            .add(o.x3.smul(self.d1 + self.d2))
            .add(self.x2.conj().mul(o.x1.conj()))
            .add(o.x2.conj().mul(self.x1.conj()))
            .smul(0.5);

        Self { d1, d2, d3, x1, x2, x3 }
    }

    pub fn sq(self) -> Self {
        self.jordan_mul(self)
    }

    pub fn frobenius_norm(self) -> f64 {
        (self.d1 * self.d1
            + self.d2 * self.d2
            + self.d3 * self.d3
            + 2.0 * (self.x1.norm_sq() + self.x2.norm_sq() + self.x3.norm_sq()))
        .sqrt()
    }
}

/// Compute Koide ratio `Q = (m1 + m2 + m3) / (√m1 + √m2 + √m3)²` for positive masses.
pub fn koide_ratio(m1: f64, m2: f64, m3: f64) -> f64 {
    let s = m1.sqrt() + m2.sqrt() + m3.sqrt();
    (m1 + m2 + m3) / (s * s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn next_f64(state: &mut u64) -> f64 {
        // Deterministic SplitMix64 generator for reproducible algebraic verification
        *state = state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        let u = (z >> 11) as f64 / ((1u64 << 53) as f64);
        2.0 * u - 1.0
    }

    fn sample_oct(state: &mut u64) -> Oct {
        let mut arr = [0.0; 8];
        for slot in &mut arr {
            *slot = next_f64(state);
        }
        Oct::from_array(arr)
    }

    fn sample_albert(state: &mut u64) -> Albert {
        Albert {
            d1: next_f64(state),
            d2: next_f64(state),
            d3: next_f64(state),
            x1: sample_oct(state),
            x2: sample_oct(state),
            x3: sample_oct(state),
        }
    }

    #[test]
    fn test_e8_d4_triality_gluing_and_automorphism() {
        let roots = e8_roots_from_d4_triality();
        assert_eq!(roots.len(), 240);

        let root_set: BTreeSet<[i32; 8]> = roots.iter().copied().collect();
        assert_eq!(root_set.len(), 240, "all 240 E_8 roots must be distinct");

        for &r in &roots {
            assert_eq!(dot8(r, r), 8, "every doubled E_8 root has norm^2 = 8");
        }

        for &r in &roots {
            for &s in &roots {
                let d = dot8(r, s);
                assert_eq!(d % 4, 0, "E_8 inner product (r,s) must be an integer");
                assert!((-8..=8).contains(&d), "inner product bound |(r,s)| <= 2");
                // Weyl reflection closure: s_r(s) = s - (r·s) r in standard coords,
                // which in doubled coords is s - (dot8(r, s) / 4) * r
                let k = d / 4;
                let mut refl = [0i32; 8];
                for mu in 0..8 {
                    refl[mu] = s[mu] - k * r[mu];
                }
                assert!(
                    root_set.contains(&refl),
                    "Weyl reflection s_r(s) must remain in E_8"
                );
            }
        }

        // Verify T ⊕ T preserves E_8 and has order 3, cycling 8_v×8_v -> 8_c×8_c -> 8_s×8_s -> 8_v×8_v
        let cv: BTreeSet<[i32; 4]> = coset_v_doubled().into_iter().collect();
        let cs: BTreeSet<[i32; 4]> = coset_s_doubled().into_iter().collect();
        let cc: BTreeSet<[i32; 4]> = coset_c_doubled().into_iter().collect();

        for &r in &roots {
            let t1 = apply_triality_8(r);
            let t2 = apply_triality_8(t1);
            let t3 = apply_triality_8(t2);
            assert!(root_set.contains(&t1));
            assert_eq!(t3, r, "(T ⊕ T)^3 = I_8");
        }

        for &a in &cv {
            assert!(cc.contains(&apply_triality_4(a)));
        }
        for &a in &cc {
            assert!(cs.contains(&apply_triality_4(a)));
        }
        for &a in &cs {
            assert!(cv.contains(&apply_triality_4(a)));
        }
    }

    #[test]
    fn test_e8_branching_three_identical_chiral_16l_generations() {
        let roots = e8_roots_from_d4_triality();
        let root_set: BTreeSet<[i32; 8]> = roots.iter().copied().collect();

        let su3_roots: BTreeSet<(i32, i32)> = [
            (2, -1),
            (-1, 2),
            (1, 1),
            (-2, 1),
            (1, -2),
            (-1, -1),
        ]
        .into_iter()
        .collect();
        let fund_weights = [(1, 0), (-1, 1), (0, -1)];
        let antifund_weights = [(-1, 0), (1, -1), (0, 1)];

        let mut e6_count = 0usize;
        let mut su3_count = 0usize;
        let mut gen_sets: [Vec<[i32; 8]>; 3] = Default::default();
        let mut antigen_sets: [Vec<[i32; 8]>; 3] = Default::default();

        for &r in &roots {
            let w = su3_weight(r);
            if w == (0, 0) {
                e6_count += 1;
            } else if su3_roots.contains(&w) {
                su3_count += 1;
            } else if let Some(idx) = fund_weights.iter().position(|&fw| fw == w) {
                gen_sets[idx].push(r);
            } else if let Some(idx) = antifund_weights.iter().position(|&aw| aw == w) {
                antigen_sets[idx].push(r);
            } else {
                panic!("unexpected SU(3)_F weight {:?}", w);
            }
        }

        assert_eq!(e6_count, 72);
        assert_eq!(su3_count, 6);

        let mut spin10_16l_by_gen: Vec<BTreeSet<[i32; 5]>> = Vec::new();
        for g in 0..3 {
            assert_eq!(gen_sets[g].len(), 27);
            assert_eq!(antigen_sets[g].len(), 27);

            let mut c16 = 0usize;
            let mut c10 = 0usize;
            let mut c1 = 0usize;
            let mut sum_q = 0i32;
            let mut sum_q3 = 0i32;
            let mut w16 = BTreeSet::new();

            for &r in &gen_sets[g] {
                let q = q_psi(r);
                sum_q += q;
                sum_q3 += q * q * q;
                match q {
                    1 => {
                        c16 += 1;
                        let sw = spin10_weight(r);
                        assert!(sw.iter().all(|&v| v == 1 || v == -1));
                        let prod: i32 = sw.iter().product();
                        assert_eq!(prod, 1, "must be positive chirality 16_L");
                        w16.insert(sw);

                        // Verify mirror involution -r ∈ (27̄, 3̄) with opposite chirality
                        let neg_r = [-r[0], -r[1], -r[2], -r[3], -r[4], -r[5], -r[6], -r[7]];
                        assert!(root_set.contains(&neg_r));
                        assert_eq!(su3_weight(neg_r), antifund_weights[g]);
                        assert_eq!(q_psi(neg_r), -1);
                        let neg_prod: i32 = spin10_weight(neg_r).iter().product();
                        assert_eq!(neg_prod, -1, "mirror state must have opposite chirality 16̄_L");
                    }
                    -2 => c10 += 1,
                    4 => c1 += 1,
                    _ => panic!("unexpected U(1)_psi charge {}", q),
                }
            }
            assert_eq!((c16, c10, c1), (16, 10, 1));
            assert_eq!(sum_q, 0);
            assert_eq!(sum_q3, 0);
            assert_eq!(w16.len(), 16);
            spin10_16l_by_gen.push(w16);
        }

        assert_eq!(spin10_16l_by_gen[0], spin10_16l_by_gen[1]);
        assert_eq!(spin10_16l_by_gen[1], spin10_16l_by_gen[2]);
    }

    #[test]
    fn test_octonions_and_albert_cayley_hamilton() {
        let mut seed = 0x2026_1216_u64;

        // 1,000 octonion trials: 8-square identity, alternativity, flexibility, cyclic Re
        for _ in 0..1000 {
            let x = sample_oct(&mut seed);
            let y = sample_oct(&mut seed);
            let z = sample_oct(&mut seed);

            let norm_err = (x.mul(y).norm_sq() - x.norm_sq() * y.norm_sq()).abs();
            assert!(norm_err < 1e-13, "8-square error {}", norm_err);

            let left_alt = x.mul(x).mul(y).sub(x.mul(x.mul(y))).norm_sq().sqrt();
            let right_alt = y.mul(x).mul(x).sub(y.mul(x.mul(x))).norm_sq().sqrt();
            let flex = x.mul(y).mul(x).sub(x.mul(y.mul(x))).norm_sq().sqrt();
            let re_assoc = (x.mul(y).mul(z).re() - x.mul(y.mul(z)).re()).abs();
            assert!(left_alt < 1e-13);
            assert!(right_alt < 1e-13);
            assert!(flex < 1e-13);
            assert!(re_assoc < 1e-13);
        }

        // Explicit non-associativity witness
        let e1 = Oct::from_array([0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]);
        let e2 = Oct::from_array([0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0]);
        let e4 = Oct::from_array([0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]);
        assert!(e1.mul(e2).mul(e4).sub(e1.mul(e2.mul(e4))).norm_sq() > 1.0);

        // 500 Albert algebra J_3(𝕆) trials: full 27-component Cayley-Hamilton identity
        // X^3 - T(X) X^2 + S(X) X - det(X) I = 0
        let mut max_ch_err = 0.0f64;
        for _ in 0..500 {
            let x = sample_albert(&mut seed);
            let x2 = x.sq();
            let x3 = x.jordan_mul(x2);
            let t = x.trace();
            let s = x.quad_inv();
            let d = x.det();

            let residual = x3
                .sub(x2.smul(t))
                .add(x.smul(s))
                .sub(Albert::one().smul(d));
            let err = residual.frobenius_norm();
            if err > max_ch_err {
                max_ch_err = err;
            }
            assert!(err < 1e-12, "Cayley-Hamilton residual {}", err);

            // Verify traceless norm identity ||X_0||_F^2 = (2/3) T^2 - 2 S
            let x0 = x.sub(Albert::one().smul(t / 3.0));
            let lhs = x0.sq().trace();
            let rhs = (2.0 / 3.0) * t * t - 2.0 * s;
            assert!((lhs - rhs).abs() < 1e-12);
        }
        assert!(max_ch_err < 1e-12);
    }

    #[test]
    fn test_pdg_koide_ratio_audit() {
        // PDG 2024 charged lepton pole masses (MeV)
        let m_e = 0.510_998_950_00_f64;
        let m_mu = 105.658_375_5_f64;
        let m_tau = 1776.86_f64;
        let q_lep = koide_ratio(m_e, m_mu, m_tau);
        let two_thirds = 2.0 / 3.0;
        assert!(
            (q_lep - two_thirds).abs() < 1.0e-5,
            "charged lepton Koide ratio Q = {:.9}, diff = {:.3e}",
            q_lep,
            (q_lep - two_thirds).abs()
        );

        // Equivalent Jordan invariant ratio T^2 / (6 S) = 1 on the 45-degree cone
        let cone_ratio = |m1: f64, m2: f64, m3: f64| -> f64 {
            let l1 = m1.sqrt();
            let l2 = m2.sqrt();
            let l3 = m3.sqrt();
            let t = l1 + l2 + l3;
            let s = l1 * l2 + l2 * l3 + l3 * l1;
            (t * t) / (6.0 * s)
        };

        assert!(
            (q_lep - 0.666_661).abs() < 1.0e-6,
            "Q_lep = {:.9}",
            q_lep
        );
        let diff_lep = (two_thirds - q_lep).abs();
        assert!(
            (diff_lep - 6.2e-6).abs() < 1.0e-6,
            "|2/3 - Q_lep| = {:.3e}",
            diff_lep
        );
        let c_lep = cone_ratio(m_e, m_mu, m_tau);
        assert!(
            (c_lep - 0.999_982).abs() < 2.0e-6,
            "T^2/(6S) leptons = {:.9}",
            c_lep
        );

        // Candid audit of quark triples (PDG 2024 MS-bar / pole): quarks do NOT sit on Q = 2/3
        let q_down = koide_ratio(4.67, 93.4, 4180.0);
        let c_down = cone_ratio(4.67, 93.4, 4180.0);
        assert!((q_down - 0.731).abs() < 1.0e-3, "Q_down = {:.6}", q_down);
        assert!(
            ((q_down - two_thirds) - 0.065).abs() < 1.0e-3,
            "Q_down - 2/3 = {:.6}",
            q_down - two_thirds
        );
        assert!((c_down - 1.241).abs() < 1.0e-3, "T^2/(6S) down = {:.6}", c_down);

        let q_up = koide_ratio(2.16, 1270.0, 172_690.0);
        let c_up = cone_ratio(2.16, 1270.0, 172_690.0);
        assert!((q_up - 0.849).abs() < 1.0e-3, "Q_up = {:.6}", q_up);
        assert!(
            ((q_up - two_thirds) - 0.182).abs() < 1.0e-3,
            "Q_up - 2/3 = {:.6}",
            q_up - two_thirds
        );
        assert!((c_up - 2.207).abs() < 1.0e-3, "T^2/(6S) up = {:.6}", c_up);
    }
}
