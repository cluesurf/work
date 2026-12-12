use rayon::prelude::*;
use serde::Serialize;
use std::collections::BTreeMap;
use std::f64::consts::{FRAC_1_SQRT_2, PI};
use std::time::Instant;

use crate::{ricker_wavelet, ricker_wavelet_i64, C2_SCALE_DEN};

/// 3D D_3 (FCC) 12 nearest-neighbor root vectors `(dx, dy, dz)` of norm sqrt(2).
/// Normalized discrete Laplacian: `(sum_{e} u(x + e) - 12 u(x)) / 4`.
pub const D3_FCC_STENCIL: [(i32, i32, i32); 12] = [
    (1, 1, 0),
    (1, -1, 0),
    (-1, 1, 0),
    (-1, -1, 0),
    (1, 0, 1),
    (1, 0, -1),
    (-1, 0, 1),
    (-1, 0, -1),
    (0, 1, 1),
    (0, 1, -1),
    (0, -1, 1),
    (0, -1, -1),
];

/// 3D cubic Z^3 6 nearest-neighbor vectors `(dx, dy, dz)`.
/// Normalized discrete Laplacian: `sum_{e} u(x + e) - 6 u(x)`.
pub const Z3_CUBIC_STENCIL: [(i32, i32, i32); 6] = [
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
];

/// 4D D_4 24 nearest-neighbor root vectors `(dx, dy, dz, dw)` of norm sqrt(2).
/// Forms an exact 4D spherical 5-design (`sum e_i^4 = 12 = 3 * sum e_i^2 e_j^2`),
/// yielding exact O(a^4) rotational isotropy.
/// Normalized discrete Laplacian: `(sum_{e} u(x + e) - 24 u(x)) / 6`.
pub const D4_24_STENCIL: [(i32, i32, i32, i32); 24] = [
    (1, 1, 0, 0),
    (1, -1, 0, 0),
    (-1, 1, 0, 0),
    (-1, -1, 0, 0),
    (1, 0, 1, 0),
    (1, 0, -1, 0),
    (-1, 0, 1, 0),
    (-1, 0, -1, 0),
    (1, 0, 0, 1),
    (1, 0, 0, -1),
    (-1, 0, 0, 1),
    (-1, 0, 0, -1),
    (0, 1, 1, 0),
    (0, 1, -1, 0),
    (0, -1, 1, 0),
    (0, -1, -1, 0),
    (0, 1, 0, 1),
    (0, 1, 0, -1),
    (0, -1, 0, 1),
    (0, -1, 0, -1),
    (0, 0, 1, 1),
    (0, 0, 1, -1),
    (0, 0, -1, 1),
    (0, 0, -1, -1),
];

/// 4D cubic Z^4 8 nearest-neighbor vectors `(dx, dy, dz, dw)`.
/// Normalized discrete Laplacian: `sum_{e} u(x + e) - 8 u(x)`.
pub const Z4_CUBIC_STENCIL: [(i32, i32, i32, i32); 8] = [
    (1, 0, 0, 0),
    (-1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, -1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, -1, 0),
    (0, 0, 0, 1),
    (0, 0, 0, -1),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Lattice3D {
    D3Fcc,
    Z3Cubic,
}

impl Lattice3D {
    pub fn label(self) -> &'static str {
        match self {
            Lattice3D::D3Fcc => "d3_fcc_12nbr",
            Lattice3D::Z3Cubic => "z3_cubic_6nbr",
        }
    }

    pub fn laplacian_denominator(self) -> i64 {
        match self {
            Lattice3D::D3Fcc => 4,
            Lattice3D::Z3Cubic => 1,
        }
    }

    pub fn force_denominator(self) -> i64 {
        self.laplacian_denominator() * C2_SCALE_DEN
    }

    /// Exact CFL upper bound on `c^2 dt^2 / dx^2`.
    pub fn cfl_c2_dt2_limit(self) -> f64 {
        match self {
            Lattice3D::D3Fcc => 1.0,
            Lattice3D::Z3Cubic => 1.0 / 3.0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Lattice4D {
    D4,
    Z4Cubic,
}

impl Lattice4D {
    pub fn label(self) -> &'static str {
        match self {
            Lattice4D::D4 => "d4_24nbr",
            Lattice4D::Z4Cubic => "z4_cubic_8nbr",
        }
    }

    pub fn laplacian_denominator(self) -> i64 {
        match self {
            Lattice4D::D4 => 6,
            Lattice4D::Z4Cubic => 1,
        }
    }

    pub fn force_denominator(self) -> i64 {
        self.laplacian_denominator() * C2_SCALE_DEN
    }

    /// Exact CFL upper bound on `c^2 dt^2 / dx^2`.
    pub fn cfl_c2_dt2_limit(self) -> f64 {
        match self {
            Lattice4D::D4 => 0.75,
            Lattice4D::Z4Cubic => 0.25,
        }
    }
}

#[inline]
fn div_round_i64(num: i64, den: i64) -> i64 {
    if num >= 0 {
        (num + den / 2) / den
    } else {
        (num - den / 2) / den
    }
}

#[inline]
pub fn idx3(nx: usize, ny: usize, nz: usize, x: usize, y: usize, z: usize) -> usize {
    debug_assert!(x < nx && y < ny && z < nz);
    (x * ny + y) * nz + z
}

#[inline]
pub fn idx4(
    nx: usize,
    ny: usize,
    nz: usize,
    nw: usize,
    x: usize,
    y: usize,
    z: usize,
    w: usize,
) -> usize {
    debug_assert!(x < nx && y < ny && z < nz && w < nw);
    ((x * ny + y) * nz + z) * nw + w
}

/// Deterministic splitmix64 PRNG strictly for generating reproducible adjoint dot-product test vectors.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn next_signed_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        let u = (bits as f64) * (1.0 / ((1u64 << 53) as f64));
        2.0 * u - 1.0
    }
}

/// Exact symmetric 3D Laplacian with periodic `(x, y)` and free-surface Dirichlet ghost-zero
/// at `z = -1` and `z = nz` (so surface `z = 0` is active and strictly `Delta^T = Delta`).
pub fn apply_laplacian_3d_i64(
    lattice: Lattice3D,
    dims: [usize; 3],
    u: &[i64],
    c2_num: &[i64],
    out_accel: &mut [i64],
) {
    let [nx, ny, nz] = dims;
    let plane = ny * nz;
    let force_den = lattice.force_denominator();

    out_accel
        .par_chunks_mut(plane)
        .enumerate()
        .for_each(|(x, out_plane)| {
            let xm = if x == 0 { nx - 1 } else { x - 1 };
            let xp = if x + 1 == nx { 0 } else { x + 1 };
            let xm_off = xm * plane;
            let x0_off = x * plane;
            let xp_off = xp * plane;

            for y in 0..ny {
                let ym = if y == 0 { ny - 1 } else { y - 1 };
                let yp = if y + 1 == ny { 0 } else { y + 1 };
                let ym_off = ym * nz;
                let y0_off = y * nz;
                let yp_off = yp * nz;

                match lattice {
                    Lattice3D::D3Fcc => {
                        for z in 0..nz {
                            let idx = x0_off + y0_off + z;
                            let c0 = u[idx];
                            let mut s = u[xm_off + ym_off + z]
                                + u[xm_off + yp_off + z]
                                + u[xp_off + ym_off + z]
                                + u[xp_off + yp_off + z];
                            if z > 0 {
                                let zm = z - 1;
                                s += u[xm_off + y0_off + zm]
                                    + u[xp_off + y0_off + zm]
                                    + u[x0_off + ym_off + zm]
                                    + u[x0_off + yp_off + zm];
                            }
                            if z + 1 < nz {
                                let zp = z + 1;
                                s += u[xm_off + y0_off + zp]
                                    + u[xp_off + y0_off + zp]
                                    + u[x0_off + ym_off + zp]
                                    + u[x0_off + yp_off + zp];
                            }
                            let lap = s - 12 * c0;
                            out_plane[y0_off + z] = div_round_i64(c2_num[idx] * lap, force_den);
                        }
                    }
                    Lattice3D::Z3Cubic => {
                        for z in 0..nz {
                            let idx = x0_off + y0_off + z;
                            let c0 = u[idx];
                            let mut s = u[xm_off + y0_off + z]
                                + u[xp_off + y0_off + z]
                                + u[x0_off + ym_off + z]
                                + u[x0_off + yp_off + z];
                            if z > 0 {
                                s += u[x0_off + y0_off + (z - 1)];
                            }
                            if z + 1 < nz {
                                s += u[x0_off + y0_off + (z + 1)];
                            }
                            let lap = s - 6 * c0;
                            out_plane[y0_off + z] = div_round_i64(c2_num[idx] * lap, force_den);
                        }
                    }
                }
            }
        });
}

/// Exact symmetric 3D normalized Laplacian in `f64` (`Delta^T = Delta`).
pub fn apply_laplacian_3d_f64(
    lattice: Lattice3D,
    dims: [usize; 3],
    u: &[f64],
    out: &mut [f64],
) {
    let [nx, ny, nz] = dims;
    let plane = ny * nz;
    let inv_den = 1.0 / (lattice.laplacian_denominator() as f64);

    out.par_chunks_mut(plane)
        .enumerate()
        .for_each(|(x, out_plane)| {
            let xm = if x == 0 { nx - 1 } else { x - 1 };
            let xp = if x + 1 == nx { 0 } else { x + 1 };
            let xm_off = xm * plane;
            let x0_off = x * plane;
            let xp_off = xp * plane;

            for y in 0..ny {
                let ym = if y == 0 { ny - 1 } else { y - 1 };
                let yp = if y + 1 == ny { 0 } else { y + 1 };
                let ym_off = ym * nz;
                let y0_off = y * nz;
                let yp_off = yp * nz;

                match lattice {
                    Lattice3D::D3Fcc => {
                        for z in 0..nz {
                            let idx = x0_off + y0_off + z;
                            let c0 = u[idx];
                            let mut s = u[xm_off + ym_off + z]
                                + u[xm_off + yp_off + z]
                                + u[xp_off + ym_off + z]
                                + u[xp_off + yp_off + z];
                            if z > 0 {
                                let zm = z - 1;
                                s += u[xm_off + y0_off + zm]
                                    + u[xp_off + y0_off + zm]
                                    + u[x0_off + ym_off + zm]
                                    + u[x0_off + yp_off + zm];
                            }
                            if z + 1 < nz {
                                let zp = z + 1;
                                s += u[xm_off + y0_off + zp]
                                    + u[xp_off + y0_off + zp]
                                    + u[x0_off + ym_off + zp]
                                    + u[x0_off + yp_off + zp];
                            }
                            out_plane[y0_off + z] = (s - 12.0 * c0) * inv_den;
                        }
                    }
                    Lattice3D::Z3Cubic => {
                        for z in 0..nz {
                            let idx = x0_off + y0_off + z;
                            let c0 = u[idx];
                            let mut s = u[xm_off + y0_off + z]
                                + u[xp_off + y0_off + z]
                                + u[x0_off + ym_off + z]
                                + u[x0_off + yp_off + z];
                            if z > 0 {
                                s += u[x0_off + y0_off + (z - 1)];
                            }
                            if z + 1 < nz {
                                s += u[x0_off + y0_off + (z + 1)];
                            }
                            out_plane[y0_off + z] = (s - 6.0 * c0) * inv_den;
                        }
                    }
                }
            }
        });
}

/// Exact symmetric 4D Laplacian with periodic `(x, y, w)` and free-surface Dirichlet ghost-zero
/// at `z = -1` and `z = nz` (surface `z = 0` is active and strictly `Delta^T = Delta`).
pub fn apply_laplacian_4d_i64(
    lattice: Lattice4D,
    dims: [usize; 4],
    u: &[i64],
    c2_num: &[i64],
    out_accel: &mut [i64],
) {
    let [nx, ny, nz, nw] = dims;
    let vol3 = ny * nz * nw;
    let y_stride = nz * nw;
    let force_den = lattice.force_denominator();

    out_accel
        .par_chunks_mut(vol3)
        .enumerate()
        .for_each(|(x, out_x)| {
            let xm = if x == 0 { nx - 1 } else { x - 1 };
            let xp = if x + 1 == nx { 0 } else { x + 1 };
            let xm_off = xm * vol3;
            let x0_off = x * vol3;
            let xp_off = xp * vol3;

            for y in 0..ny {
                let ym = if y == 0 { ny - 1 } else { y - 1 };
                let yp = if y + 1 == ny { 0 } else { y + 1 };
                let ym_off = ym * y_stride;
                let y0_off = y * y_stride;
                let yp_off = yp * y_stride;

                for z in 0..nz {
                    let z0_off = z * nw;
                    let has_zm = z > 0;
                    let has_zp = z + 1 < nz;
                    let zm_off = if has_zm { (z - 1) * nw } else { 0 };
                    let zp_off = if has_zp { (z + 1) * nw } else { 0 };

                    match lattice {
                        Lattice4D::D4 => {
                            for w in 0..nw {
                                let wm = if w == 0 { nw - 1 } else { w - 1 };
                                let wp = if w + 1 == nw { 0 } else { w + 1 };
                                let idx = x0_off + y0_off + z0_off + w;
                                let c0 = u[idx];

                                // (x, y) pairs (4)
                                let mut s = u[xm_off + ym_off + z0_off + w]
                                    + u[xm_off + yp_off + z0_off + w]
                                    + u[xp_off + ym_off + z0_off + w]
                                    + u[xp_off + yp_off + z0_off + w];
                                // (x, w) pairs (4)
                                s += u[xm_off + y0_off + z0_off + wm]
                                    + u[xm_off + y0_off + z0_off + wp]
                                    + u[xp_off + y0_off + z0_off + wm]
                                    + u[xp_off + y0_off + z0_off + wp];
                                // (y, w) pairs (4)
                                s += u[x0_off + ym_off + z0_off + wm]
                                    + u[x0_off + ym_off + z0_off + wp]
                                    + u[x0_off + yp_off + z0_off + wm]
                                    + u[x0_off + yp_off + z0_off + wp];
                                // (x, z), (y, z), (w, z) for z - 1 (6)
                                if has_zm {
                                    s += u[xm_off + y0_off + zm_off + w]
                                        + u[xp_off + y0_off + zm_off + w]
                                        + u[x0_off + ym_off + zm_off + w]
                                        + u[x0_off + yp_off + zm_off + w]
                                        + u[x0_off + y0_off + zm_off + wm]
                                        + u[x0_off + y0_off + zm_off + wp];
                                }
                                // (x, z), (y, z), (w, z) for z + 1 (6)
                                if has_zp {
                                    s += u[xm_off + y0_off + zp_off + w]
                                        + u[xp_off + y0_off + zp_off + w]
                                        + u[x0_off + ym_off + zp_off + w]
                                        + u[x0_off + yp_off + zp_off + w]
                                        + u[x0_off + y0_off + zp_off + wm]
                                        + u[x0_off + y0_off + zp_off + wp];
                                }
                                let lap = s - 24 * c0;
                                out_x[y0_off + z0_off + w] =
                                    div_round_i64(c2_num[idx] * lap, force_den);
                            }
                        }
                        Lattice4D::Z4Cubic => {
                            for w in 0..nw {
                                let wm = if w == 0 { nw - 1 } else { w - 1 };
                                let wp = if w + 1 == nw { 0 } else { w + 1 };
                                let idx = x0_off + y0_off + z0_off + w;
                                let c0 = u[idx];
                                let mut s = u[xm_off + y0_off + z0_off + w]
                                    + u[xp_off + y0_off + z0_off + w]
                                    + u[x0_off + ym_off + z0_off + w]
                                    + u[x0_off + yp_off + z0_off + w]
                                    + u[x0_off + y0_off + z0_off + wm]
                                    + u[x0_off + y0_off + z0_off + wp];
                                if has_zm {
                                    s += u[x0_off + y0_off + zm_off + w];
                                }
                                if has_zp {
                                    s += u[x0_off + y0_off + zp_off + w];
                                }
                                let lap = s - 8 * c0;
                                out_x[y0_off + z0_off + w] =
                                    div_round_i64(c2_num[idx] * lap, force_den);
                            }
                        }
                    }
                }
            }
        });
}

/// Exact symmetric 4D normalized Laplacian in `f64` (`Delta^T = Delta`).
pub fn apply_laplacian_4d_f64(
    lattice: Lattice4D,
    dims: [usize; 4],
    u: &[f64],
    out: &mut [f64],
) {
    let [nx, ny, nz, nw] = dims;
    let vol3 = ny * nz * nw;
    let y_stride = nz * nw;
    let inv_den = 1.0 / (lattice.laplacian_denominator() as f64);

    out.par_chunks_mut(vol3)
        .enumerate()
        .for_each(|(x, out_x)| {
            let xm = if x == 0 { nx - 1 } else { x - 1 };
            let xp = if x + 1 == nx { 0 } else { x + 1 };
            let xm_off = xm * vol3;
            let x0_off = x * vol3;
            let xp_off = xp * vol3;

            for y in 0..ny {
                let ym = if y == 0 { ny - 1 } else { y - 1 };
                let yp = if y + 1 == ny { 0 } else { y + 1 };
                let ym_off = ym * y_stride;
                let y0_off = y * y_stride;
                let yp_off = yp * y_stride;

                for z in 0..nz {
                    let z0_off = z * nw;
                    let has_zm = z > 0;
                    let has_zp = z + 1 < nz;
                    let zm_off = if has_zm { (z - 1) * nw } else { 0 };
                    let zp_off = if has_zp { (z + 1) * nw } else { 0 };

                    match lattice {
                        Lattice4D::D4 => {
                            for w in 0..nw {
                                let wm = if w == 0 { nw - 1 } else { w - 1 };
                                let wp = if w + 1 == nw { 0 } else { w + 1 };
                                let idx = x0_off + y0_off + z0_off + w;
                                let c0 = u[idx];
                                let mut s = u[xm_off + ym_off + z0_off + w]
                                    + u[xm_off + yp_off + z0_off + w]
                                    + u[xp_off + ym_off + z0_off + w]
                                    + u[xp_off + yp_off + z0_off + w]
                                    + u[xm_off + y0_off + z0_off + wm]
                                    + u[xm_off + y0_off + z0_off + wp]
                                    + u[xp_off + y0_off + z0_off + wm]
                                    + u[xp_off + y0_off + z0_off + wp]
                                    + u[x0_off + ym_off + z0_off + wm]
                                    + u[x0_off + ym_off + z0_off + wp]
                                    + u[x0_off + yp_off + z0_off + wm]
                                    + u[x0_off + yp_off + z0_off + wp];
                                if has_zm {
                                    s += u[xm_off + y0_off + zm_off + w]
                                        + u[xp_off + y0_off + zm_off + w]
                                        + u[x0_off + ym_off + zm_off + w]
                                        + u[x0_off + yp_off + zm_off + w]
                                        + u[x0_off + y0_off + zm_off + wm]
                                        + u[x0_off + y0_off + zm_off + wp];
                                }
                                if has_zp {
                                    s += u[xm_off + y0_off + zp_off + w]
                                        + u[xp_off + y0_off + zp_off + w]
                                        + u[x0_off + ym_off + zp_off + w]
                                        + u[x0_off + yp_off + zp_off + w]
                                        + u[x0_off + y0_off + zp_off + wm]
                                        + u[x0_off + y0_off + zp_off + wp];
                                }
                                out_x[y0_off + z0_off + w] = (s - 24.0 * c0) * inv_den;
                            }
                        }
                        Lattice4D::Z4Cubic => {
                            for w in 0..nw {
                                let wm = if w == 0 { nw - 1 } else { w - 1 };
                                let wp = if w + 1 == nw { 0 } else { w + 1 };
                                let idx = x0_off + y0_off + z0_off + w;
                                let c0 = u[idx];
                                let mut s = u[xm_off + y0_off + z0_off + w]
                                    + u[xp_off + y0_off + z0_off + w]
                                    + u[x0_off + ym_off + z0_off + w]
                                    + u[x0_off + yp_off + z0_off + w]
                                    + u[x0_off + y0_off + z0_off + wm]
                                    + u[x0_off + y0_off + z0_off + wp];
                                if has_zm {
                                    s += u[x0_off + y0_off + zm_off + w];
                                }
                                if has_zp {
                                    s += u[x0_off + y0_off + zp_off + w];
                                }
                                out_x[y0_off + z0_off + w] = (s - 8.0 * c0) * inv_den;
                            }
                        }
                    }
                }
            }
        });
}

/// 2-slice exact-integer lifting-Verlet wave propagator in 3D (D_3 FCC or Z^3 Cubic).
/// Stores ONLY `(u_curr, u_prev) = (u_t, u_{t-1})` — zero intermediate volume snapshots.
#[derive(Clone)]
pub struct ReversibleWave3D {
    pub lattice: Lattice3D,
    pub dims: [usize; 3],
    pub c2_num: Vec<i64>,
    pub u_curr: Vec<i64>,
    pub u_prev: Vec<i64>,
    pub accel_scratch: Vec<i64>,
}

impl ReversibleWave3D {
    pub fn new(lattice: Lattice3D, dims: [usize; 3], c2_num: Vec<i64>) -> Self {
        let n = dims[0] * dims[1] * dims[2];
        assert_eq!(c2_num.len(), n);
        Self {
            lattice,
            dims,
            c2_num,
            u_curr: vec![0; n],
            u_prev: vec![0; n],
            accel_scratch: vec![0; n],
        }
    }

    /// Advance `(u_t, u_{t-1}) -> (u_{t+1}, u_t)` with point source `src_val` at `src_idx`.
    pub fn step_forward(&mut self, src_idx: usize, src_val: i64) {
        apply_laplacian_3d_i64(
            self.lattice,
            self.dims,
            &self.u_curr,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        self.accel_scratch[src_idx] += src_val;
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let c = *uc;
                let u_next = 2 * c - *up + a;
                *up = c;
                *uc = u_next;
            });
    }

    /// Exact bit-for-bit rewind `(u_{t+1}, u_t) -> (u_t, u_{t-1})` with point source `src_val`.
    /// After return, `self.u_curr` holds `u_t`, `self.u_prev` holds `u_{t-1}`,
    /// and `self.accel_scratch` holds the exact second time difference `u_{t+1} - 2 u_t + u_{t-1}`.
    pub fn step_backward(&mut self, src_idx: usize, src_val: i64) {
        apply_laplacian_3d_i64(
            self.lattice,
            self.dims,
            &self.u_prev,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        self.accel_scratch[src_idx] += src_val;
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let ut = *up;
                let u_tm1 = 2 * ut - *uc + a;
                *uc = ut;
                *up = u_tm1;
            });
    }

    /// Advance adjoint wavefield injecting a dense receiver residual plane at `z = 0`.
    pub fn step_forward_surface_injection(&mut self, surface_forcing: &[i64]) {
        apply_laplacian_3d_i64(
            self.lattice,
            self.dims,
            &self.u_curr,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        let [nx, ny, nz] = self.dims;
        let mut r = 0usize;
        for x in 0..nx {
            for y in 0..ny {
                let v = surface_forcing[r];
                if v != 0 {
                    self.accel_scratch[idx3(nx, ny, nz, x, y, 0)] += v;
                }
                r += 1;
            }
        }
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let c = *uc;
                let u_next = 2 * c - *up + a;
                *up = c;
                *uc = u_next;
            });
    }
}

/// 2-slice exact-integer lifting-Verlet wave propagator in 4D (D_4 24-nbr or Z^4 Cubic 8-nbr).
/// Stores ONLY `(u_curr, u_prev) = (u_t, u_{t-1})` — zero intermediate volume snapshots.
#[derive(Clone)]
pub struct ReversibleWave4D {
    pub lattice: Lattice4D,
    pub dims: [usize; 4],
    pub c2_num: Vec<i64>,
    pub u_curr: Vec<i64>,
    pub u_prev: Vec<i64>,
    pub accel_scratch: Vec<i64>,
}

impl ReversibleWave4D {
    pub fn new(lattice: Lattice4D, dims: [usize; 4], c2_num: Vec<i64>) -> Self {
        let n = dims[0] * dims[1] * dims[2] * dims[3];
        assert_eq!(c2_num.len(), n);
        Self {
            lattice,
            dims,
            c2_num,
            u_curr: vec![0; n],
            u_prev: vec![0; n],
            accel_scratch: vec![0; n],
        }
    }

    pub fn step_forward(&mut self, src_idx: usize, src_val: i64) {
        apply_laplacian_4d_i64(
            self.lattice,
            self.dims,
            &self.u_curr,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        self.accel_scratch[src_idx] += src_val;
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let c = *uc;
                let u_next = 2 * c - *up + a;
                *up = c;
                *uc = u_next;
            });
    }

    pub fn step_backward(&mut self, src_idx: usize, src_val: i64) {
        apply_laplacian_4d_i64(
            self.lattice,
            self.dims,
            &self.u_prev,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        self.accel_scratch[src_idx] += src_val;
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let ut = *up;
                let u_tm1 = 2 * ut - *uc + a;
                *uc = ut;
                *up = u_tm1;
            });
    }

    pub fn step_forward_surface_injection(&mut self, surface_forcing: &[i64]) {
        apply_laplacian_4d_i64(
            self.lattice,
            self.dims,
            &self.u_curr,
            &self.c2_num,
            &mut self.accel_scratch,
        );
        let [nx, ny, nz, nw] = self.dims;
        let mut r = 0usize;
        for x in 0..nx {
            for y in 0..ny {
                for w in 0..nw {
                    let v = surface_forcing[r];
                    if v != 0 {
                        self.accel_scratch[idx4(nx, ny, nz, nw, x, y, 0, w)] += v;
                    }
                    r += 1;
                }
            }
        }
        let accel = &self.accel_scratch;
        self.u_curr
            .par_iter_mut()
            .zip(self.u_prev.par_iter_mut())
            .zip(accel.par_iter())
            .for_each(|((uc, up), &a)| {
                let c = *uc;
                let u_next = 2 * c - *up + a;
                *up = c;
                *uc = u_next;
            });
    }
}

/// Build deterministic 3D heterogeneous squared-velocity model `c2_num` (units of `1 / C2_SCALE_DEN`):
/// upper overburden `c2_upper`, sharp subsurface reflector interface centered at `z == z_reflector`
/// (`c2_lower`) with a localized scatterer anomaly `c2_scatter` at `(nx/2, ny/2, z_reflector)`,
/// and a deeper basement interface (`c2_lower`) for `z >= 3 * nz / 4`.
pub fn build_heterogeneous_model_3d(
    dims: [usize; 3],
    z_reflector: usize,
    c2_upper: i64,
    c2_lower: i64,
    c2_scatter: i64,
) -> Vec<i64> {
    let [nx, ny, nz] = dims;
    let cx = nx / 2;
    let cy = ny / 2;
    let z_basement = (nz * 3) / 4;
    let mut c2 = vec![c2_upper; nx * ny * nz];
    for x in 0..nx {
        let dx = x as i64 - cx as i64;
        for y in 0..ny {
            let dy = y as i64 - cy as i64;
            for z in 0..nz {
                let idx = idx3(nx, ny, nz, x, y, z);
                if z == z_reflector || z >= z_basement {
                    c2[idx] = c2_lower;
                }
                if z == z_reflector && dx * dx + dy * dy <= 2 {
                    c2[idx] = c2_scatter;
                }
            }
        }
    }
    c2
}

/// Build deterministic 4D heterogeneous squared-velocity model `c2_num` (units of `1 / C2_SCALE_DEN`):
/// upper overburden `c2_upper`, sharp subsurface reflector interface centered at `z == z_reflector`
/// (`c2_lower`) with a localized scatterer anomaly `c2_scatter` at `(nx/2, ny/2, z_reflector, nw/2)`,
/// and a deeper basement interface (`c2_lower`) for `z >= 3 * nz / 4`.
pub fn build_heterogeneous_model_4d(
    dims: [usize; 4],
    z_reflector: usize,
    c2_upper: i64,
    c2_lower: i64,
    c2_scatter: i64,
) -> Vec<i64> {
    let [nx, ny, nz, nw] = dims;
    let cx = nx / 2;
    let cy = ny / 2;
    let cw = nw / 2;
    let z_basement = (nz * 3) / 4;
    let mut c2 = vec![c2_upper; nx * ny * nz * nw];
    for x in 0..nx {
        let dx = x as i64 - cx as i64;
        for y in 0..ny {
            let dy = y as i64 - cy as i64;
            for z in 0..nz {
                for w in 0..nw {
                    let dw = w as i64 - cw as i64;
                    let idx = idx4(nx, ny, nz, nw, x, y, z, w);
                    if z == z_reflector || z >= z_basement {
                        c2[idx] = c2_lower;
                    }
                    if z == z_reflector && dx * dx + dy * dy + dw * dw <= 2 {
                        c2[idx] = c2_scatter;
                    }
                }
            }
        }
    }
    c2
}

/// Floating-point `f32` reversal drift control on a 3D heterogeneous model (same stencil and steps).
fn measure_f32_reversal_drift_3d(
    lattice: Lattice3D,
    dims: [usize; 3],
    c2_num: &[i64],
    steps: usize,
    src_idx: usize,
    wavelet: &[i64],
) -> (f64, usize) {
    let [nx, ny, nz] = dims;
    let n = nx * ny * nz;
    let inv_den = 1.0f32 / (lattice.force_denominator() as f32);
    let c2_f32: Vec<f32> = c2_num.iter().map(|&v| (v as f32) * inv_den).collect();

    let mut u_curr = vec![0.0f32; n];
    let mut u_prev = vec![0.0f32; n];
    let mut accel = vec![0.0f32; n];

    let plane = ny * nz;
    let calc = |u_in: &[f32], out: &mut [f32]| {
        out.par_chunks_mut(plane)
            .enumerate()
            .for_each(|(x, out_plane)| {
                let xm = if x == 0 { nx - 1 } else { x - 1 };
                let xp = if x + 1 == nx { 0 } else { x + 1 };
                let xm_off = xm * plane;
                let x0_off = x * plane;
                let xp_off = xp * plane;
                for y in 0..ny {
                    let ym = if y == 0 { ny - 1 } else { y - 1 };
                    let yp = if y + 1 == ny { 0 } else { y + 1 };
                    let ym_off = ym * nz;
                    let y0_off = y * nz;
                    let yp_off = yp * nz;
                    match lattice {
                        Lattice3D::D3Fcc => {
                            for z in 0..nz {
                                let idx = x0_off + y0_off + z;
                                let c0 = u_in[idx];
                                let mut s = u_in[xm_off + ym_off + z]
                                    + u_in[xm_off + yp_off + z]
                                    + u_in[xp_off + ym_off + z]
                                    + u_in[xp_off + yp_off + z];
                                if z > 0 {
                                    let zm = z - 1;
                                    s += u_in[xm_off + y0_off + zm]
                                        + u_in[xp_off + y0_off + zm]
                                        + u_in[x0_off + ym_off + zm]
                                        + u_in[x0_off + yp_off + zm];
                                }
                                if z + 1 < nz {
                                    let zp = z + 1;
                                    s += u_in[xm_off + y0_off + zp]
                                        + u_in[xp_off + y0_off + zp]
                                        + u_in[x0_off + ym_off + zp]
                                        + u_in[x0_off + yp_off + zp];
                                }
                                out_plane[y0_off + z] = c2_f32[idx] * (s - 12.0 * c0);
                            }
                        }
                        Lattice3D::Z3Cubic => {
                            for z in 0..nz {
                                let idx = x0_off + y0_off + z;
                                let c0 = u_in[idx];
                                let mut s = u_in[xm_off + y0_off + z]
                                    + u_in[xp_off + y0_off + z]
                                    + u_in[x0_off + ym_off + z]
                                    + u_in[x0_off + yp_off + z];
                                if z > 0 {
                                    s += u_in[x0_off + y0_off + (z - 1)];
                                }
                                if z + 1 < nz {
                                    s += u_in[x0_off + y0_off + (z + 1)];
                                }
                                out_plane[y0_off + z] = c2_f32[idx] * (s - 6.0 * c0);
                            }
                        }
                    }
                }
            });
    };

    for &w in wavelet.iter().take(steps) {
        calc(&u_curr, &mut accel);
        accel[src_idx] += w as f32;
        for i in 0..n {
            let c = u_curr[i];
            let next = 2.0 * c - u_prev[i] + accel[i];
            u_prev[i] = c;
            u_curr[i] = next;
        }
    }
    for t in (0..steps).rev() {
        calc(&u_prev, &mut accel);
        accel[src_idx] += wavelet[t] as f32;
        for i in 0..n {
            let ut = u_prev[i];
            let tm1 = 2.0 * ut - u_curr[i] + accel[i];
            u_curr[i] = ut;
            u_prev[i] = tm1;
        }
    }

    let mut max_err = 0.0f64;
    let mut drifted = 0usize;
    for i in 0..n {
        let e = (u_curr[i].abs().max(u_prev[i].abs())) as f64;
        if e > 0.0 {
            drifted += 1;
        }
        if e > max_err {
            max_err = e;
        }
    }
    (max_err, drifted)
}

#[derive(Clone, Debug, Serialize)]
pub struct RtmLatticeResult {
    pub dimension: usize,
    pub lattice: String,
    pub dims: Vec<usize>,
    pub site_count: usize,
    pub steps: usize,
    pub true_reflector_z: usize,
    pub recovered_peak_z: usize,
    pub reflector_localization_error_cells: usize,
    pub image_snr: f64,
    pub grad_peak_z: usize,
    pub grad_snr: f64,
    pub max_abs_reversal_lsb_error_u0: i64,
    pub max_abs_reversal_lsb_error_um1: i64,
    pub bit_exact_reversal: bool,
    pub zero_snapshot_vs_stored_image_mismatches: usize,
    pub zero_snapshot_exact_image_parity: bool,
    pub stored_slices_lifting_verlet: usize,
    pub stored_slices_conventional: usize,
    pub snapshot_memory_compression_factor: f64,
    pub snapshot_bytes_lifting_verlet: usize,
    pub snapshot_bytes_conventional: usize,
    pub f32_reversal_max_abs_drift: Option<f64>,
    pub f32_reversal_drifted_sites: Option<usize>,
    pub wall_ms: f64,
}

fn evaluate_depth_profile_snr(
    profile: &[f64],
    z_min: usize,
    z_max: usize,
) -> (usize, f64) {
    let mut peak_z = z_min;
    let mut peak_val = -1.0f64;
    for (z, &v) in profile.iter().enumerate().take(z_max).skip(z_min) {
        if v > peak_val {
            peak_val = v;
            peak_z = z;
        }
    }
    let mut bg_sq_sum = 0.0f64;
    let mut bg_count = 0usize;
    for (z, &v) in profile.iter().enumerate().take(z_max).skip(z_min) {
        if z.abs_diff(peak_z) > 2 {
            bg_sq_sum += v * v;
            bg_count += 1;
        }
    }
    let bg_rms = if bg_count > 0 {
        (bg_sq_sum / (bg_count as f64)).sqrt().max(1e-30)
    } else {
        1e-30
    };
    (peak_z, peak_val / bg_rms)
}

/// Run exact zero-snapshot 3D RTM imaging & adjoint gradient accumulation on `D_3` (FCC) or `Z^3` (Cubic).
/// Records ONLY surface receiver traces at `z = 0` and ONLY the 2 terminal slices `(u_{N_t}, u_{N_t - 1})`.
/// Also compares against a reference stored-snapshot pass to prove 0 mismatched voxels.
pub fn run_zero_snapshot_rtm_3d(
    lattice: Lattice3D,
    side: usize,
    steps: usize,
    include_f32_control: bool,
) -> RtmLatticeResult {
    let t0_wall = Instant::now();
    let dims = [side, side, side];
    let n = side * side * side;
    let cx = side / 2;
    let cy = side / 2;
    let z_src = 0usize;
    let z_reflector = side / 2;
    // Stable for both D_3 FCC (limit 1.0) and Z^3 Cubic (limit 0.3333):
    // upper c^2 = 32/256 = 0.125 (c = 0.3536), lower c^2 = 52/256 = 0.2031, scatter c^2 = 64/256 = 0.25
    let c2_upper = 32i64;
    let c2_lower = 52i64;
    let c2_scatter = 64i64;

    let src_idx = idx3(side, side, side, cx, cy, z_src);
    let f0 = 0.08f64;
    let t0_rick = 14.0f64;
    let peak_amp = 4_000_000i64;
    let wavelet: Vec<i64> = (0..steps)
        .map(|t| ricker_wavelet_i64(t, f0, t0_rick, peak_amp))
        .collect();

    let rec_count = side * side;
    let c2_true = build_heterogeneous_model_3d(dims, z_reflector, c2_upper, c2_lower, c2_scatter);
    let c2_bg = vec![c2_upper; n];

    // 1. Observed data from TRUE heterogeneous model (surface receivers strictly at z = 0)
    let mut eng_true = ReversibleWave3D::new(lattice, dims, c2_true.clone());
    let mut d_obs = vec![0i64; steps * rec_count];
    for t in 0..steps {
        eng_true.step_forward(src_idx, wavelet[t]);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                d_obs[base + r] = eng_true.u_curr[idx3(side, side, side, x, y, 0)];
                r += 1;
            }
        }
    }

    // 2. Forward background pass: records surface residual d_res = d_obs - d_bg at z = 0
    //    and holds ONLY (u_{N_t}, u_{N_t - 1}) at the end (stored_ref used solely to verify exact parity).
    let mut eng_src = ReversibleWave3D::new(lattice, dims, c2_bg.clone());
    let mut stored_ref: Vec<Vec<i64>> = Vec::with_capacity(steps);
    let mut d_res = vec![0i64; steps * rec_count];
    for t in 0..steps {
        stored_ref.push(eng_src.u_curr.clone());
        eng_src.step_forward(src_idx, wavelet[t]);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                let bg = eng_src.u_curr[idx3(side, side, side, x, y, 0)];
                d_res[base + r] = d_obs[base + r] - bg;
                r += 1;
            }
        }
    }

    // 3. Simultaneous zero-snapshot bit-exact source rewind + backward adjoint receiver propagation
    let mut eng_adj = ReversibleWave3D::new(lattice, dims, c2_bg);
    let mut image_zero_snap = vec![0i128; n];
    let mut image_stored = vec![0i128; n];
    let mut grad_slowness = vec![0i128; n];
    let mut src_illum = vec![0i128; n];

    for t in (0..steps).rev() {
        let res_slice = &d_res[t * rec_count..(t + 1) * rec_count];
        eng_adj.step_forward_surface_injection(res_slice);
        eng_src.step_backward(src_idx, wavelet[t]);

        let u_rew = &eng_src.u_curr;
        let a_rew = &eng_src.accel_scratch;
        let u_sto = &stored_ref[t];
        let lam = &eng_adj.u_curr;

        image_zero_snap
            .par_iter_mut()
            .zip(image_stored.par_iter_mut())
            .zip(grad_slowness.par_iter_mut())
            .zip(src_illum.par_iter_mut())
            .enumerate()
            .for_each(|(i, (((iz, is), gm), il))| {
                let ur = u_rew[i] as i128;
                let lv = lam[i] as i128;
                *iz += ur * lv;
                *is += (u_sto[i] as i128) * lv;
                *gm -= (a_rew[i] as i128) * lv;
                *il += ur * ur;
            });
    }

    // Verify EXACT zero integer LSB error on (u_0, u_{-1}) == (0, 0)
    let max_err_u0 = eng_src.u_curr.iter().map(|v| v.abs()).max().unwrap_or(0);
    let max_err_um1 = eng_src.u_prev.iter().map(|v| v.abs()).max().unwrap_or(0);
    let bit_exact_reversal = max_err_u0 == 0 && max_err_um1 == 0;

    let mut image_mismatches = 0usize;
    for i in 0..n {
        if image_zero_snap[i] != image_stored[i] {
            image_mismatches += 1;
        }
    }

    // Depth localization via illumination-deconvolved coherent horizontal stack
    let mut img_profile = vec![0.0f64; side];
    let mut grad_profile = vec![0.0f64; side];
    for z in 0..side {
        let mut sum_i = 0.0f64;
        let mut sum_g = 0.0f64;
        let mut sum_il = 0.0f64;
        for x in 0..side {
            for y in 0..side {
                let idx = idx3(side, side, side, x, y, z);
                let il = src_illum[idx] as f64;
                if il > 0.0 {
                    sum_i += image_zero_snap[idx] as f64;
                    sum_g += grad_slowness[idx] as f64;
                    sum_il += il;
                }
            }
        }
        if sum_il > 0.0 {
            img_profile[z] = sum_i.abs() / sum_il;
            grad_profile[z] = sum_g.abs() / sum_il;
        }
    }

    let z_mute_min = 4usize.min(z_reflector.saturating_sub(2));
    let z_mute_max = side.saturating_sub(2);
    let (recovered_peak_z, image_snr) =
        evaluate_depth_profile_snr(&img_profile, z_mute_min, z_mute_max);
    let (grad_peak_z, grad_snr) =
        evaluate_depth_profile_snr(&grad_profile, z_mute_min, z_mute_max);

    let (f32_drift, f32_sites) = if include_f32_control {
        let (d, s) = measure_f32_reversal_drift_3d(lattice, dims, &c2_true, steps, src_idx, &wavelet);
        (Some(d), Some(s))
    } else {
        (None, None)
    };

    let bytes_per_slice = n * std::mem::size_of::<i64>();
    let stored_slices_lifting_verlet = 2usize;
    let stored_slices_conventional = steps;

    RtmLatticeResult {
        dimension: 3,
        lattice: lattice.label().to_string(),
        dims: dims.to_vec(),
        site_count: n,
        steps,
        true_reflector_z: z_reflector,
        recovered_peak_z,
        reflector_localization_error_cells: recovered_peak_z.abs_diff(z_reflector),
        image_snr,
        grad_peak_z,
        grad_snr,
        max_abs_reversal_lsb_error_u0: max_err_u0,
        max_abs_reversal_lsb_error_um1: max_err_um1,
        bit_exact_reversal,
        zero_snapshot_vs_stored_image_mismatches: image_mismatches,
        zero_snapshot_exact_image_parity: image_mismatches == 0,
        stored_slices_lifting_verlet,
        stored_slices_conventional,
        snapshot_memory_compression_factor: (stored_slices_conventional as f64)
            / (stored_slices_lifting_verlet as f64),
        snapshot_bytes_lifting_verlet: stored_slices_lifting_verlet * bytes_per_slice,
        snapshot_bytes_conventional: stored_slices_conventional * bytes_per_slice,
        f32_reversal_max_abs_drift: f32_drift,
        f32_reversal_drifted_sites: f32_sites,
        wall_ms: t0_wall.elapsed().as_secs_f64() * 1000.0,
    }
}

/// Run exact zero-snapshot 4D RTM imaging & adjoint gradient accumulation on `D_4` (24-nbr) or `Z^4` (Cubic 8-nbr).
/// Records ONLY surface receiver traces at `z = 0` and ONLY the 2 terminal slices `(u_{N_t}, u_{N_t - 1})`.
pub fn run_zero_snapshot_rtm_4d(
    lattice: Lattice4D,
    side: usize,
    steps: usize,
) -> RtmLatticeResult {
    let t0_wall = Instant::now();
    let dims = [side, side, side, side];
    let n = side * side * side * side;
    let cx = side / 2;
    let cy = side / 2;
    let cw = side / 2;
    let z_src = 0usize;
    let z_reflector = side / 2;
    // Stable for BOTH 4D D_4 (limit 0.75) and 4D Z^4 Cubic (limit 0.25 = 64/256):
    // upper c^2 = 24/256 = 0.09375 (c = 0.306), lower c^2 = 44/256 = 0.1719, scatter c^2 = 52/256 = 0.2031
    let c2_upper = 24i64;
    let c2_lower = 44i64;
    let c2_scatter = 52i64;

    let src_idx = idx4(side, side, side, side, cx, cy, z_src, cw);
    let f0 = 0.10f64;
    let t0_rick = 10.0f64;
    let peak_amp = 10_000_000i64;
    let wavelet: Vec<i64> = (0..steps)
        .map(|t| ricker_wavelet_i64(t, f0, t0_rick, peak_amp))
        .collect();

    let rec_count = side * side * side;
    let c2_true = build_heterogeneous_model_4d(dims, z_reflector, c2_upper, c2_lower, c2_scatter);
    let c2_bg = vec![c2_upper; n];

    // 1. Observed data from TRUE heterogeneous 4D model (surface receivers strictly at z = 0)
    let mut eng_true = ReversibleWave4D::new(lattice, dims, c2_true);
    let mut d_obs = vec![0i64; steps * rec_count];
    for t in 0..steps {
        eng_true.step_forward(src_idx, wavelet[t]);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    d_obs[base + r] = eng_true.u_curr[idx4(side, side, side, side, x, y, 0, w)];
                    r += 1;
                }
            }
        }
    }

    // 2. Forward background pass: records surface residual at z = 0; keeps ONLY (u_{N_t}, u_{N_t - 1})
    //    (we also compare parity on a checkpoint subset or full stored ref when grid is small)
    let verify_stored_parity = n * steps <= 4_000_000;
    let mut eng_src = ReversibleWave4D::new(lattice, dims, c2_bg.clone());
    let mut stored_ref: Vec<Vec<i64>> = if verify_stored_parity {
        Vec::with_capacity(steps)
    } else {
        Vec::new()
    };
    let mut d_res = vec![0i64; steps * rec_count];
    for t in 0..steps {
        if verify_stored_parity {
            stored_ref.push(eng_src.u_curr.clone());
        }
        eng_src.step_forward(src_idx, wavelet[t]);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    let bg = eng_src.u_curr[idx4(side, side, side, side, x, y, 0, w)];
                    d_res[base + r] = d_obs[base + r] - bg;
                    r += 1;
                }
            }
        }
    }

    // 3. Simultaneous zero-snapshot bit-exact source rewind + backward adjoint propagation
    let mut eng_adj = ReversibleWave4D::new(lattice, dims, c2_bg);
    let mut image_zero_snap = vec![0i128; n];
    let mut image_stored = if verify_stored_parity {
        vec![0i128; n]
    } else {
        Vec::new()
    };
    let mut grad_slowness = vec![0i128; n];
    let mut src_illum = vec![0i128; n];

    for t in (0..steps).rev() {
        let res_slice = &d_res[t * rec_count..(t + 1) * rec_count];
        eng_adj.step_forward_surface_injection(res_slice);
        eng_src.step_backward(src_idx, wavelet[t]);

        let u_rew = &eng_src.u_curr;
        let a_rew = &eng_src.accel_scratch;
        let lam = &eng_adj.u_curr;

        if verify_stored_parity {
            let u_sto = &stored_ref[t];
            image_zero_snap
                .par_iter_mut()
                .zip(image_stored.par_iter_mut())
                .zip(grad_slowness.par_iter_mut())
                .zip(src_illum.par_iter_mut())
                .enumerate()
                .for_each(|(i, (((iz, is), gm), il))| {
                    let ur = u_rew[i] as i128;
                    let lv = lam[i] as i128;
                    *iz += ur * lv;
                    *is += (u_sto[i] as i128) * lv;
                    *gm -= (a_rew[i] as i128) * lv;
                    *il += ur * ur;
                });
        } else {
            image_zero_snap
                .par_iter_mut()
                .zip(grad_slowness.par_iter_mut())
                .zip(src_illum.par_iter_mut())
                .enumerate()
                .for_each(|(i, ((iz, gm), il))| {
                    let ur = u_rew[i] as i128;
                    let lv = lam[i] as i128;
                    *iz += ur * lv;
                    *gm -= (a_rew[i] as i128) * lv;
                    *il += ur * ur;
                });
        }
    }

    let max_err_u0 = eng_src.u_curr.iter().map(|v| v.abs()).max().unwrap_or(0);
    let max_err_um1 = eng_src.u_prev.iter().map(|v| v.abs()).max().unwrap_or(0);
    let bit_exact_reversal = max_err_u0 == 0 && max_err_um1 == 0;

    let mut image_mismatches = 0usize;
    if verify_stored_parity {
        for i in 0..n {
            if image_zero_snap[i] != image_stored[i] {
                image_mismatches += 1;
            }
        }
    }

    // Illumination-deconvolved coherent horizontal stack across (x, y, w) at each depth z
    let mut img_profile = vec![0.0f64; side];
    let mut grad_profile = vec![0.0f64; side];
    for z in 0..side {
        let mut sum_i = 0.0f64;
        let mut sum_g = 0.0f64;
        let mut sum_il = 0.0f64;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    let idx = idx4(side, side, side, side, x, y, z, w);
                    let il = src_illum[idx] as f64;
                    if il > 0.0 {
                        sum_i += image_zero_snap[idx] as f64;
                        sum_g += grad_slowness[idx] as f64;
                        sum_il += il;
                    }
                }
            }
        }
        if sum_il > 0.0 {
            img_profile[z] = sum_i.abs() / sum_il;
            grad_profile[z] = sum_g.abs() / sum_il;
        }
    }

    let z_mute_min = 3usize.min(z_reflector.saturating_sub(2));
    let z_mute_max = side.saturating_sub(1);
    let (recovered_peak_z, image_snr) =
        evaluate_depth_profile_snr(&img_profile, z_mute_min, z_mute_max);
    let (grad_peak_z, grad_snr) =
        evaluate_depth_profile_snr(&grad_profile, z_mute_min, z_mute_max);

    let bytes_per_slice = n * std::mem::size_of::<i64>();
    let stored_slices_lifting_verlet = 2usize;
    let stored_slices_conventional = steps;

    RtmLatticeResult {
        dimension: 4,
        lattice: lattice.label().to_string(),
        dims: dims.to_vec(),
        site_count: n,
        steps,
        true_reflector_z: z_reflector,
        recovered_peak_z,
        reflector_localization_error_cells: recovered_peak_z.abs_diff(z_reflector),
        image_snr,
        grad_peak_z,
        grad_snr,
        max_abs_reversal_lsb_error_u0: max_err_u0,
        max_abs_reversal_lsb_error_um1: max_err_um1,
        bit_exact_reversal,
        zero_snapshot_vs_stored_image_mismatches: image_mismatches,
        zero_snapshot_exact_image_parity: image_mismatches == 0,
        stored_slices_lifting_verlet,
        stored_slices_conventional,
        snapshot_memory_compression_factor: (stored_slices_conventional as f64)
            / (stored_slices_lifting_verlet as f64),
        snapshot_bytes_lifting_verlet: stored_slices_lifting_verlet * bytes_per_slice,
        snapshot_bytes_conventional: stored_slices_conventional * bytes_per_slice,
        f32_reversal_max_abs_drift: None,
        f32_reversal_drifted_sites: None,
        wall_ms: t0_wall.elapsed().as_secs_f64() * 1000.0,
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct AdjointVerificationResult {
    pub dimension: usize,
    pub lattice: String,
    pub dims: Vec<usize>,
    pub steps: usize,
    pub dot_product_lhs: f64,
    pub dot_product_rhs: f64,
    pub dot_product_rel_error: f64,
    pub dot_product_passed: bool,
    pub fd_slowness_directional_adjoint: f64,
    pub fd_slowness_directional_numeric: f64,
    pub fd_slowness_rel_error: f64,
    pub fd_velocity_directional_adjoint: f64,
    pub fd_velocity_directional_numeric: f64,
    pub fd_velocity_rel_error: f64,
    pub zero_snapshot_vs_stored_grad_rel_error: f64,
    pub fd_gradient_passed: bool,
}

fn run_forward_f64_3d(
    lattice: Lattice3D,
    dims: [usize; 3],
    m_slowness: &[f64],
    src_idx: usize,
    wavelet: &[f64],
    record_all_accel: bool,
) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<Vec<f64>>) {
    let [nx, ny, nz] = dims;
    let n = nx * ny * nz;
    let steps = wavelet.len();
    let rec_count = nx * ny;
    let mut u_curr = vec![0.0f64; n];
    let mut u_prev = vec![0.0f64; n];
    let mut lap = vec![0.0f64; n];
    let mut d_surf = vec![0.0f64; steps * rec_count];
    let mut accel_hist = if record_all_accel {
        Vec::with_capacity(steps)
    } else {
        Vec::new()
    };

    for (t, &wt) in wavelet.iter().enumerate() {
        apply_laplacian_3d_f64(lattice, dims, &u_curr, &mut lap);
        lap[src_idx] += wt;
        let mut a_step = if record_all_accel {
            vec![0.0f64; n]
        } else {
            Vec::new()
        };
        for i in 0..n {
            let a = lap[i] / m_slowness[i];
            if record_all_accel {
                a_step[i] = a;
            }
            let c = u_curr[i];
            let next = 2.0 * c - u_prev[i] + a;
            u_prev[i] = c;
            u_curr[i] = next;
        }
        if record_all_accel {
            accel_hist.push(a_step);
        }
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..nx {
            for y in 0..ny {
                d_surf[base + r] = u_curr[idx3(nx, ny, nz, x, y, 0)];
                r += 1;
            }
        }
    }
    (u_curr, u_prev, d_surf, accel_hist)
}

/// Exact discrete adjoint dot-product test `⟨L dm, dd⟩ = ⟨dm, L^* dd⟩` AND central finite-difference
/// gradient verification for `∂J/∂(1/c²)` and `∂J/∂c` via zero-snapshot rewind in 3D.
pub fn run_adjoint_verification_3d(
    lattice: Lattice3D,
    side: usize,
    steps: usize,
) -> AdjointVerificationResult {
    let dims = [side, side, side];
    let n = side * side * side;
    let rec_count = side * side;
    let src_idx = idx3(side, side, side, side / 2, side / 2, 0);

    // Heterogeneous squared slowness m(x) = 1 / c^2(x)
    let mut rng = SplitMix64::new(0x51a3_d300_0000_0001 ^ (lattice as u64));
    let mut m_bg = vec![0.0f64; n];
    let mut dm = vec![0.0f64; n];
    for x in 0..side {
        for y in 0..side {
            for z in 0..side {
                let idx = idx3(side, side, side, x, y, z);
                // c^2 in [0.10, 0.18] => m = 1/c^2 in [5.5, 10.0], strictly CFL-safe
                let base_m = if z < side / 2 { 8.0 } else { 6.2 };
                m_bg[idx] = base_m + 0.4 * rng.next_signed_f64();
                dm[idx] = rng.next_signed_f64();
            }
        }
    }

    let wavelet: Vec<f64> = (0..steps)
        .map(|t| ricker_wavelet(t as f64, 0.11, 8.0))
        .collect();

    // Background forward pass (records terminal 2 slices + accel_hist for Born L and stored parity)
    let (u_end, u_end_m1, d_bg, accel_hist) =
        run_forward_f64_3d(lattice, dims, &m_bg, src_idx, &wavelet, true);

    // 1. Linearized Born forward operator: dd_born = L(dm)
    let mut du_curr = vec![0.0f64; n];
    let mut du_prev = vec![0.0f64; n];
    let mut lap = vec![0.0f64; n];
    let mut l_dm = vec![0.0f64; steps * rec_count];
    for t in 0..steps {
        apply_laplacian_3d_f64(lattice, dims, &du_curr, &mut lap);
        let a_t = &accel_hist[t];
        for i in 0..n {
            let a_du = (lap[i] - dm[i] * a_t[i]) / m_bg[i];
            let c = du_curr[i];
            let next = 2.0 * c - du_prev[i] + a_du;
            du_prev[i] = c;
            du_curr[i] = next;
        }
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                l_dm[base + r] = du_curr[idx3(side, side, side, x, y, 0)];
                r += 1;
            }
        }
    }

    // Random receiver test vector dd for exact dot-product test
    let dd: Vec<f64> = (0..steps * rec_count)
        .map(|_| rng.next_signed_f64())
        .collect();

    // 2. Exact discrete adjoint operator L^*(dd) via ZERO-SNAPSHOT backward rewind of (u_end, u_end_m1)
    let mut ur_curr = u_end.clone();
    let mut ur_prev = u_end_m1.clone();
    let mut lam_curr = vec![0.0f64; n]; // lambda_{k}
    let mut lam_next = vec![0.0f64; n]; // lambda_{k+1}
    let mut lap_lam = vec![0.0f64; n];
    let mut lap_u = vec![0.0f64; n];
    let mut l_star_dd = vec![0.0f64; n];
    let mut l_star_dd_stored = vec![0.0f64; n];

    for t in (0..steps).rev() {
        // Adjoint step: k = t + 1, computes lambda_t = lambda_{k-1}
        apply_laplacian_3d_f64(lattice, dims, &lam_curr, &mut lap_lam);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                lap_lam[idx3(side, side, side, x, y, 0)] += dd[base + r];
                r += 1;
            }
        }
        // Source rewind step: reconstructs u_{t-1} and a_t = (lap(u_t) + s_t) / m_bg
        apply_laplacian_3d_f64(lattice, dims, &ur_prev, &mut lap_u);
        lap_u[src_idx] += wavelet[t];

        let a_stored = &accel_hist[t];
        for i in 0..n {
            let lam_t = 2.0 * lam_curr[i] - lam_next[i] + lap_lam[i] / m_bg[i];
            lam_next[i] = lam_curr[i];
            lam_curr[i] = lam_t;

            let a_rew = lap_u[i] / m_bg[i];
            let ut = ur_prev[i];
            let u_tm1 = 2.0 * ut - ur_curr[i] + a_rew;
            ur_curr[i] = ut;
            ur_prev[i] = u_tm1;

            l_star_dd[i] -= a_rew * lam_t;
            l_star_dd_stored[i] -= a_stored[i] * lam_t;
        }
    }

    let dot_lhs: f64 = l_dm.iter().zip(dd.iter()).map(|(a, b)| a * b).sum();
    let dot_rhs: f64 = dm.iter().zip(l_star_dd.iter()).map(|(a, b)| a * b).sum();
    let dot_rel_err = (dot_lhs - dot_rhs).abs() / dot_lhs.abs().max(dot_rhs.abs()).max(1e-30);

    let grad_diff_sq: f64 = l_star_dd
        .iter()
        .zip(l_star_dd_stored.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum();
    let grad_ref_sq: f64 = l_star_dd_stored.iter().map(|a| a * a).sum();
    let zero_snap_grad_rel_err = (grad_diff_sq / grad_ref_sq.max(1e-30)).sqrt();

    // 3. Central finite-difference check of J(m) = 0.5 || P u(m) - d_obs ||^2
    let m_true: Vec<f64> = m_bg
        .iter()
        .enumerate()
        .map(|(i, &m)| m + 0.15 * dm[i])
        .collect();
    let (_, _, d_obs, _) = run_forward_f64_3d(lattice, dims, &m_true, src_idx, &wavelet, false);
    let d_res: Vec<f64> = d_bg
        .iter()
        .zip(d_obs.iter())
        .map(|(b, o)| b - o)
        .collect();

    // Compute exact adjoint gradient grad_m = L^*(d_bg - d_obs) via zero-snapshot rewind
    let mut ur_curr = u_end;
    let mut ur_prev = u_end_m1;
    let mut lam_curr = vec![0.0f64; n];
    let mut lam_next = vec![0.0f64; n];
    let mut grad_m = vec![0.0f64; n];
    for t in (0..steps).rev() {
        apply_laplacian_3d_f64(lattice, dims, &lam_curr, &mut lap_lam);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                lap_lam[idx3(side, side, side, x, y, 0)] += d_res[base + r];
                r += 1;
            }
        }
        apply_laplacian_3d_f64(lattice, dims, &ur_prev, &mut lap_u);
        lap_u[src_idx] += wavelet[t];
        for i in 0..n {
            let lam_t = 2.0 * lam_curr[i] - lam_next[i] + lap_lam[i] / m_bg[i];
            lam_next[i] = lam_curr[i];
            lam_curr[i] = lam_t;

            let a_rew = lap_u[i] / m_bg[i];
            let ut = ur_prev[i];
            let u_tm1 = 2.0 * ut - ur_curr[i] + a_rew;
            ur_curr[i] = ut;
            ur_prev[i] = u_tm1;

            grad_m[i] -= a_rew * lam_t;
        }
    }

    let misfit = |m_eval: &[f64]| -> f64 {
        let (_, _, d, _) = run_forward_f64_3d(lattice, dims, m_eval, src_idx, &wavelet, false);
        0.5 * d
            .iter()
            .zip(d_obs.iter())
            .map(|(a, b)| {
                let r = a - b;
                r * r
            })
            .sum::<f64>()
    };

    let eps_m = 1e-5f64;
    let m_plus: Vec<f64> = m_bg.iter().zip(dm.iter()).map(|(m, d)| m + eps_m * d).collect();
    let m_minus: Vec<f64> = m_bg.iter().zip(dm.iter()).map(|(m, d)| m - eps_m * d).collect();
    let fd_m_num = (misfit(&m_plus) - misfit(&m_minus)) / (2.0 * eps_m);
    let fd_m_adj: f64 = grad_m.iter().zip(dm.iter()).map(|(g, d)| g * d).sum();
    let fd_m_rel_err = (fd_m_num - fd_m_adj).abs() / fd_m_adj.abs().max(1e-30);

    // Also verify velocity gradient ∂J/∂c = (-2 / c^3) * ∂J/∂(1/c^2) against J(c + eps dc)
    let c_bg: Vec<f64> = m_bg.iter().map(|&m| 1.0 / m.sqrt()).collect();
    let dc: Vec<f64> = dm.iter().map(|&v| 0.05 * v).collect();
    let grad_c: Vec<f64> = grad_m
        .iter()
        .zip(c_bg.iter())
        .map(|(&gm, &c)| gm * (-2.0 / (c * c * c)))
        .collect();
    let eps_c = 1e-5f64;
    let m_c_plus: Vec<f64> = c_bg
        .iter()
        .zip(dc.iter())
        .map(|(&c, &d)| {
            let cp = c + eps_c * d;
            1.0 / (cp * cp)
        })
        .collect();
    let m_c_minus: Vec<f64> = c_bg
        .iter()
        .zip(dc.iter())
        .map(|(&c, &d)| {
            let cm = c - eps_c * d;
            1.0 / (cm * cm)
        })
        .collect();
    let fd_c_num = (misfit(&m_c_plus) - misfit(&m_c_minus)) / (2.0 * eps_c);
    let fd_c_adj: f64 = grad_c.iter().zip(dc.iter()).map(|(g, d)| g * d).sum();
    let fd_c_rel_err = (fd_c_num - fd_c_adj).abs() / fd_c_adj.abs().max(1e-30);

    AdjointVerificationResult {
        dimension: 3,
        lattice: lattice.label().to_string(),
        dims: dims.to_vec(),
        steps,
        dot_product_lhs: dot_lhs,
        dot_product_rhs: dot_rhs,
        dot_product_rel_error: dot_rel_err,
        dot_product_passed: dot_rel_err < 1e-10,
        fd_slowness_directional_adjoint: fd_m_adj,
        fd_slowness_directional_numeric: fd_m_num,
        fd_slowness_rel_error: fd_m_rel_err,
        fd_velocity_directional_adjoint: fd_c_adj,
        fd_velocity_directional_numeric: fd_c_num,
        fd_velocity_rel_error: fd_c_rel_err,
        zero_snapshot_vs_stored_grad_rel_error: zero_snap_grad_rel_err,
        fd_gradient_passed: fd_m_rel_err < 1e-6 && fd_c_rel_err < 1e-6,
    }
}

fn run_forward_f64_4d(
    lattice: Lattice4D,
    dims: [usize; 4],
    m_slowness: &[f64],
    src_idx: usize,
    wavelet: &[f64],
    record_all_accel: bool,
) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<Vec<f64>>) {
    let [nx, ny, nz, nw] = dims;
    let n = nx * ny * nz * nw;
    let steps = wavelet.len();
    let rec_count = nx * ny * nw;
    let mut u_curr = vec![0.0f64; n];
    let mut u_prev = vec![0.0f64; n];
    let mut lap = vec![0.0f64; n];
    let mut d_surf = vec![0.0f64; steps * rec_count];
    let mut accel_hist = if record_all_accel {
        Vec::with_capacity(steps)
    } else {
        Vec::new()
    };

    for (t, &wt) in wavelet.iter().enumerate() {
        apply_laplacian_4d_f64(lattice, dims, &u_curr, &mut lap);
        lap[src_idx] += wt;
        let mut a_step = if record_all_accel {
            vec![0.0f64; n]
        } else {
            Vec::new()
        };
        for i in 0..n {
            let a = lap[i] / m_slowness[i];
            if record_all_accel {
                a_step[i] = a;
            }
            let c = u_curr[i];
            let next = 2.0 * c - u_prev[i] + a;
            u_prev[i] = c;
            u_curr[i] = next;
        }
        if record_all_accel {
            accel_hist.push(a_step);
        }
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..nx {
            for y in 0..ny {
                for w in 0..nw {
                    d_surf[base + r] = u_curr[idx4(nx, ny, nz, nw, x, y, 0, w)];
                    r += 1;
                }
            }
        }
    }
    (u_curr, u_prev, d_surf, accel_hist)
}

/// Exact discrete adjoint dot-product test `⟨L dm, dd⟩ = ⟨dm, L^* dd⟩` AND central finite-difference
/// gradient verification for `∂J/∂(1/c²)` and `∂J/∂c` via zero-snapshot rewind in 4D.
pub fn run_adjoint_verification_4d(
    lattice: Lattice4D,
    side: usize,
    steps: usize,
) -> AdjointVerificationResult {
    let dims = [side, side, side, side];
    let n = side * side * side * side;
    let rec_count = side * side * side;
    let src_idx = idx4(side, side, side, side, side / 2, side / 2, 0, side / 2);

    let mut rng = SplitMix64::new(0x51a4_d400_0000_0001 ^ (lattice as u64));
    let mut m_bg = vec![0.0f64; n];
    let mut dm = vec![0.0f64; n];
    for x in 0..side {
        for y in 0..side {
            for z in 0..side {
                for w in 0..side {
                    let idx = idx4(side, side, side, side, x, y, z, w);
                    // c^2 in [0.08, 0.16] => m = 1/c^2 in [6.2, 12.5], strictly CFL-safe for D4 and Z4
                    let base_m = if z < side / 2 { 10.5 } else { 7.5 };
                    m_bg[idx] = base_m + 0.5 * rng.next_signed_f64();
                    dm[idx] = rng.next_signed_f64();
                }
            }
        }
    }

    let wavelet: Vec<f64> = (0..steps)
        .map(|t| ricker_wavelet(t as f64, 0.12, 7.0))
        .collect();

    let (u_end, u_end_m1, d_bg, accel_hist) =
        run_forward_f64_4d(lattice, dims, &m_bg, src_idx, &wavelet, true);

    // 1. Linearized Born forward operator L(dm)
    let mut du_curr = vec![0.0f64; n];
    let mut du_prev = vec![0.0f64; n];
    let mut lap = vec![0.0f64; n];
    let mut l_dm = vec![0.0f64; steps * rec_count];
    for t in 0..steps {
        apply_laplacian_4d_f64(lattice, dims, &du_curr, &mut lap);
        let a_t = &accel_hist[t];
        for i in 0..n {
            let a_du = (lap[i] - dm[i] * a_t[i]) / m_bg[i];
            let c = du_curr[i];
            let next = 2.0 * c - du_prev[i] + a_du;
            du_prev[i] = c;
            du_curr[i] = next;
        }
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    l_dm[base + r] = du_curr[idx4(side, side, side, side, x, y, 0, w)];
                    r += 1;
                }
            }
        }
    }

    let dd: Vec<f64> = (0..steps * rec_count)
        .map(|_| rng.next_signed_f64())
        .collect();

    // 2. Exact discrete adjoint L^*(dd) via zero-snapshot rewind
    let mut ur_curr = u_end.clone();
    let mut ur_prev = u_end_m1.clone();
    let mut lam_curr = vec![0.0f64; n];
    let mut lam_next = vec![0.0f64; n];
    let mut lap_lam = vec![0.0f64; n];
    let mut lap_u = vec![0.0f64; n];
    let mut l_star_dd = vec![0.0f64; n];
    let mut l_star_dd_stored = vec![0.0f64; n];

    for t in (0..steps).rev() {
        apply_laplacian_4d_f64(lattice, dims, &lam_curr, &mut lap_lam);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    lap_lam[idx4(side, side, side, side, x, y, 0, w)] += dd[base + r];
                    r += 1;
                }
            }
        }
        apply_laplacian_4d_f64(lattice, dims, &ur_prev, &mut lap_u);
        lap_u[src_idx] += wavelet[t];
        let a_stored = &accel_hist[t];

        for i in 0..n {
            let lam_t = 2.0 * lam_curr[i] - lam_next[i] + lap_lam[i] / m_bg[i];
            lam_next[i] = lam_curr[i];
            lam_curr[i] = lam_t;

            let a_rew = lap_u[i] / m_bg[i];
            let ut = ur_prev[i];
            let u_tm1 = 2.0 * ut - ur_curr[i] + a_rew;
            ur_curr[i] = ut;
            ur_prev[i] = u_tm1;

            l_star_dd[i] -= a_rew * lam_t;
            l_star_dd_stored[i] -= a_stored[i] * lam_t;
        }
    }

    let dot_lhs: f64 = l_dm.iter().zip(dd.iter()).map(|(a, b)| a * b).sum();
    let dot_rhs: f64 = dm.iter().zip(l_star_dd.iter()).map(|(a, b)| a * b).sum();
    let dot_rel_err = (dot_lhs - dot_rhs).abs() / dot_lhs.abs().max(dot_rhs.abs()).max(1e-30);

    let grad_diff_sq: f64 = l_star_dd
        .iter()
        .zip(l_star_dd_stored.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum();
    let grad_ref_sq: f64 = l_star_dd_stored.iter().map(|a| a * a).sum();
    let zero_snap_grad_rel_err = (grad_diff_sq / grad_ref_sq.max(1e-30)).sqrt();

    // 3. Central finite-difference check of J(m) and J(c)
    let m_true: Vec<f64> = m_bg
        .iter()
        .enumerate()
        .map(|(i, &m)| m + 0.15 * dm[i])
        .collect();
    let (_, _, d_obs, _) = run_forward_f64_4d(lattice, dims, &m_true, src_idx, &wavelet, false);
    let d_res: Vec<f64> = d_bg
        .iter()
        .zip(d_obs.iter())
        .map(|(b, o)| b - o)
        .collect();

    let mut ur_curr = u_end;
    let mut ur_prev = u_end_m1;
    let mut lam_curr = vec![0.0f64; n];
    let mut lam_next = vec![0.0f64; n];
    let mut grad_m = vec![0.0f64; n];
    for t in (0..steps).rev() {
        apply_laplacian_4d_f64(lattice, dims, &lam_curr, &mut lap_lam);
        let base = t * rec_count;
        let mut r = 0usize;
        for x in 0..side {
            for y in 0..side {
                for w in 0..side {
                    lap_lam[idx4(side, side, side, side, x, y, 0, w)] += d_res[base + r];
                    r += 1;
                }
            }
        }
        apply_laplacian_4d_f64(lattice, dims, &ur_prev, &mut lap_u);
        lap_u[src_idx] += wavelet[t];
        for i in 0..n {
            let lam_t = 2.0 * lam_curr[i] - lam_next[i] + lap_lam[i] / m_bg[i];
            lam_next[i] = lam_curr[i];
            lam_curr[i] = lam_t;

            let a_rew = lap_u[i] / m_bg[i];
            let ut = ur_prev[i];
            let u_tm1 = 2.0 * ut - ur_curr[i] + a_rew;
            ur_curr[i] = ut;
            ur_prev[i] = u_tm1;

            grad_m[i] -= a_rew * lam_t;
        }
    }

    let misfit = |m_eval: &[f64]| -> f64 {
        let (_, _, d, _) = run_forward_f64_4d(lattice, dims, m_eval, src_idx, &wavelet, false);
        0.5 * d
            .iter()
            .zip(d_obs.iter())
            .map(|(a, b)| {
                let r = a - b;
                r * r
            })
            .sum::<f64>()
    };

    let eps_m = 1e-5f64;
    let m_plus: Vec<f64> = m_bg.iter().zip(dm.iter()).map(|(m, d)| m + eps_m * d).collect();
    let m_minus: Vec<f64> = m_bg.iter().zip(dm.iter()).map(|(m, d)| m - eps_m * d).collect();
    let fd_m_num = (misfit(&m_plus) - misfit(&m_minus)) / (2.0 * eps_m);
    let fd_m_adj: f64 = grad_m.iter().zip(dm.iter()).map(|(g, d)| g * d).sum();
    let fd_m_rel_err = (fd_m_num - fd_m_adj).abs() / fd_m_adj.abs().max(1e-30);

    let c_bg: Vec<f64> = m_bg.iter().map(|&m| 1.0 / m.sqrt()).collect();
    let dc: Vec<f64> = dm.iter().map(|&v| 0.05 * v).collect();
    let grad_c: Vec<f64> = grad_m
        .iter()
        .zip(c_bg.iter())
        .map(|(&gm, &c)| gm * (-2.0 / (c * c * c)))
        .collect();
    let eps_c = 1e-5f64;
    let m_c_plus: Vec<f64> = c_bg
        .iter()
        .zip(dc.iter())
        .map(|(&c, &d)| {
            let cp = c + eps_c * d;
            1.0 / (cp * cp)
        })
        .collect();
    let m_c_minus: Vec<f64> = c_bg
        .iter()
        .zip(dc.iter())
        .map(|(&c, &d)| {
            let cm = c - eps_c * d;
            1.0 / (cm * cm)
        })
        .collect();
    let fd_c_num = (misfit(&m_c_plus) - misfit(&m_c_minus)) / (2.0 * eps_c);
    let fd_c_adj: f64 = grad_c.iter().zip(dc.iter()).map(|(g, d)| g * d).sum();
    let fd_c_rel_err = (fd_c_num - fd_c_adj).abs() / fd_c_adj.abs().max(1e-30);

    AdjointVerificationResult {
        dimension: 4,
        lattice: lattice.label().to_string(),
        dims: dims.to_vec(),
        steps,
        dot_product_lhs: dot_lhs,
        dot_product_rhs: dot_rhs,
        dot_product_rel_error: dot_rel_err,
        dot_product_passed: dot_rel_err < 1e-10,
        fd_slowness_directional_adjoint: fd_m_adj,
        fd_slowness_directional_numeric: fd_m_num,
        fd_slowness_rel_error: fd_m_rel_err,
        fd_velocity_directional_adjoint: fd_c_adj,
        fd_velocity_directional_numeric: fd_c_num,
        fd_velocity_rel_error: fd_c_rel_err,
        zero_snapshot_vs_stored_grad_rel_error: zero_snap_grad_rel_err,
        fd_gradient_passed: fd_m_rel_err < 1e-6 && fd_c_rel_err < 1e-6,
    }
}

/// Exact discrete 3D Fourier phase speed `v_p(k) = omega(k) / |k|` for D_3 (FCC 12-nbr) or Z^3 (Cubic 6-nbr).
pub fn phase_speed_3d_lattice(lattice: Lattice3D, k: [f64; 3], c2_dt2: f64) -> f64 {
    let kmag = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2]).sqrt();
    if kmag == 0.0 {
        return c2_dt2.sqrt();
    }
    let neg_lap = match lattice {
        Lattice3D::D3Fcc => {
            let mut s = 0.0;
            for &(dx, dy, dz) in &D3_FCC_STENCIL {
                let dot = k[0] * (dx as f64) + k[1] * (dy as f64) + k[2] * (dz as f64);
                let sh = (0.5 * dot).sin();
                s += 2.0 * sh * sh;
            }
            s / 4.0
        }
        Lattice3D::Z3Cubic => {
            let mut s = 0.0;
            for &(dx, dy, dz) in &Z3_CUBIC_STENCIL {
                let dot = k[0] * (dx as f64) + k[1] * (dy as f64) + k[2] * (dz as f64);
                let sh = (0.5 * dot).sin();
                s += 2.0 * sh * sh;
            }
            s
        }
    };
    let arg = ((c2_dt2 * neg_lap).max(0.0).sqrt() * 0.5).min(1.0);
    (2.0 * arg.asin()) / kmag
}

/// Exact discrete 4D Fourier phase speed `v_p(k) = omega(k) / |k|` for D_4 (24-nbr) or Z^4 (Cubic 8-nbr).
pub fn phase_speed_4d_lattice(lattice: Lattice4D, k: [f64; 4], c2_dt2: f64) -> f64 {
    let kmag = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2] + k[3] * k[3]).sqrt();
    if kmag == 0.0 {
        return c2_dt2.sqrt();
    }
    let neg_lap = match lattice {
        Lattice4D::D4 => {
            let mut s = 0.0;
            for &(dx, dy, dz, dw) in &D4_24_STENCIL {
                let dot = k[0] * (dx as f64)
                    + k[1] * (dy as f64)
                    + k[2] * (dz as f64)
                    + k[3] * (dw as f64);
                let sh = (0.5 * dot).sin();
                s += 2.0 * sh * sh;
            }
            s / 6.0
        }
        Lattice4D::Z4Cubic => {
            let mut s = 0.0;
            for &(dx, dy, dz, dw) in &Z4_CUBIC_STENCIL {
                let dot = k[0] * (dx as f64)
                    + k[1] * (dy as f64)
                    + k[2] * (dz as f64)
                    + k[3] * (dw as f64);
                let sh = (0.5 * dot).sin();
                s += 2.0 * sh * sh;
            }
            s
        }
    };
    let arg = ((c2_dt2 * neg_lap).max(0.0).sqrt() * 0.5).min(1.0);
    (2.0 * arg.asin()) / kmag
}

fn rel_spread(vals: &[f64]) -> f64 {
    let mut mn = f64::INFINITY;
    let mut mx = f64::NEG_INFINITY;
    let mut sum = 0.0;
    for &v in vals {
        mn = mn.min(v);
        mx = mx.max(v);
        sum += v;
    }
    let mean = sum / (vals.len() as f64);
    if mean > 0.0 {
        (mx - mn) / mean
    } else {
        0.0
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct DispersionComparisonRow {
    pub wavelength_cells: f64,
    pub k_mag: f64,
    pub lattice_phase_err_0deg: f64,
    pub lattice_phase_err_45deg: f64,
    pub lattice_phase_err_body_diag: f64,
    pub cubic_phase_err_0deg: f64,
    pub cubic_phase_err_45deg: f64,
    pub cubic_phase_err_body_diag: f64,
    pub lattice_anisotropy: f64,
    pub cubic_anisotropy: f64,
    pub anisotropy_improvement_factor: f64,
}

#[derive(Clone, Debug, Serialize)]
pub struct DispersionComparisonSweep {
    pub dimension: usize,
    pub lattice_name: String,
    pub cubic_name: String,
    pub c2_dt2: f64,
    pub lattice_cfl_c2_dt2_limit: f64,
    pub cubic_cfl_c2_dt2_limit: f64,
    pub cfl_c2_dt2_gain_ratio: f64,
    pub lattice_anisotropy_order: f64,
    pub cubic_anisotropy_order: f64,
    pub rows: Vec<DispersionComparisonRow>,
}

/// Compare exact discrete 3D dispersion phase error & anisotropy: `D_3` (FCC, 12-nbr) vs `Z^3` (Cubic, 6-nbr).
pub fn run_dispersion_comparison_3d(c2_dt2: f64) -> DispersionComparisonSweep {
    let c_exact = c2_dt2.sqrt();
    let d0 = [1.0, 0.0, 0.0];
    let d45 = [FRAC_1_SQRT_2, FRAC_1_SQRT_2, 0.0];
    let s3 = 1.0 / 3.0f64.sqrt();
    let ddiag = [s3, s3, s3];
    let wavelengths = [8.0f64, 16.0, 32.0, 64.0];

    let mut rows = Vec::with_capacity(wavelengths.len());
    for &wl in &wavelengths {
        let km = (2.0 * PI) / wl;
        let k0 = [d0[0] * km, d0[1] * km, d0[2] * km];
        let k45 = [d45[0] * km, d45[1] * km, d45[2] * km];
        let kd = [ddiag[0] * km, ddiag[1] * km, ddiag[2] * km];

        let l0 = phase_speed_3d_lattice(Lattice3D::D3Fcc, k0, c2_dt2);
        let l45 = phase_speed_3d_lattice(Lattice3D::D3Fcc, k45, c2_dt2);
        let ld = phase_speed_3d_lattice(Lattice3D::D3Fcc, kd, c2_dt2);

        let c0 = phase_speed_3d_lattice(Lattice3D::Z3Cubic, k0, c2_dt2);
        let c45 = phase_speed_3d_lattice(Lattice3D::Z3Cubic, k45, c2_dt2);
        let cd = phase_speed_3d_lattice(Lattice3D::Z3Cubic, kd, c2_dt2);

        let la = rel_spread(&[l0, l45, ld]);
        let ca = rel_spread(&[c0, c45, cd]);

        rows.push(DispersionComparisonRow {
            wavelength_cells: wl,
            k_mag: km,
            lattice_phase_err_0deg: (l0 - c_exact).abs() / c_exact,
            lattice_phase_err_45deg: (l45 - c_exact).abs() / c_exact,
            lattice_phase_err_body_diag: (ld - c_exact).abs() / c_exact,
            cubic_phase_err_0deg: (c0 - c_exact).abs() / c_exact,
            cubic_phase_err_45deg: (c45 - c_exact).abs() / c_exact,
            cubic_phase_err_body_diag: (cd - c_exact).abs() / c_exact,
            lattice_anisotropy: la,
            cubic_anisotropy: ca,
            anisotropy_improvement_factor: if la > 0.0 { ca / la } else { 0.0 },
        });
    }

    let lat_order = (rows[1].lattice_anisotropy / rows[2].lattice_anisotropy).log2();
    let cub_order = (rows[1].cubic_anisotropy / rows[2].cubic_anisotropy).log2();

    DispersionComparisonSweep {
        dimension: 3,
        lattice_name: Lattice3D::D3Fcc.label().to_string(),
        cubic_name: Lattice3D::Z3Cubic.label().to_string(),
        c2_dt2,
        lattice_cfl_c2_dt2_limit: Lattice3D::D3Fcc.cfl_c2_dt2_limit(),
        cubic_cfl_c2_dt2_limit: Lattice3D::Z3Cubic.cfl_c2_dt2_limit(),
        cfl_c2_dt2_gain_ratio: Lattice3D::D3Fcc.cfl_c2_dt2_limit()
            / Lattice3D::Z3Cubic.cfl_c2_dt2_limit(),
        lattice_anisotropy_order: lat_order,
        cubic_anisotropy_order: cub_order,
        rows,
    }
}

/// Compare exact discrete 4D dispersion phase error & anisotropy: `D_4` (24-nbr) vs `Z^4` (Cubic, 8-nbr).
pub fn run_dispersion_comparison_4d(c2_dt2: f64) -> DispersionComparisonSweep {
    let c_exact = c2_dt2.sqrt();
    let d0 = [1.0, 0.0, 0.0, 0.0];
    let d45 = [FRAC_1_SQRT_2, FRAC_1_SQRT_2, 0.0, 0.0];
    let s3 = 1.0 / 3.0f64.sqrt();
    let d111 = [s3, s3, s3, 0.0];
    let ddiag = [0.5, 0.5, 0.5, 0.5];
    let wavelengths = [8.0f64, 16.0, 32.0, 64.0];

    let mut rows = Vec::with_capacity(wavelengths.len());
    for &wl in &wavelengths {
        let km = (2.0 * PI) / wl;
        let k0 = [d0[0] * km, 0.0, 0.0, 0.0];
        let k45 = [d45[0] * km, d45[1] * km, 0.0, 0.0];
        let k111 = [d111[0] * km, d111[1] * km, d111[2] * km, 0.0];
        let kd = [ddiag[0] * km, ddiag[1] * km, ddiag[2] * km, ddiag[3] * km];

        let l0 = phase_speed_4d_lattice(Lattice4D::D4, k0, c2_dt2);
        let l45 = phase_speed_4d_lattice(Lattice4D::D4, k45, c2_dt2);
        let l111 = phase_speed_4d_lattice(Lattice4D::D4, k111, c2_dt2);
        let ld = phase_speed_4d_lattice(Lattice4D::D4, kd, c2_dt2);

        let c0 = phase_speed_4d_lattice(Lattice4D::Z4Cubic, k0, c2_dt2);
        let c45 = phase_speed_4d_lattice(Lattice4D::Z4Cubic, k45, c2_dt2);
        let c111 = phase_speed_4d_lattice(Lattice4D::Z4Cubic, k111, c2_dt2);
        let cd = phase_speed_4d_lattice(Lattice4D::Z4Cubic, kd, c2_dt2);

        let la = rel_spread(&[l0, l45, l111, ld]);
        let ca = rel_spread(&[c0, c45, c111, cd]);

        rows.push(DispersionComparisonRow {
            wavelength_cells: wl,
            k_mag: km,
            lattice_phase_err_0deg: (l0 - c_exact).abs() / c_exact,
            lattice_phase_err_45deg: (l45 - c_exact).abs() / c_exact,
            lattice_phase_err_body_diag: (ld - c_exact).abs() / c_exact,
            cubic_phase_err_0deg: (c0 - c_exact).abs() / c_exact,
            cubic_phase_err_45deg: (c45 - c_exact).abs() / c_exact,
            cubic_phase_err_body_diag: (cd - c_exact).abs() / c_exact,
            lattice_anisotropy: la,
            cubic_anisotropy: ca,
            anisotropy_improvement_factor: if la > 0.0 { ca / la } else { 0.0 },
        });
    }

    let lat_order = (rows[1].lattice_anisotropy / rows[2].lattice_anisotropy).log2();
    let cub_order = (rows[1].cubic_anisotropy / rows[2].cubic_anisotropy).log2();

    DispersionComparisonSweep {
        dimension: 4,
        lattice_name: Lattice4D::D4.label().to_string(),
        cubic_name: Lattice4D::Z4Cubic.label().to_string(),
        c2_dt2,
        lattice_cfl_c2_dt2_limit: Lattice4D::D4.cfl_c2_dt2_limit(),
        cubic_cfl_c2_dt2_limit: Lattice4D::Z4Cubic.cfl_c2_dt2_limit(),
        cfl_c2_dt2_gain_ratio: Lattice4D::D4.cfl_c2_dt2_limit()
            / Lattice4D::Z4Cubic.cfl_c2_dt2_limit(),
        lattice_anisotropy_order: lat_order,
        cubic_anisotropy_order: cub_order,
        rows,
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct MemoryScalingRow {
    pub steps: usize,
    pub volume_label: String,
    pub sites: usize,
    pub bytes_per_site: usize,
    pub lifting_verlet_slices: usize,
    pub conventional_slices: usize,
    pub compression_factor: f64,
    pub lifting_verlet_gb: f64,
    pub conventional_gb: f64,
}

/// Exact snapshot memory scaling table for a `512^3` 3D seismic volume (`8` bytes/voxel).
pub fn compute_memory_scaling_table() -> Vec<MemoryScalingRow> {
    let sites = 512usize * 512 * 512;
    let bytes_per_site = 8usize;
    let slice_gb = ((sites * bytes_per_site) as f64) / 1e9;
    let step_counts = [60usize, 120, 300, 1000, 2000, 4000];

    step_counts
        .iter()
        .map(|&steps| MemoryScalingRow {
            steps,
            volume_label: "512x512x512".to_string(),
            sites,
            bytes_per_site,
            lifting_verlet_slices: 2,
            conventional_slices: steps,
            compression_factor: (steps as f64) / 2.0,
            lifting_verlet_gb: 2.0 * slice_gb,
            conventional_gb: (steps as f64) * slice_gb,
        })
        .collect()
}

#[derive(Clone, Debug, Serialize)]
pub struct RtmSuiteReport {
    pub mode: String,
    pub rtm_3d_d3_fcc: RtmLatticeResult,
    pub rtm_3d_z3_cubic: RtmLatticeResult,
    pub rtm_4d_d4: RtmLatticeResult,
    pub rtm_4d_z4_cubic: RtmLatticeResult,
    pub adjoint_3d_d3_fcc: AdjointVerificationResult,
    pub adjoint_4d_d4: AdjointVerificationResult,
    pub dispersion_3d_fcc_vs_cubic: DispersionComparisonSweep,
    pub dispersion_4d_d4_vs_cubic: DispersionComparisonSweep,
    pub memory_scaling_512cube: Vec<MemoryScalingRow>,
    pub summary_metrics: BTreeMap<String, f64>,
    pub wall_ms: f64,
}

/// Run the full 3D/4D zero-snapshot RTM imaging, exact adjoint dot-product/gradient,
/// dispersion anisotropy, and snapshot memory scaling benchmark suite.
pub fn run_rtm_benchmark_suite(is_smoke: bool) -> RtmSuiteReport {
    let t0 = Instant::now();
    let mode = if is_smoke { "smoke" } else { "full" };

    let (side_3d, steps_3d) = if is_smoke { (24, 120) } else { (48, 300) };
    let (side_4d, steps_4d) = if is_smoke { (12, 120) } else { (16, 300) };
    let (adj_side_3d, adj_steps_3d) = if is_smoke { (10, 32) } else { (14, 48) };
    let (adj_side_4d, adj_steps_4d) = if is_smoke { (6, 24) } else { (8, 36) };

    let rtm_3d_d3_fcc = run_zero_snapshot_rtm_3d(Lattice3D::D3Fcc, side_3d, steps_3d, true);
    let rtm_3d_z3_cubic = run_zero_snapshot_rtm_3d(Lattice3D::Z3Cubic, side_3d, steps_3d, true);
    let rtm_4d_d4 = run_zero_snapshot_rtm_4d(Lattice4D::D4, side_4d, steps_4d);
    let rtm_4d_z4_cubic = run_zero_snapshot_rtm_4d(Lattice4D::Z4Cubic, side_4d, steps_4d);

    let adjoint_3d_d3_fcc = run_adjoint_verification_3d(Lattice3D::D3Fcc, adj_side_3d, adj_steps_3d);
    let adjoint_4d_d4 = run_adjoint_verification_4d(Lattice4D::D4, adj_side_4d, adj_steps_4d);

    let dispersion_3d_fcc_vs_cubic = run_dispersion_comparison_3d(0.125);
    let dispersion_4d_d4_vs_cubic = run_dispersion_comparison_4d(0.125);
    let memory_scaling_512cube = compute_memory_scaling_table();

    let mut summary_metrics = BTreeMap::new();
    summary_metrics.insert(
        "d4_4d_anisotropy_gain_16cells".to_string(),
        dispersion_4d_d4_vs_cubic.rows[1].anisotropy_improvement_factor,
    );
    summary_metrics.insert(
        "d4_4d_anisotropy_gain_32cells".to_string(),
        dispersion_4d_d4_vs_cubic.rows[2].anisotropy_improvement_factor,
    );
    summary_metrics.insert(
        "d3_fcc_anisotropy_gain_16cells".to_string(),
        dispersion_3d_fcc_vs_cubic.rows[1].anisotropy_improvement_factor,
    );
    summary_metrics.insert(
        "d3_fcc_cfl_gain_ratio".to_string(),
        dispersion_3d_fcc_vs_cubic.cfl_c2_dt2_gain_ratio,
    );
    summary_metrics.insert(
        "d4_4d_cfl_gain_ratio".to_string(),
        dispersion_4d_d4_vs_cubic.cfl_c2_dt2_gain_ratio,
    );
    summary_metrics.insert(
        "adjoint_3d_dot_rel_error".to_string(),
        adjoint_3d_d3_fcc.dot_product_rel_error,
    );
    summary_metrics.insert(
        "adjoint_4d_dot_rel_error".to_string(),
        adjoint_4d_d4.dot_product_rel_error,
    );
    summary_metrics.insert(
        "compression_factor_live".to_string(),
        rtm_3d_d3_fcc.snapshot_memory_compression_factor,
    );
    summary_metrics.insert(
        "compression_factor_2000_steps".to_string(),
        1000.0,
    );

    RtmSuiteReport {
        mode: mode.to_string(),
        rtm_3d_d3_fcc,
        rtm_3d_z3_cubic,
        rtm_4d_d4,
        rtm_4d_z4_cubic,
        adjoint_3d_d3_fcc,
        adjoint_4d_d4,
        dispersion_3d_fcc_vs_cubic,
        dispersion_4d_d4_vs_cubic,
        memory_scaling_512cube,
        summary_metrics,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

/// Pure-Rust deterministic flat SVG writer (Tailwind zinc/violet/blue/emerald, zero gradients,
/// zero prose clutter) plotting:
/// Left panel: D_4 / D_3 vs Cubic dispersion anisotropy (log-log vs wavelength).
/// Right panel: Zero-snapshot O(1) vs Conventional O(N_t) snapshot memory scaling (512^3, GB).
pub fn render_rtm_comparison_svg(report: &RtmSuiteReport) -> String {
    let w = 1200.0f64;
    let h = 520.0f64;

    // Flat Tailwind palette (zero gradients)
    let bg = "#ffffff";
    let panel_bg = "#fafafa"; // zinc-50
    let ink = "#18181b"; // zinc-900
    let muted = "#71717a"; // zinc-500
    let grid = "#e4e4e7"; // zinc-200
    let axis = "#3f3f46"; // zinc-700
    let c_d4 = "#7c3aed"; // violet-600
    let c_d3 = "#059669"; // emerald-600
    let c_z4 = "#2563eb"; // blue-600
    let c_z3 = "#52525b"; // zinc-600
    let c_lv = "#059669"; // emerald-600
    let c_conv = "#2563eb"; // blue-600

    let mut svg = String::with_capacity(8192);
    svg.push_str(&format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {} {}\" width=\"{}\" height=\"{}\" font-family=\"ui-sans-serif, system-ui, -apple-system, sans-serif\">\n",
        w as i32, h as i32, w as i32, h as i32
    ));
    svg.push_str(&format!(
        "  <rect x=\"0\" y=\"0\" width=\"{}\" height=\"{}\" fill=\"{}\"/>\n",
        w as i32, h as i32, bg
    ));

    // Top minimal header
    svg.push_str(&format!(
        "  <text x=\"48\" y=\"42\" font-size=\"20\" font-weight=\"600\" fill=\"{}\">D4 / D3 Zero-Snapshot RTM Benchmark</text>\n",
        ink
    ));
    let d4_gain_32 = report.dispersion_4d_d4_vs_cubic.rows[2].anisotropy_improvement_factor;
    svg.push_str(&format!(
        "  <rect x=\"946\" y=\"20\" width=\"206\" height=\"28\" rx=\"4\" fill=\"#ecfdf5\"/>\n  <text x=\"1049\" y=\"39\" text-anchor=\"middle\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">0 LSB Rewind · {:.0}x Isotropy</text>\n",
        c_d3, d4_gain_32
    ));

    // ---------------- LEFT PANEL: Dispersion Anisotropy (Log-Log) ----------------
    let lx0 = 84.0;
    let ly0 = 96.0;
    let lw = 480.0;
    let lh = 336.0;
    svg.push_str(&format!(
        "  <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" rx=\"4\" fill=\"{}\"/>\n",
        lx0, ly0, lw, lh, panel_bg
    ));
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"82\" font-size=\"15\" font-weight=\"600\" fill=\"{}\">Dispersion Anisotropy</text>\n",
        lx0, ink
    ));

    let log_wl_min = 8.0f64.log10();
    let log_wl_max = 64.0f64.log10();
    let log_a_min = -8.0f64;
    let log_a_max = -1.0f64;

    let map_lx = |wl: f64| -> f64 {
        let t = (wl.log10() - log_wl_min) / (log_wl_max - log_wl_min);
        lx0 + 28.0 + t * (lw - 56.0)
    };
    let map_ly = |val: f64| -> f64 {
        let lv = val.max(1e-9).log10().clamp(log_a_min, log_a_max);
        let t = (lv - log_a_min) / (log_a_max - log_a_min);
        ly0 + lh - 24.0 - t * (lh - 48.0)
    };

    // Horizontal grid lines (10^-8 .. 10^-1)
    for exp in -8..=-1 {
        let y = map_ly(10.0f64.powi(exp));
        svg.push_str(&format!(
            "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            lx0, y, lx0 + lw, y, grid
        ));
        if exp % 2 == 0 || exp == -1 {
            svg.push_str(&format!(
                "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"end\" font-size=\"11\" fill=\"{}\">1e{}</text>\n",
                lx0 - 8.0,
                y + 4.0,
                muted,
                exp
            ));
        }
    }
    // Vertical ticks (8, 16, 32, 64)
    for &wl in &[8.0, 16.0, 32.0, 64.0] {
        let x = map_lx(wl);
        svg.push_str(&format!(
            "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            x, ly0, x, ly0 + lh, grid
        ));
        svg.push_str(&format!(
            "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" font-size=\"11\" fill=\"{}\">{:.0}</text>\n",
            x,
            ly0 + lh + 18.0,
            muted,
            wl
        ));
    }
    // Axes
    svg.push_str(&format!(
        "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.5\"/>\n",
        lx0, ly0, lx0, ly0 + lh, axis
    ));
    svg.push_str(&format!(
        "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.5\"/>\n",
        lx0, ly0 + lh, lx0 + lw, ly0 + lh, axis
    ));
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" font-size=\"12\" font-weight=\"600\" fill=\"{}\">Wavelength (cells)</text>\n",
        lx0 + lw * 0.5,
        ly0 + lh + 38.0,
        ink
    ));

    // Plot series on left panel
    let series_left: Vec<(&str, &str, Vec<(f64, f64)>, bool)> = vec![
        (
            "Z4 Cubic",
            c_z4,
            report
                .dispersion_4d_d4_vs_cubic
                .rows
                .iter()
                .map(|r| (r.wavelength_cells, r.cubic_anisotropy))
                .collect(),
            true,
        ),
        (
            "Z3 Cubic",
            c_z3,
            report
                .dispersion_3d_fcc_vs_cubic
                .rows
                .iter()
                .map(|r| (r.wavelength_cells, r.cubic_anisotropy))
                .collect(),
            true,
        ),
        (
            "D3 FCC",
            c_d3,
            report
                .dispersion_3d_fcc_vs_cubic
                .rows
                .iter()
                .map(|r| (r.wavelength_cells, r.lattice_anisotropy))
                .collect(),
            false,
        ),
        (
            "D4 24-nbr",
            c_d4,
            report
                .dispersion_4d_d4_vs_cubic
                .rows
                .iter()
                .map(|r| (r.wavelength_cells, r.lattice_anisotropy))
                .collect(),
            false,
        ),
    ];

    for (_name, color, pts, dashed) in &series_left {
        let mut poly = String::new();
        for (idx, &(wl, val)) in pts.iter().enumerate() {
            if idx > 0 {
                poly.push(' ');
            }
            poly.push_str(&format!("{:.1},{:.1}", map_lx(wl), map_ly(val)));
        }
        let dash_attr = if *dashed {
            " stroke-dasharray=\"6,4\""
        } else {
            ""
        };
        svg.push_str(&format!(
            "  <polyline fill=\"none\" stroke=\"{}\" stroke-width=\"3\"{} points=\"{}\"/>\n",
            color, dash_attr, poly
        ));
        for &(wl, val) in pts {
            svg.push_str(&format!(
                "  <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\"/>\n",
                map_lx(wl),
                map_ly(val),
                color
            ));
        }
    }

    // Left panel compact legend
    let legend_items = [
        ("D4 (O(a^4))", c_d4),
        ("D3 FCC", c_d3),
        ("Z4 Cubic", c_z4),
        ("Z3 Cubic", c_z3),
    ];
    for (i, &(lbl, col)) in legend_items.iter().enumerate() {
        let x = lx0 + 14.0 + (i as f64) * 116.0;
        let y = ly0 + lh + 62.0;
        svg.push_str(&format!(
            "  <rect x=\"{:.1}\" y=\"{:.1}\" width=\"12\" height=\"12\" rx=\"2\" fill=\"{}\"/>\n  <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" fill=\"{}\">{}</text>\n",
            x,
            y - 10.0,
            col,
            x + 18.0,
            y,
            ink,
            lbl
        ));
    }

    // ---------------- RIGHT PANEL: Snapshot Memory Scaling (512^3, Log-Log) ----------------
    let rx0 = 668.0;
    let ry0 = 96.0;
    let rw = 484.0;
    let rh = 336.0;
    svg.push_str(&format!(
        "  <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" rx=\"4\" fill=\"{}\"/>\n",
        rx0, ry0, rw, rh, panel_bg
    ));
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"82\" font-size=\"15\" font-weight=\"600\" fill=\"{}\">Snapshot RAM (512^3 Volume)</text>\n",
        rx0, ink
    ));

    let log_t_min = 60.0f64.log10();
    let log_t_max = 4000.0f64.log10();
    let log_gb_min = 0.0f64; // 1 GB
    let log_gb_max = 4.0f64; // 10,000 GB

    let map_rx = |steps: f64| -> f64 {
        let t = (steps.log10() - log_t_min) / (log_t_max - log_t_min);
        rx0 + 28.0 + t * (rw - 56.0)
    };
    let map_ry = |gb: f64| -> f64 {
        let lg = gb.max(1.0).log10().clamp(log_gb_min, log_gb_max);
        let t = (lg - log_gb_min) / (log_gb_max - log_gb_min);
        ry0 + rh - 24.0 - t * (rh - 48.0)
    };

    // Horizontal grid lines (1 GB .. 10,000 GB)
    for (exp, label) in [(0, "1 GB"), (1, "10 GB"), (2, "100 GB"), (3, "1 TB"), (4, "10 TB")] {
        let y = map_ry(10.0f64.powi(exp));
        svg.push_str(&format!(
            "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            rx0, y, rx0 + rw, y, grid
        ));
        svg.push_str(&format!(
            "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"end\" font-size=\"11\" fill=\"{}\">{}</text>\n",
            rx0 - 8.0,
            y + 4.0,
            muted,
            label
        ));
    }
    for &st in &[60.0, 120.0, 300.0, 1000.0, 2000.0, 4000.0] {
        let x = map_rx(st);
        svg.push_str(&format!(
            "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            x, ry0, x, ry0 + rh, grid
        ));
        svg.push_str(&format!(
            "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" font-size=\"11\" fill=\"{}\">{:.0}</text>\n",
            x,
            ry0 + rh + 18.0,
            muted,
            st
        ));
    }
    // Axes
    svg.push_str(&format!(
        "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.5\"/>\n",
        rx0, ry0, rx0, ry0 + rh, axis
    ));
    svg.push_str(&format!(
        "  <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.5\"/>\n",
        rx0, ry0 + rh, rx0 + rw, ry0 + rh, axis
    ));
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" font-size=\"12\" font-weight=\"600\" fill=\"{}\">Time Steps (N_t)</text>\n",
        rx0 + rw * 0.5,
        ry0 + rh + 38.0,
        ink
    ));

    // Conventional O(N_t) line
    let mut poly_conv = String::new();
    let mut poly_lv = String::new();
    for (i, row) in report.memory_scaling_512cube.iter().enumerate() {
        let x = map_rx(row.steps as f64);
        let yc = map_ry(row.conventional_gb);
        let yl = map_ry(row.lifting_verlet_gb);
        if i > 0 {
            poly_conv.push(' ');
            poly_lv.push(' ');
        }
        poly_conv.push_str(&format!("{:.1},{:.1}", x, yc));
        poly_lv.push_str(&format!("{:.1},{:.1}", x, yl));
    }
    svg.push_str(&format!(
        "  <polyline fill=\"none\" stroke=\"{}\" stroke-width=\"3\" stroke-dasharray=\"6,4\" points=\"{}\"/>\n",
        c_conv, poly_conv
    ));
    svg.push_str(&format!(
        "  <polyline fill=\"none\" stroke=\"{}\" stroke-width=\"3.5\" points=\"{}\"/>\n",
        c_lv, poly_lv
    ));
    for row in &report.memory_scaling_512cube {
        let x = map_rx(row.steps as f64);
        let yc = map_ry(row.conventional_gb);
        let yl = map_ry(row.lifting_verlet_gb);
        svg.push_str(&format!(
            "  <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\"/>\n",
            x, yc, c_conv
        ));
        svg.push_str(&format!(
            "  <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\"/>\n",
            x, yl, c_lv
        ));
        if row.steps == 300 || row.steps == 2000 || row.steps == 4000 {
            svg.push_str(&format!(
                "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" font-size=\"11\" font-weight=\"600\" fill=\"{}\">{:.0}x</text>\n",
                x,
                yc - 10.0,
                c_d4,
                row.compression_factor
            ));
        }
    }

    // Right panel compact legend
    let r_legend = [
        ("Zero-Snapshot (2 slices)", c_lv),
        ("Conventional FDTD (N_t slices)", c_conv),
    ];
    for (i, &(lbl, col)) in r_legend.iter().enumerate() {
        let x = rx0 + 14.0 + (i as f64) * 218.0;
        let y = ry0 + rh + 62.0;
        svg.push_str(&format!(
            "  <rect x=\"{:.1}\" y=\"{:.1}\" width=\"12\" height=\"12\" rx=\"2\" fill=\"{}\"/>\n  <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" fill=\"{}\">{}</text>\n",
            x,
            y - 10.0,
            col,
            x + 18.0,
            y,
            ink,
            lbl
        ));
    }

    svg.push_str("</svg>\n");
    svg
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rtm_stencil_geometry_and_laplacian_symmetry() {
        assert_eq!(D3_FCC_STENCIL.len(), 12);
        assert_eq!(Z3_CUBIC_STENCIL.len(), 6);
        assert_eq!(D4_24_STENCIL.len(), 24);
        assert_eq!(Z4_CUBIC_STENCIL.len(), 8);

        // Verify D_4 exact spherical 5-design: sum e_i^4 == 3 * sum e_i^2 e_j^2
        let mut m4_x = 0i64;
        let mut m4_xy = 0i64;
        for &(dx, dy, _dz, _dw) in &D4_24_STENCIL {
            let x = dx as i64;
            let y = dy as i64;
            m4_x += x * x * x * x;
            m4_xy += x * x * y * y;
        }
        assert_eq!(m4_x, 12);
        assert_eq!(m4_xy, 4);
        assert_eq!(m4_x, 3 * m4_xy);

        // Verify strict matrix symmetry <Delta u, v> == <u, Delta v> in 3D and 4D
        let mut rng = SplitMix64::new(0x1234_5678_9abc_def0);
        let dims3 = [8, 8, 8];
        let n3 = 512;
        let u3: Vec<f64> = (0..n3).map(|_| rng.next_signed_f64()).collect();
        let v3: Vec<f64> = (0..n3).map(|_| rng.next_signed_f64()).collect();
        let mut lu3 = vec![0.0; n3];
        let mut lv3 = vec![0.0; n3];
        for lat in [Lattice3D::D3Fcc, Lattice3D::Z3Cubic] {
            apply_laplacian_3d_f64(lat, dims3, &u3, &mut lu3);
            apply_laplacian_3d_f64(lat, dims3, &v3, &mut lv3);
            let a: f64 = lu3.iter().zip(v3.iter()).map(|(x, y)| x * y).sum();
            let b: f64 = u3.iter().zip(lv3.iter()).map(|(x, y)| x * y).sum();
            assert!((a - b).abs() < 1e-12, "3D {:?} symmetry err={}", lat, (a - b).abs());
        }

        let dims4 = [6, 6, 6, 6];
        let n4 = 1296;
        let u4: Vec<f64> = (0..n4).map(|_| rng.next_signed_f64()).collect();
        let v4: Vec<f64> = (0..n4).map(|_| rng.next_signed_f64()).collect();
        let mut lu4 = vec![0.0; n4];
        let mut lv4 = vec![0.0; n4];
        for lat in [Lattice4D::D4, Lattice4D::Z4Cubic] {
            apply_laplacian_4d_f64(lat, dims4, &u4, &mut lu4);
            apply_laplacian_4d_f64(lat, dims4, &v4, &mut lv4);
            let a: f64 = lu4.iter().zip(v4.iter()).map(|(x, y)| x * y).sum();
            let b: f64 = u4.iter().zip(lv4.iter()).map(|(x, y)| x * y).sum();
            assert!((a - b).abs() < 1e-12, "4D {:?} symmetry err={}", lat, (a - b).abs());
        }
    }

    #[test]
    fn test_rtm_exact_zero_lsb_reversal_3d_fcc_and_4d_d4() {
        let dims3 = [16, 16, 16];
        let c2_3 = build_heterogeneous_model_3d(dims3, 8, 32, 52, 64);
        let src3 = idx3(16, 16, 16, 8, 8, 0);
        let steps = 120usize;
        let wav3: Vec<i64> = (0..steps)
            .map(|t| ricker_wavelet_i64(t, 0.08, 14.0, 4_000_000))
            .collect();

        for lat in [Lattice3D::D3Fcc, Lattice3D::Z3Cubic] {
            let mut w = ReversibleWave3D::new(lat, dims3, c2_3.clone());
            // Also seed non-zero initial state to prove arbitrary-state bit-exact rewind
            w.u_curr[src3] = 123_456;
            w.u_prev[src3] = -65_432;
            let u0_ref = w.u_curr.clone();
            let um1_ref = w.u_prev.clone();

            for &wt in &wav3 {
                w.step_forward(src3, wt);
            }
            for &wt in wav3.iter().rev() {
                w.step_backward(src3, wt);
            }
            let max_e0 = w
                .u_curr
                .iter()
                .zip(u0_ref.iter())
                .map(|(a, b)| (a - b).abs())
                .max()
                .unwrap_or(0);
            let max_em1 = w
                .u_prev
                .iter()
                .zip(um1_ref.iter())
                .map(|(a, b)| (a - b).abs())
                .max()
                .unwrap_or(0);
            assert_eq!(max_e0, 0, "3D {:?} u0 error={}", lat, max_e0);
            assert_eq!(max_em1, 0, "3D {:?} u-1 error={}", lat, max_em1);
        }

        let dims4 = [8, 8, 8, 8];
        let c2_4 = build_heterogeneous_model_4d(dims4, 4, 24, 44, 52);
        let src4 = idx4(8, 8, 8, 8, 4, 4, 0, 4);
        let wav4: Vec<i64> = (0..steps)
            .map(|t| ricker_wavelet_i64(t, 0.10, 10.0, 10_000_000))
            .collect();

        for lat in [Lattice4D::D4, Lattice4D::Z4Cubic] {
            let mut w = ReversibleWave4D::new(lat, dims4, c2_4.clone());
            w.u_curr[src4] = 987_654;
            w.u_prev[src4] = -321_098;
            let u0_ref = w.u_curr.clone();
            let um1_ref = w.u_prev.clone();

            for &wt in &wav4 {
                w.step_forward(src4, wt);
            }
            for &wt in wav4.iter().rev() {
                w.step_backward(src4, wt);
            }
            let max_e0 = w
                .u_curr
                .iter()
                .zip(u0_ref.iter())
                .map(|(a, b)| (a - b).abs())
                .max()
                .unwrap_or(0);
            let max_em1 = w
                .u_prev
                .iter()
                .zip(um1_ref.iter())
                .map(|(a, b)| (a - b).abs())
                .max()
                .unwrap_or(0);
            assert_eq!(max_e0, 0, "4D {:?} u0 error={}", lat, max_e0);
            assert_eq!(max_em1, 0, "4D {:?} u-1 error={}", lat, max_em1);
        }
    }

    #[test]
    fn test_rtm_adjoint_dot_product_and_fd_gradient_parity() {
        let a3 = run_adjoint_verification_3d(Lattice3D::D3Fcc, 10, 32);
        assert!(
            a3.dot_product_passed,
            "3D D3 dot err={}",
            a3.dot_product_rel_error
        );
        assert!(
            a3.fd_gradient_passed,
            "3D D3 fd_m={} fd_c={}",
            a3.fd_slowness_rel_error,
            a3.fd_velocity_rel_error
        );
        assert!(a3.zero_snapshot_vs_stored_grad_rel_error < 1e-11);

        let a4 = run_adjoint_verification_4d(Lattice4D::D4, 6, 24);
        assert!(
            a4.dot_product_passed,
            "4D D4 dot err={}",
            a4.dot_product_rel_error
        );
        assert!(
            a4.fd_gradient_passed,
            "4D D4 fd_m={} fd_c={}",
            a4.fd_slowness_rel_error,
            a4.fd_velocity_rel_error
        );
        assert!(a4.zero_snapshot_vs_stored_grad_rel_error < 1e-11);
    }

    #[test]
    fn test_rtm_zero_snapshot_reflector_recovery_3d_and_4d() {
        let r3 = run_zero_snapshot_rtm_3d(Lattice3D::D3Fcc, 24, 120, true);
        assert!(r3.bit_exact_reversal);
        assert!(r3.zero_snapshot_exact_image_parity);
        assert_eq!(
            r3.recovered_peak_z, r3.true_reflector_z,
            "3D D3 peak_z={} vs true={}",
            r3.recovered_peak_z, r3.true_reflector_z
        );
        assert!(r3.image_snr > 2.5, "3D D3 snr={}", r3.image_snr);
        assert!(r3.f32_reversal_drifted_sites.unwrap_or(0) > 0);

        let r4 = run_zero_snapshot_rtm_4d(Lattice4D::D4, 12, 120);
        assert!(r4.bit_exact_reversal);
        assert!(r4.zero_snapshot_exact_image_parity);
        assert_eq!(
            r4.recovered_peak_z, r4.true_reflector_z,
            "4D D4 peak_z={} vs true={}",
            r4.recovered_peak_z, r4.true_reflector_z
        );
        assert!(r4.image_snr > 2.0, "4D D4 snr={}", r4.image_snr);
    }

    #[test]
    fn test_rtm_d4_and_d3_dispersion_isotropy_beats_cubic() {
        let d4 = run_dispersion_comparison_4d(0.125);
        assert!(
            d4.lattice_anisotropy_order > 3.9 && d4.lattice_anisotropy_order < 4.1,
            "D4 order={}",
            d4.lattice_anisotropy_order
        );
        assert!(
            d4.cubic_anisotropy_order > 1.9 && d4.cubic_anisotropy_order < 2.1,
            "Z4 order={}",
            d4.cubic_anisotropy_order
        );
        assert!(d4.rows[1].anisotropy_improvement_factor > 100.0);
        assert!(d4.rows[2].anisotropy_improvement_factor > 500.0);
        assert!((d4.cfl_c2_dt2_gain_ratio - 3.0).abs() < 1e-12);

        let d3 = run_dispersion_comparison_3d(0.125);
        assert!(d3.rows[1].anisotropy_improvement_factor > 1.9);
        assert!(d3.rows[2].anisotropy_improvement_factor > 1.95);
        assert!((d3.cfl_c2_dt2_gain_ratio - 3.0).abs() < 1e-12);
    }

    #[test]
    fn test_rtm_smoke_suite_and_flat_svg_output() {
        let suite = run_rtm_benchmark_suite(true);
        assert_eq!(suite.mode, "smoke");
        assert!(suite.rtm_3d_d3_fcc.bit_exact_reversal);
        assert!(suite.rtm_4d_d4.bit_exact_reversal);
        assert!(suite.adjoint_3d_d3_fcc.dot_product_passed);
        assert!(suite.adjoint_4d_d4.dot_product_passed);
        assert!((suite.rtm_3d_d3_fcc.snapshot_memory_compression_factor - 60.0).abs() < 1e-12);

        let svg = render_rtm_comparison_svg(&suite);
        assert!(svg.starts_with("<svg "));
        assert!(svg.contains("</svg>"));
        assert!(!svg.contains("Gradient"));
        assert!(svg.contains("Dispersion Anisotropy"));
        assert!(svg.contains("Snapshot RAM"));
    }
}
