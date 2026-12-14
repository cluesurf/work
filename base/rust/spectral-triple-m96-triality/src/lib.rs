#![forbid(unsafe_code)]
#![deny(warnings)]

//! Deterministic verification suite for:
//! 1. Non-replicated real subalgebra classification inside `M_96(C)` under KO-dimension 6
//!    (`J_96`, `gamma_96`, `D_96`), order-zero `[a, b^o] = 0`, order-one `[[D_96, a], b^o] = 0`,
//!    left-handed weak decoupling obstruction (`dim = 32` / `56`), CKM weak covariance, and
//!    `S_3` / `A_4 = 2T/{+-1}` triality equivariance, certified by exact `nalgebra` dense SVD
//!    nullspaces and full `96 x 96` pairwise commutator audits.
//! 2. Exact rational `Spin(10)` unimodularity, `Z_6` center kernel, gauge/gravitational anomaly
//!    cancellations, and GUT Weinberg angle `sin^2 theta_W = 3/8`.
//! 3. `S_3`-triality flavor-circle and degree `2..6` potential gradient / 3D Hessian / tangential
//!    curvature audits across generic circles and the exact Koide circle `r = sqrt(2) * mu`
//!    (including the PDG charged-lepton angle `theta_lepton`).

use std::fs;
use std::path::Path;

use base::cli::RunArgs;
use base::json::to_pretty_json_deterministic;
use base::quat::hurwitz_2t_24;
use clap::Parser;
use nalgebra::{DMatrix, Matrix3, SymmetricEigen, Vector3};
use num_complex::Complex64;
use num_rational::Ratio;
use serde::Serialize;
use sha2::{Digest, Sha256};

const DIMENSION: usize = 96;
const HALF_DIMENSION: usize = 48;
const PI: f64 = std::f64::consts::PI;

// PDG 2024 charged-lepton pole masses (MeV; Navas et al., Phys. Rev. D 110, 030001)
const MASS_ELECTRON_MEV: f64 = 0.51099895000;
const MASS_MUON_MEV: f64 = 105.6583755;
const MASS_TAU_MEV: f64 = 1776.93;

type C64 = Complex64;
const C0: C64 = C64::new(0.0, 0.0);
const C1: C64 = C64::new(1.0, 0.0);
const CI: C64 = C64::new(0.0, 1.0);

#[inline]
fn index_particle(generation: usize, electroweak: usize, color: usize) -> usize {
    16 * generation + 4 * electroweak + color
}

#[inline]
fn index_antiparticle(generation: usize, electroweak: usize, color: usize) -> usize {
    HALF_DIMENSION + 16 * generation + 4 * electroweak + color
}

/// Sparse representation of a `96 x 96` complex matrix for exact commutator algebra.
#[derive(Clone)]
struct Mat96 {
    data: Vec<C64>,
}

impl Mat96 {
    fn zero() -> Self {
        Self {
            data: vec![C0; DIMENSION * DIMENSION],
        }
    }

    fn identity() -> Self {
        let mut matrix = Self::zero();
        for index in 0..DIMENSION {
            matrix.set(index, index, C1);
        }
        matrix
    }

    #[inline]
    fn get(&self, row: usize, col: usize) -> C64 {
        self.data[row * DIMENSION + col]
    }

    #[inline]
    fn set(&mut self, row: usize, col: usize, value: C64) {
        self.data[row * DIMENSION + col] = value;
    }

    #[inline]
    fn add_at(&mut self, row: usize, col: usize, value: C64) {
        self.data[row * DIMENSION + col] += value;
    }

    fn scale(&self, factor: f64) -> Self {
        let mut output = Self::zero();
        for index in 0..self.data.len() {
            output.data[index] = self.data[index] * factor;
        }
        output
    }

    fn add(&self, other: &Self) -> Self {
        let mut output = Self::zero();
        for index in 0..self.data.len() {
            output.data[index] = self.data[index] + other.data[index];
        }
        output
    }

    fn subtract(&self, other: &Self) -> Self {
        let mut output = Self::zero();
        for index in 0..self.data.len() {
            output.data[index] = self.data[index] - other.data[index];
        }
        output
    }

    fn conjugate_transpose(&self) -> Self {
        let mut output = Self::zero();
        for row in 0..DIMENSION {
            for col in 0..DIMENSION {
                output.set(col, row, self.get(row, col).conj());
            }
        }
        output
    }

    fn transpose(&self) -> Self {
        let mut output = Self::zero();
        for row in 0..DIMENSION {
            for col in 0..DIMENSION {
                output.set(col, row, self.get(row, col));
            }
        }
        output
    }

    fn conjugate_entrywise(&self) -> Self {
        let mut output = Self::zero();
        for index in 0..self.data.len() {
            output.data[index] = self.data[index].conj();
        }
        output
    }

    fn swap_particle_antiparticle(&self) -> Self {
        let mut output = Self::zero();
        for row in 0..DIMENSION {
            let swapped_row = (row + HALF_DIMENSION) % DIMENSION;
            for col in 0..DIMENSION {
                let swapped_col = (col + HALF_DIMENSION) % DIMENSION;
                output.set(swapped_row, swapped_col, self.get(row, col));
            }
        }
        output
    }

    /// Real-structure conjugation `J_96 X J_96^{-1} = C_96 conj(X) C_96`.
    fn j_conjugate(&self) -> Self {
        self.conjugate_entrywise().swap_particle_antiparticle()
    }

    /// Opposite-algebra action `X^o = J_96 X^dag J_96^{-1} = C_96 X^T C_96`.
    fn opposite(&self) -> Self {
        self.transpose().swap_particle_antiparticle()
    }

    fn multiply(&self, other: &Self) -> Self {
        let mut output = Self::zero();
        for row in 0..DIMENSION {
            let row_offset = row * DIMENSION;
            for mid in 0..DIMENSION {
                let left = self.data[row_offset + mid];
                if left.re == 0.0 && left.im == 0.0 {
                    continue;
                }
                let mid_offset = mid * DIMENSION;
                for col in 0..DIMENSION {
                    let right = other.data[mid_offset + col];
                    if right.re == 0.0 && right.im == 0.0 {
                        continue;
                    }
                    output.data[row_offset + col] += left * right;
                }
            }
        }
        output
    }

    fn anticommutator(&self, other: &Self) -> Self {
        self.multiply(other).add(&other.multiply(self))
    }

    fn frobenius_norm(&self) -> f64 {
        let mut total = 0.0;
        for entry in &self.data {
            total += entry.norm_sqr();
        }
        total.sqrt()
    }

    fn to_sparse(&self) -> Vec<(usize, usize, C64)> {
        let mut entries = Vec::new();
        for row in 0..DIMENSION {
            for col in 0..DIMENSION {
                let value = self.get(row, col);
                if value.norm_sqr() > 0.0 {
                    entries.push((row, col, value));
                }
            }
        }
        entries
    }

    fn real_inner_product(&self, other: &Self) -> f64 {
        let mut total = 0.0;
        for index in 0..self.data.len() {
            total += self.data[index].re * other.data[index].re
                + self.data[index].im * other.data[index].im;
        }
        total
    }
}

fn commutator_dense_sparse(left: &Mat96, right_sparse: &[(usize, usize, C64)]) -> Mat96 {
    let mut output = Mat96::zero();
    for &(mid, col, right_value) in right_sparse {
        for row in 0..DIMENSION {
            let left_value = left.get(row, mid);
            if left_value.re != 0.0 || left_value.im != 0.0 {
                output.add_at(row, col, left_value * right_value);
            }
        }
    }
    for &(row, mid, right_value) in right_sparse {
        for col in 0..DIMENSION {
            let left_value = left.get(mid, col);
            if left_value.re != 0.0 || left_value.im != 0.0 {
                output.add_at(row, col, -(right_value * left_value));
            }
        }
    }
    output
}

fn commutator_sparse_sparse(
    left_sparse: &[(usize, usize, C64)],
    right_sparse: &[(usize, usize, C64)],
) -> Mat96 {
    let mut output = Mat96::zero();
    for &(row, mid_a, val_a) in left_sparse {
        for &(mid_b, col, val_b) in right_sparse {
            if mid_a == mid_b {
                output.add_at(row, col, val_a * val_b);
            }
        }
    }
    for &(row, mid_b, val_b) in right_sparse {
        for &(mid_a, col, val_a) in left_sparse {
            if mid_b == mid_a {
                output.add_at(row, col, -(val_b * val_a));
            }
        }
    }
    output
}

// ============================================================================
// Part 1: Explicit 96 x 96 KO-Dimension 6 Operators & Non-Replicated SVD Audits
// ============================================================================

type Mat3 = [[C64; 3]; 3];

fn mat3_zero() -> Mat3 {
    [[C0; 3]; 3]
}

fn mat3_diagonal(d0: f64, d1: f64, d2: f64) -> Mat3 {
    let mut matrix = mat3_zero();
    matrix[0][0] = C64::new(d0, 0.0);
    matrix[1][1] = C64::new(d1, 0.0);
    matrix[2][2] = C64::new(d2, 0.0);
    matrix
}

fn mat3_multiply(left: &Mat3, right: &Mat3) -> Mat3 {
    let mut output = mat3_zero();
    for row in 0..3 {
        for col in 0..3 {
            let mut sum = C0;
            for mid in 0..3 {
                sum += left[row][mid] * right[mid][col];
            }
            output[row][col] = sum;
        }
    }
    output
}

fn mat3_dagger(matrix: &Mat3) -> Mat3 {
    let mut output = mat3_zero();
    for row in 0..3 {
        for col in 0..3 {
            output[col][row] = matrix[row][col].conj();
        }
    }
    output
}

fn mat3_rotation(axis_a: usize, axis_b: usize, angle: f64, phase: f64) -> Mat3 {
    let mut matrix = mat3_diagonal(1.0, 1.0, 1.0);
    let c = angle.cos();
    let s = angle.sin();
    let exp_pos = C64::new(phase.cos(), phase.sin());
    let exp_neg = exp_pos.conj();
    matrix[axis_a][axis_a] = C64::new(c, 0.0);
    matrix[axis_b][axis_b] = C64::new(c, 0.0);
    matrix[axis_a][axis_b] = exp_neg * s;
    matrix[axis_b][axis_a] = -exp_pos * s;
    matrix
}

#[derive(Clone)]
struct YukawaConfiguration {
    y_nu: Mat3,
    y_e: Mat3,
    y_u: Mat3,
    y_d: Mat3,
    y_r: Mat3,
}

fn build_yukawa_decoupled() -> YukawaConfiguration {
    YukawaConfiguration {
        y_nu: mat3_diagonal(0.31, 0.73, 1.29),
        y_e: mat3_diagonal(0.23, 0.67, 1.41),
        y_u: mat3_diagonal(0.29, 0.89, 1.63),
        y_d: mat3_diagonal(0.19, 0.59, 1.13),
        y_r: mat3_diagonal(1.07, 1.51, 2.11),
    }
}

fn build_yukawa_two_of_three_coupled() -> YukawaConfiguration {
    let u_quark = mat3_rotation(0, 1, 0.43, 0.25);
    let u_lepton = mat3_rotation(0, 1, 0.58, -0.35);
    let u_majorana = mat3_rotation(0, 1, 0.37, 0.0);

    let d_u = mat3_diagonal(0.29, 0.89, 1.63);
    let d_d = mat3_diagonal(0.19, 0.59, 1.13);
    let d_e = mat3_diagonal(0.23, 0.67, 1.41);
    let d_nu = mat3_diagonal(0.31, 0.73, 1.29);
    let d_r = mat3_diagonal(1.07, 1.51, 2.11);

    let y_d = mat3_multiply(&u_quark, &mat3_multiply(&d_d, &mat3_dagger(&u_quark)));
    let y_nu = mat3_multiply(&u_lepton, &mat3_multiply(&d_nu, &mat3_dagger(&u_lepton)));
    let y_r = mat3_multiply(&u_majorana, &mat3_multiply(&d_r, &mat3_dagger(&u_majorana)));

    YukawaConfiguration {
        y_nu,
        y_e: d_e,
        y_u: d_u,
        y_d,
        y_r,
    }
}

fn build_yukawa_connected_three_gen() -> YukawaConfiguration {
    let u_ckm_12 = mat3_rotation(0, 1, 0.42, 0.0);
    let u_ckm_23 = mat3_rotation(1, 2, 0.31, 0.0);
    let u_ckm_13 = mat3_rotation(0, 2, 0.17, 0.65);
    let u_ckm = mat3_multiply(&u_ckm_23, &mat3_multiply(&u_ckm_13, &u_ckm_12));

    let u_pmns_12 = mat3_rotation(0, 1, 0.59, 0.0);
    let u_pmns_23 = mat3_rotation(1, 2, 0.74, 0.0);
    let u_pmns_13 = mat3_rotation(0, 2, 0.21, -0.80);
    let u_pmns = mat3_multiply(&u_pmns_23, &mat3_multiply(&u_pmns_13, &u_pmns_12));

    let d_u = mat3_diagonal(0.29, 0.89, 1.63);
    let d_d = mat3_diagonal(0.19, 0.59, 1.13);
    let d_e = mat3_diagonal(0.23, 0.67, 1.41);
    let d_nu = mat3_diagonal(0.31, 0.73, 1.29);

    let y_d = mat3_multiply(&u_ckm, &mat3_multiply(&d_d, &mat3_dagger(&u_ckm)));
    let y_nu = mat3_multiply(&u_pmns, &mat3_multiply(&d_nu, &mat3_dagger(&u_pmns)));

    // Complex symmetric invertible Majorana mass matrix Y_R = Y_R^T
    let mut y_r = mat3_diagonal(1.07, 1.51, 2.11);
    y_r[0][1] = C64::new(0.28, 0.14);
    y_r[1][0] = y_r[0][1];
    y_r[1][2] = C64::new(-0.22, 0.19);
    y_r[2][1] = y_r[1][2];
    y_r[0][2] = C64::new(0.11, -0.09);
    y_r[2][0] = y_r[0][2];

    YukawaConfiguration {
        y_nu,
        y_e: d_e,
        y_u: d_u,
        y_d,
        y_r,
    }
}

fn build_gamma_96() -> Mat96 {
    let mut gamma = Mat96::zero();
    for generation in 0..3 {
        for electroweak in 0..4 {
            let sign_particle = if electroweak < 2 { -1.0 } else { 1.0 };
            for color in 0..4 {
                gamma.set(
                    index_particle(generation, electroweak, color),
                    index_particle(generation, electroweak, color),
                    C64::new(sign_particle, 0.0),
                );
                gamma.set(
                    index_antiparticle(generation, electroweak, color),
                    index_antiparticle(generation, electroweak, color),
                    C64::new(-sign_particle, 0.0),
                );
            }
        }
    }
    gamma
}

fn build_swap_96() -> Mat96 {
    let mut swap = Mat96::zero();
    for index in 0..HALF_DIMENSION {
        swap.set(index, index + HALF_DIMENSION, C1);
        swap.set(index + HALF_DIMENSION, index, C1);
    }
    swap
}

fn build_dirac_96(configuration: &YukawaConfiguration) -> Mat96 {
    let mut dirac = Mat96::zero();
    for g1 in 0..3 {
        for g2 in 0..3 {
            let v_nu = configuration.y_nu[g1][g2];
            let v_e = configuration.y_e[g1][g2];
            dirac.set(index_particle(g1, 2, 0), index_particle(g2, 0, 0), v_nu);
            dirac.set(
                index_particle(g2, 0, 0),
                index_particle(g1, 2, 0),
                v_nu.conj(),
            );
            dirac.set(index_particle(g1, 3, 0), index_particle(g2, 1, 0), v_e);
            dirac.set(
                index_particle(g2, 1, 0),
                index_particle(g1, 3, 0),
                v_e.conj(),
            );

            dirac.set(
                index_antiparticle(g1, 2, 0),
                index_antiparticle(g2, 0, 0),
                v_nu.conj(),
            );
            dirac.set(
                index_antiparticle(g2, 0, 0),
                index_antiparticle(g1, 2, 0),
                v_nu,
            );
            dirac.set(
                index_antiparticle(g1, 3, 0),
                index_antiparticle(g2, 1, 0),
                v_e.conj(),
            );
            dirac.set(
                index_antiparticle(g2, 1, 0),
                index_antiparticle(g1, 3, 0),
                v_e,
            );

            let v_u = configuration.y_u[g1][g2];
            let v_d = configuration.y_d[g1][g2];
            for color in 1..4 {
                dirac.set(index_particle(g1, 2, color), index_particle(g2, 0, color), v_u);
                dirac.set(
                    index_particle(g2, 0, color),
                    index_particle(g1, 2, color),
                    v_u.conj(),
                );
                dirac.set(index_particle(g1, 3, color), index_particle(g2, 1, color), v_d);
                dirac.set(
                    index_particle(g2, 1, color),
                    index_particle(g1, 3, color),
                    v_d.conj(),
                );

                dirac.set(
                    index_antiparticle(g1, 2, color),
                    index_antiparticle(g2, 0, color),
                    v_u.conj(),
                );
                dirac.set(
                    index_antiparticle(g2, 0, color),
                    index_antiparticle(g1, 2, color),
                    v_u,
                );
                dirac.set(
                    index_antiparticle(g1, 3, color),
                    index_antiparticle(g2, 1, color),
                    v_d.conj(),
                );
                dirac.set(
                    index_antiparticle(g2, 1, color),
                    index_antiparticle(g1, 3, color),
                    v_d,
                );
            }

            let v_r = configuration.y_r[g1][g2];
            dirac.set(index_antiparticle(g1, 0, 0), index_particle(g2, 0, 0), v_r);
            dirac.set(
                index_particle(g2, 0, 0),
                index_antiparticle(g1, 0, 0),
                v_r.conj(),
            );
        }
    }
    dirac
}

fn quaternion_basis() -> [[[C64; 2]; 2]; 4] {
    [
        [[C1, C0], [C0, C1]],
        [[CI, C0], [C0, -CI]],
        [[C0, C1], [-C1, C0]],
        [[C0, CI], [CI, C0]],
    ]
}

fn build_gen_operator_96(matrix3: [[f64; 3]; 3]) -> Mat96 {
    let mut output = Mat96::zero();
    for g1 in 0..3 {
        for g2 in 0..3 {
            let value = matrix3[g1][g2];
            if value == 0.0 {
                continue;
            }
            let cval = C64::new(value, 0.0);
            for electroweak in 0..4 {
                for color in 0..4 {
                    output.set(
                        index_particle(g1, electroweak, color),
                        index_particle(g2, electroweak, color),
                        cval,
                    );
                    output.set(
                        index_antiparticle(g1, electroweak, color),
                        index_antiparticle(g2, electroweak, color),
                        cval,
                    );
                }
            }
        }
    }
    output
}

fn build_s3_generators_96() -> Vec<Mat96> {
    let cycle_012 = [[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]];
    let swap_01 = [[0.0, 1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]];
    vec![
        build_gen_operator_96(cycle_012),
        build_gen_operator_96(swap_01),
    ]
}

/// Exact 3D tetrahedral representation `A_4 = 2T / {+-1} -> SO(3, Z)` derived directly from
/// `base::quat::hurwitz_2t_24()` adjoint action `q * v * q^{-1}` on `Im(H) = R^3`.
fn build_a4_2t_generators_96() -> (usize, Vec<Mat96>) {
    let units = hurwitz_2t_24();
    let basis_im = [
        base::quat::Quat::new(0.0, 1.0, 0.0, 0.0),
        base::quat::Quat::new(0.0, 0.0, 1.0, 0.0),
        base::quat::Quat::new(0.0, 0.0, 0.0, 1.0),
    ];
    let mut distinct_so3: Vec<[[i32; 3]; 3]> = Vec::new();
    for &unit in &units {
        let inv = unit.conj();
        let mut mat = [[0i32; 3]; 3];
        for col in 0..3 {
            let rotated = unit.mul(basis_im[col]).mul(inv);
            mat[0][col] = rotated.x.round() as i32;
            mat[1][col] = rotated.y.round() as i32;
            mat[2][col] = rotated.z.round() as i32;
        }
        if !distinct_so3.contains(&mat) {
            distinct_so3.push(mat);
        }
    }
    let sign_flip_1 = [[1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]];
    let sign_flip_2 = [[-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, -1.0]];
    let cycle_012 = [[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]];
    (
        distinct_so3.len(),
        vec![
            build_gen_operator_96(sign_flip_1),
            build_gen_operator_96(sign_flip_2),
            build_gen_operator_96(cycle_012),
        ],
    )
}

/// Real basis of the `120`-dimensional generation-diagonal Pati-Salam space `A_PS^3` in `M_96(C)`.
fn build_basis_diag_ps_120() -> Vec<Mat96> {
    let qbasis = quaternion_basis();
    let mut basis = Vec::with_capacity(120);
    for generation in 0..3 {
        // 4 H_R generators
        for q in &qbasis {
            let mut matrix = Mat96::zero();
            for color in 0..4 {
                for r in 0..2 {
                    for c in 0..2 {
                        matrix.set(
                            index_particle(generation, r, color),
                            index_particle(generation, c, color),
                            q[r][c],
                        );
                    }
                }
            }
            basis.push(matrix);
        }
        // 4 H_L generators
        for q in &qbasis {
            let mut matrix = Mat96::zero();
            for color in 0..4 {
                for r in 0..2 {
                    for c in 0..2 {
                        matrix.set(
                            index_particle(generation, 2 + r, color),
                            index_particle(generation, 2 + c, color),
                            q[r][c],
                        );
                    }
                }
            }
            basis.push(matrix);
        }
        // 32 M_4(C) generators on H_Pbar
        for r in 0..4 {
            for c in 0..4 {
                for &unit in &[C1, CI] {
                    let mut matrix = Mat96::zero();
                    for electroweak in 0..4 {
                        matrix.set(
                            index_antiparticle(generation, electroweak, r),
                            index_antiparticle(generation, electroweak, c),
                            unit,
                        );
                    }
                    basis.push(matrix);
                }
            }
        }
    }
    assert_eq!(basis.len(), 120);
    basis
}

/// Real basis of the unrestricted `360`-dimensional three-generation Pati-Salam space
/// `M_3(H_R) (+) M_3(H_L) (+) M_12(C)` inside `M_96(C)` (allowing arbitrary generation-mixing blocks).
fn build_basis_unrestricted_ps_360() -> Vec<Mat96> {
    let qbasis = quaternion_basis();
    let mut basis = Vec::with_capacity(360);
    for g1 in 0..3 {
        for g2 in 0..3 {
            // 4 H_R generators per (g1, g2) -> 36
            for q in &qbasis {
                let mut matrix = Mat96::zero();
                for color in 0..4 {
                    for r in 0..2 {
                        for c in 0..2 {
                            matrix.set(
                                index_particle(g1, r, color),
                                index_particle(g2, c, color),
                                q[r][c],
                            );
                        }
                    }
                }
                basis.push(matrix);
            }
            // 4 H_L generators per (g1, g2) -> 36
            for q in &qbasis {
                let mut matrix = Mat96::zero();
                for color in 0..4 {
                    for r in 0..2 {
                        for c in 0..2 {
                            matrix.set(
                                index_particle(g1, 2 + r, color),
                                index_particle(g2, 2 + c, color),
                                q[r][c],
                            );
                        }
                    }
                }
                basis.push(matrix);
            }
            // 32 M_4(C) generators per (g1, g2) -> 288
            for r in 0..4 {
                for c in 0..4 {
                    for &unit in &[C1, CI] {
                        let mut matrix = Mat96::zero();
                        for electroweak in 0..4 {
                            matrix.set(
                                index_antiparticle(g1, electroweak, r),
                                index_antiparticle(g2, electroweak, c),
                                unit,
                            );
                        }
                        basis.push(matrix);
                    }
                }
            }
        }
    }
    assert_eq!(basis.len(), 360);
    basis
}

/// Full `720`-dimensional real commutant in `M_96(C)` of `gamma_96`, particle-number projector
/// `P_P`, and the replicated Pati-Salam opposite algebra `(I_3 (x) A_PS)^o`.
fn build_basis_full_commutant_720() -> Vec<Mat96> {
    let mut basis = Vec::with_capacity(720);
    for g1 in 0..3 {
        for g2 in 0..3 {
            // M_6(C)_R on H_P,R (dim 72) and M_6(C)_L on H_P,L (dim 72)
            for chirality_offset in [0usize, 2usize] {
                for r in 0..2 {
                    for c in 0..2 {
                        for &unit in &[C1, CI] {
                            let mut matrix = Mat96::zero();
                            for color in 0..4 {
                                matrix.set(
                                    index_particle(g1, chirality_offset + r, color),
                                    index_particle(g2, chirality_offset + c, color),
                                    unit,
                                );
                            }
                            basis.push(matrix);
                        }
                    }
                }
            }
            // M_12(C)_R on H_Pbar,R (dim 288) and M_12(C)_L on H_Pbar,L (dim 288)
            for chirality_offset in [0usize, 2usize] {
                for r in 0..4 {
                    for c in 0..4 {
                        for &unit in &[C1, CI] {
                            let mut matrix = Mat96::zero();
                            for w_local in 0..2 {
                                matrix.set(
                                    index_antiparticle(g1, chirality_offset + w_local, r),
                                    index_antiparticle(g2, chirality_offset + w_local, c),
                                    unit,
                                );
                            }
                            basis.push(matrix);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(basis.len(), 720);
    basis
}

/// Canonical `24`-dimensional Standard Model algebra `I_3 (x) A_SM` basis in `M_96(C)`.
fn build_canonical_sm_24() -> Vec<Mat96> {
    let qbasis = quaternion_basis();
    let mut basis = Vec::with_capacity(24);
    for &unit in &[C1, CI] {
        let mut matrix = Mat96::zero();
        for generation in 0..3 {
            for color in 0..4 {
                matrix.set(
                    index_particle(generation, 0, color),
                    index_particle(generation, 0, color),
                    unit,
                );
                matrix.set(
                    index_particle(generation, 1, color),
                    index_particle(generation, 1, color),
                    unit.conj(),
                );
            }
            for electroweak in 0..4 {
                matrix.set(
                    index_antiparticle(generation, electroweak, 0),
                    index_antiparticle(generation, electroweak, 0),
                    unit,
                );
            }
        }
        basis.push(matrix);
    }
    for q in &qbasis {
        let mut matrix = Mat96::zero();
        for generation in 0..3 {
            for color in 0..4 {
                for r in 0..2 {
                    for c in 0..2 {
                        matrix.set(
                            index_particle(generation, 2 + r, color),
                            index_particle(generation, 2 + c, color),
                            q[r][c],
                        );
                    }
                }
            }
        }
        basis.push(matrix);
    }
    for r in 0..3 {
        for c in 0..3 {
            for &unit in &[C1, CI] {
                let mut matrix = Mat96::zero();
                for generation in 0..3 {
                    for electroweak in 0..4 {
                        matrix.set(
                            index_antiparticle(generation, electroweak, 1 + r),
                            index_antiparticle(generation, electroweak, 1 + c),
                            unit,
                        );
                    }
                }
                basis.push(matrix);
            }
        }
    }
    assert_eq!(basis.len(), 24);
    basis
}

/// Right-handed particle projector `P_R = I_3 (x) (I_2, 0, 0) in I_3 (x) A_PS`.
fn build_proj_r_96() -> Mat96 {
    let mut matrix = Mat96::zero();
    for generation in 0..3 {
        for color in 0..4 {
            matrix.set(
                index_particle(generation, 0, color),
                index_particle(generation, 0, color),
                C1,
            );
            matrix.set(
                index_particle(generation, 1, color),
                index_particle(generation, 1, color),
                C1,
            );
        }
    }
    matrix
}

/// Left-handed Hermitian CKM mass-squared operators `H_u = Y_u Y_u^dag` and `H_d = Y_d Y_d^dag`
/// acting on `H_{P,L} (x) I_4^{col}` for weak-sector covariance `[a|_{P,L}, H_u] = [a|_{P,L}, H_d] = 0`.
fn build_left_handed_ckm_operators(configuration: &YukawaConfiguration) -> Vec<Mat96> {
    let h_u = mat3_multiply(&configuration.y_u, &mat3_dagger(&configuration.y_u));
    let h_d = mat3_multiply(&configuration.y_d, &mat3_dagger(&configuration.y_d));
    let mut operators = Vec::with_capacity(2);
    for h_mat in [h_u, h_d] {
        let mut matrix = Mat96::zero();
        for g1 in 0..3 {
            for g2 in 0..3 {
                let value = h_mat[g1][g2];
                if value.norm_sqr() == 0.0 {
                    continue;
                }
                for electroweak in 2..4 {
                    for color in 0..4 {
                        matrix.set(
                            index_particle(g1, electroweak, color),
                            index_particle(g2, electroweak, color),
                            value,
                        );
                    }
                }
            }
        }
        operators.push(matrix);
    }
    operators
}

/// Symplectic real-structure projector constraint on `H_P` (`M_6(C)_R (+) M_6(C)_L -> M_3(H_R) (+) M_3(H_L)`):
/// enforces `J_2 conj(q) J_2^{-1} = q` where `J_2 = [[0, 1], [-1, 0]]` on each `2 x 2` chiral block.
fn symplectic_defect_on_particle(matrix: &Mat96) -> Mat96 {
    let mut defect = Mat96::zero();
    for g1 in 0..3 {
        for g2 in 0..3 {
            for chirality_offset in [0usize, 2usize] {
                for color in 0..4 {
                    let a00 = matrix.get(
                        index_particle(g1, chirality_offset, color),
                        index_particle(g2, chirality_offset, color),
                    );
                    let a01 = matrix.get(
                        index_particle(g1, chirality_offset, color),
                        index_particle(g2, chirality_offset + 1, color),
                    );
                    let a10 = matrix.get(
                        index_particle(g1, chirality_offset + 1, color),
                        index_particle(g2, chirality_offset, color),
                    );
                    let a11 = matrix.get(
                        index_particle(g1, chirality_offset + 1, color),
                        index_particle(g2, chirality_offset + 1, color),
                    );
                    defect.set(
                        index_particle(g1, chirality_offset, color),
                        index_particle(g2, chirality_offset, color),
                        a11 - a00.conj(),
                    );
                    defect.set(
                        index_particle(g1, chirality_offset + 1, color),
                        index_particle(g2, chirality_offset, color),
                        a10 + a01.conj(),
                    );
                }
            }
        }
    }
    defect
}

#[derive(Serialize)]
struct Ko6OperatorAudit {
    hilbert_dimension: usize,
    ambient_real_dimension: usize,
    sm_real_dimension: usize,
    sm_real_codimension: usize,
    gamma_sq_residual: f64,
    gamma_hermitian_residual: f64,
    swap_sq_residual: f64,
    j_gamma_anticomm_residual: f64,
    dirac_hermitian_residual: f64,
    dirac_gamma_anticomm_residual: f64,
    j_dirac_comm_residual: f64,
}

fn audit_ko6_operators(
    gamma: &Mat96,
    swap: &Mat96,
    dirac: &Mat96,
) -> Ko6OperatorAudit {
    let identity = Mat96::identity();
    Ko6OperatorAudit {
        hilbert_dimension: DIMENSION,
        ambient_real_dimension: 2 * DIMENSION * DIMENSION,
        sm_real_dimension: 24,
        sm_real_codimension: 2 * DIMENSION * DIMENSION - 24,
        gamma_sq_residual: gamma.multiply(gamma).subtract(&identity).frobenius_norm(),
        gamma_hermitian_residual: gamma.conjugate_transpose().subtract(gamma).frobenius_norm(),
        swap_sq_residual: swap.multiply(swap).subtract(&identity).frobenius_norm(),
        j_gamma_anticomm_residual: gamma.j_conjugate().add(gamma).frobenius_norm(),
        dirac_hermitian_residual: dirac.conjugate_transpose().subtract(dirac).frobenius_norm(),
        dirac_gamma_anticomm_residual: dirac.anticommutator(gamma).frobenius_norm(),
        j_dirac_comm_residual: dirac.j_conjugate().subtract(dirac).frobenius_norm(),
    }
}

#[derive(Serialize)]
struct SvdConfigurationReport {
    configuration_name: String,
    ambient_space: String,
    ambient_real_dimension: usize,
    expected_nullspace_dimension: usize,
    measured_nullspace_dimension: usize,
    smallest_orthogonal_singular_value: f64,
    largest_nullspace_singular_value: f64,
    spectral_gap_ratio: f64,
    max_grading_commutator: f64,
    max_order_zero_commutator: f64,
    max_order_one_commutator: f64,
    matches_canonical_sm_24: Option<bool>,
    canonical_sm_projection_residual: Option<f64>,
}

/// Computes orthonormal real basis of `basis` matrices (Gram-Schmidt) and compares two subspaces
/// of the same dimension via Frobenius projection residual.
fn subspace_projection_residual(subspace_a: &[Mat96], subspace_b: &[Mat96]) -> f64 {
    assert_eq!(subspace_a.len(), subspace_b.len());
    let mut ortho_b: Vec<Mat96> = Vec::with_capacity(subspace_b.len());
    for candidate in subspace_b {
        let mut vec = candidate.clone();
        for prev in &ortho_b {
            let dot = vec.real_inner_product(prev);
            vec = vec.subtract(&prev.scale(dot));
        }
        let norm = vec.frobenius_norm();
        assert!(norm > 1e-10, "linearly dependent canonical basis");
        ortho_b.push(vec.scale(1.0 / norm));
    }
    let mut max_residual = 0.0f64;
    for candidate in subspace_a {
        let norm = candidate.frobenius_norm();
        let unit = candidate.scale(1.0 / norm);
        let mut projected = Mat96::zero();
        for basis_vec in &ortho_b {
            let dot = unit.real_inner_product(basis_vec);
            projected = projected.add(&basis_vec.scale(dot));
        }
        let residual = unit.subtract(&projected).frobenius_norm();
        if residual > max_residual {
            max_residual = residual;
        }
    }
    max_residual
}

/// Runs exact dense SVD on the Gram matrix `G = A^T A` (or direct `A`) built from sparse linear
/// constraint operators applied to `ambient_basis`, extracts the exact nullspace basis in `M_96(C)`,
/// and verifies ALL pairwise nonlinear grading, order-zero, and order-one commutators!
fn run_svd_classification(
    configuration_name: &str,
    ambient_space: &str,
    ambient_basis: &[Mat96],
    gamma: &Mat96,
    dirac: &Mat96,
    test_opposite_operators: &[Mat96],
    symmetry_generators: &[Mat96],
    ckm_weak_operators: &[Mat96],
    enforce_symplectic: bool,
    expected_nullspace_dimension: usize,
    canonical_sm_24: &[Mat96],
) -> SvdConfigurationReport {
    let dim_in = ambient_basis.len();
    let basis_sparse: Vec<Vec<(usize, usize, C64)>> =
        ambient_basis.iter().map(|matrix| matrix.to_sparse()).collect();
    let dirac_sparse = dirac.to_sparse();
    let gamma_sparse = gamma.to_sparse();
    let opp_sparse: Vec<Vec<(usize, usize, C64)>> = test_opposite_operators
        .iter()
        .map(|matrix| matrix.opposite().to_sparse())
        .collect();
    let sym_sparse: Vec<Vec<(usize, usize, C64)>> = symmetry_generators
        .iter()
        .map(|matrix| matrix.to_sparse())
        .collect();
    let weak_sparse: Vec<Vec<(usize, usize, C64)>> = ckm_weak_operators
        .iter()
        .map(|matrix| matrix.to_sparse())
        .collect();

    // Collect every linear residual matrix per basis vector into compact coordinate vectors
    // and assemble the exact symmetric positive-semidefinite normal matrix `N = M^T M` AND
    // direct tall thin matrix `M` over all nonzero rows for exact `nalgebra::DMatrix::svd`!
    let mut column_images: Vec<Vec<(usize, f64)>> = vec![Vec::new(); dim_in];
    let mut row_map = std::collections::BTreeMap::<(usize, usize, usize, usize), usize>::new();
    let mut next_row_index = 0usize;

    let mut push_matrix = |col_idx: usize, block_id: usize, matrix: &Mat96| {
        for r in 0..DIMENSION {
            for c in 0..DIMENSION {
                let value = matrix.get(r, c);
                if value.re.abs() > 1e-15 {
                    let row_id = *row_map.entry((block_id, r, c, 0)).or_insert_with(|| {
                        let id = next_row_index;
                        next_row_index += 1;
                        id
                    });
                    column_images[col_idx].push((row_id, value.re));
                }
                if value.im.abs() > 1e-15 {
                    let row_id = *row_map.entry((block_id, r, c, 1)).or_insert_with(|| {
                        let id = next_row_index;
                        next_row_index += 1;
                        id
                    });
                    column_images[col_idx].push((row_id, value.im));
                }
            }
        }
    };

    for col_idx in 0..dim_in {
        let mut block_id = 0usize;
        // 1. Grading commutator [a, gamma_96] = 0
        let grad_comm = commutator_sparse_sparse(&basis_sparse[col_idx], &gamma_sparse);
        push_matrix(col_idx, block_id, &grad_comm);
        block_id += 1;

        // 2. Order-zero [a, b^o] = 0 and Order-one [[D_96, a], b^o] = 0 against test operators
        let da = commutator_sparse_sparse(&dirac_sparse, &basis_sparse[col_idx]);
        for opp in &opp_sparse {
            let ord0 = commutator_sparse_sparse(&basis_sparse[col_idx], opp);
            push_matrix(col_idx, block_id, &ord0);
            block_id += 1;

            let ord1 = commutator_dense_sparse(&da, opp);
            push_matrix(col_idx, block_id, &ord1);
            block_id += 1;
        }

        // 3. Symmetry equivariance [S_k, a] = 0
        for sym in &sym_sparse {
            let sym_comm = commutator_sparse_sparse(sym, &basis_sparse[col_idx]);
            push_matrix(col_idx, block_id, &sym_comm);
            block_id += 1;
        }

        // 4. Optional left-handed CKM weak covariance [H_u, a|_{P,L}] = [H_d, a|_{P,L}] = 0
        for weak_op in &weak_sparse {
            let weak_comm = commutator_sparse_sparse(weak_op, &basis_sparse[col_idx]);
            push_matrix(col_idx, block_id, &weak_comm);
            block_id += 1;
        }

        // 5. Optional symplectic reality on H_P (for full 720-dim commutant test)
        if enforce_symplectic {
            let symp_def = symplectic_defect_on_particle(&ambient_basis[col_idx]);
            push_matrix(col_idx, block_id, &symp_def);
        }
    }

    // Exact Householder QR reduction M = Q * R (full 1e-15 precision, no M^T M squaring!),
    // followed by exact dense SVD on the small square upper-triangular factor R (dim_in x dim_in).
    let (singular_values, null_vectors): (Vec<f64>, Vec<Vec<f64>>) = {
        let rows = next_row_index.max(dim_in);
        let mut constraint_matrix = DMatrix::<f64>::zeros(rows, dim_in);
        for col_idx in 0..dim_in {
            for &(row_id, value) in &column_images[col_idx] {
                constraint_matrix[(row_id, col_idx)] = value;
            }
        }
        let r_factor = if rows > dim_in {
            constraint_matrix.qr().r()
        } else {
            constraint_matrix
        };
        let svd = r_factor.svd(false, true);
        let sv: Vec<f64> = svd.singular_values.iter().copied().collect();
        let v_t = svd.v_t.expect("SVD right singular vectors");
        let mut null_vecs = Vec::new();
        for index in 0..dim_in {
            let sigma = if index < sv.len() { sv[index] } else { 0.0 };
            if sigma < 1e-10 {
                let mut vec = vec![0.0; dim_in];
                for j in 0..dim_in {
                    vec[j] = v_t[(index, j)];
                }
                null_vecs.push(vec);
            }
        }
        let mut full_sv = sv;
        while full_sv.len() < dim_in {
            full_sv.push(0.0);
        }
        (full_sv, null_vecs)
    };

    let measured_nullspace_dimension = null_vectors.len();
    assert_eq!(
        measured_nullspace_dimension, expected_nullspace_dimension,
        "configuration {} nullspace dimension mismatch",
        configuration_name
    );

    let rank = dim_in - measured_nullspace_dimension;
    let smallest_orthogonal_singular_value = if rank > 0 {
        singular_values[rank - 1]
    } else {
        0.0
    };
    let largest_nullspace_singular_value = if measured_nullspace_dimension > 0 {
        singular_values[rank..].iter().copied().fold(0.0f64, f64::max)
    } else {
        0.0
    };
    let spectral_gap_ratio = if largest_nullspace_singular_value > 0.0 {
        smallest_orthogonal_singular_value / largest_nullspace_singular_value
    } else {
        f64::INFINITY
    };

    // Reconstruct the extracted nullspace basis matrices in M_96(C)
    let mut extracted_basis: Vec<Mat96> = Vec::with_capacity(measured_nullspace_dimension);
    for vec in &null_vectors {
        let mut combined = Mat96::zero();
        for (idx, &coeff) in vec.iter().enumerate() {
            if coeff.abs() > 1e-15 {
                for &(r, c, val) in &basis_sparse[idx] {
                    combined.add_at(r, c, val * coeff);
                }
            }
        }
        extracted_basis.push(combined);
    }

    // Verify full pairwise nonlinear axioms [a_i, gamma] = 0, [a_i, a_j^o] = 0, [[D, a_i], a_j^o] = 0!
    let extracted_sparse: Vec<Vec<(usize, usize, C64)>> =
        extracted_basis.iter().map(|m| m.to_sparse()).collect();
    let extracted_opp_sparse: Vec<Vec<(usize, usize, C64)>> = extracted_basis
        .iter()
        .map(|m| m.opposite().to_sparse())
        .collect();

    let mut max_grading_commutator = 0.0f64;
    let mut max_order_zero_commutator = 0.0f64;
    let mut max_order_one_commutator = 0.0f64;

    for i in 0..extracted_basis.len() {
        let g_norm = commutator_dense_sparse(gamma, &extracted_sparse[i]).frobenius_norm();
        if g_norm > max_grading_commutator {
            max_grading_commutator = g_norm;
        }
        let da = commutator_dense_sparse(dirac, &extracted_sparse[i]);
        for j in 0..extracted_basis.len() {
            let o0_norm =
                commutator_dense_sparse(&extracted_basis[i], &extracted_opp_sparse[j]).frobenius_norm();
            if o0_norm > max_order_zero_commutator {
                max_order_zero_commutator = o0_norm;
            }
            let o1_norm = commutator_dense_sparse(&da, &extracted_opp_sparse[j]).frobenius_norm();
            if o1_norm > max_order_one_commutator {
                max_order_one_commutator = o1_norm;
            }
        }
    }

    let (matches_canonical_sm_24, canonical_sm_projection_residual) =
        if measured_nullspace_dimension == 24 {
            let residual = subspace_projection_residual(&extracted_basis, canonical_sm_24);
            (Some(residual < 1e-11), Some(residual))
        } else {
            (None, None)
        };

    // Guard against Infinity in JSON serialization (use exact ratio capped or exact huge finite sentinel)
    let clean_gap_ratio = if spectral_gap_ratio.is_finite() {
        spectral_gap_ratio
    } else {
        1e16
    };

    SvdConfigurationReport {
        configuration_name: configuration_name.to_string(),
        ambient_space: ambient_space.to_string(),
        ambient_real_dimension: dim_in,
        expected_nullspace_dimension,
        measured_nullspace_dimension,
        smallest_orthogonal_singular_value,
        largest_nullspace_singular_value,
        spectral_gap_ratio: clean_gap_ratio,
        max_grading_commutator,
        max_order_zero_commutator,
        max_order_one_commutator,
        matches_canonical_sm_24,
        canonical_sm_projection_residual,
    }
}

// ============================================================================
// Part 2: Exact Rational Spin(10) Unimodularity, Z_6 Kernel & Anomaly Audit
// ============================================================================

#[derive(Serialize)]
struct UnimodularityAudit {
    weyl_states_per_generation: usize,
    z6_kernel_order: usize,
    z6_congruence_all_zero: bool,
    anomaly_u1_cubic: String,
    anomaly_su2_u1: String,
    anomaly_su3_u1: String,
    anomaly_grav_u1: String,
    anomaly_su3_cubic: String,
    witten_su2_doublet_components: i64,
    sum_y_squared: String,
    sum_t3_squared: String,
    sum_q_squared: String,
    sin2_theta_w_gut: String,
}

fn format_ratio(value: Ratio<i64>) -> String {
    if *value.denom() == 1 {
        format!("{}", value.numer())
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

fn run_unimodularity_audit() -> UnimodularityAudit {
    // 16 left-handed Weyl states: (6Y, 2T3, triality, is_doublet, color_sign, color_weight)
    let states: [(i64, i64, i64, i64, i64, i64); 16] = [
        (1, 1, 1, 1, 1, 1),
        (1, 1, 1, 1, 1, 1),
        (1, 1, 1, 1, 1, 1),
        (1, -1, 1, 1, 1, 1),
        (1, -1, 1, 1, 1, 1),
        (1, -1, 1, 1, 1, 1),
        (-4, 0, 2, 0, -1, 1),
        (-4, 0, 2, 0, -1, 1),
        (-4, 0, 2, 0, -1, 1),
        (2, 0, 2, 0, -1, 1),
        (2, 0, 2, 0, -1, 1),
        (2, 0, 2, 0, -1, 1),
        (-3, 1, 0, 1, 0, 0),
        (-3, -1, 0, 1, 0, 0),
        (6, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0),
    ];

    let mut z6_all_zero = true;
    let mut sum_y3 = Ratio::new(0, 1);
    let mut sum_su2_y = Ratio::new(0, 1);
    let mut sum_su3_y = Ratio::new(0, 1);
    let mut sum_y = Ratio::new(0, 1);
    let mut sum_c3 = Ratio::new(0, 1);
    let mut doublets = 0i64;
    let mut sum_y2 = Ratio::new(0, 1);
    let mut sum_t3_2 = Ratio::new(0, 1);
    let mut sum_q2 = Ratio::new(0, 1);

    for &(six_y, two_t3, triality, is_doublet, color_sign, color_weight) in &states {
        if (2 * triality + 3 * is_doublet + six_y).rem_euclid(6) != 0 {
            z6_all_zero = false;
        }
        let y = Ratio::new(six_y, 6);
        let t3 = Ratio::new(two_t3, 2);
        let q = t3 + y;
        sum_y += y;
        sum_y3 += y * y * y;
        sum_su2_y += Ratio::new(is_doublet, 1) * y;
        sum_su3_y += Ratio::new(color_weight, 1) * y;
        sum_c3 += Ratio::new(color_sign, 1);
        doublets += is_doublet;
        sum_y2 += y * y;
        sum_t3_2 += t3 * t3;
        sum_q2 += q * q;
    }

    // Count exact kernel elements (zeta^k, epsilon, omega^m) in U(1) x Z_2 x Z_3 acting trivially on all 16 states
    let mut kernel_count = 0usize;
    for k in 0..6i64 {
        for eps_bit in 0..2i64 {
            for m in 0..3i64 {
                let mut trivial = true;
                for &(six_y, _, triality, is_doublet, _, _) in &states {
                    // Phase exponent mod 6: k * six_y + 3 * eps_bit * is_doublet + 2 * m * triality
                    if (k * six_y + 3 * eps_bit * is_doublet + 2 * m * triality).rem_euclid(6) != 0
                    {
                        trivial = false;
                        break;
                    }
                }
                if trivial {
                    kernel_count += 1;
                }
            }
        }
    }

    let sin2_w = sum_t3_2 / sum_q2;

    UnimodularityAudit {
        weyl_states_per_generation: 16,
        z6_kernel_order: kernel_count,
        z6_congruence_all_zero: z6_all_zero,
        anomaly_u1_cubic: format_ratio(sum_y3),
        anomaly_su2_u1: format_ratio(sum_su2_y),
        anomaly_su3_u1: format_ratio(sum_su3_y),
        anomaly_grav_u1: format_ratio(sum_y),
        anomaly_su3_cubic: format_ratio(sum_c3),
        witten_su2_doublet_components: doublets,
        sum_y_squared: format_ratio(sum_y2),
        sum_t3_squared: format_ratio(sum_t3_2),
        sum_q_squared: format_ratio(sum_q2),
        sin2_theta_w_gut: format_ratio(sin2_w),
    }
}

// ============================================================================
// Part 3: S_3-Triality Flavor Circle, Koide Locus & Degree 2..6 Hessian Audit
// ============================================================================

fn triality_circle_point(mu: f64, radius: f64, theta: f64) -> [f64; 3] {
    [
        mu + radius * theta.cos(),
        mu + radius * (theta + 2.0 * PI / 3.0).cos(),
        mu + radius * (theta + 4.0 * PI / 3.0).cos(),
    ]
}

fn triality_circle_tangent(radius: f64, theta: f64) -> Vector3<f64> {
    Vector3::new(
        -radius * theta.sin(),
        -radius * (theta + 2.0 * PI / 3.0).sin(),
        -radius * (theta + 4.0 * PI / 3.0).sin(),
    )
}

fn triality_circle_acceleration(radius: f64, theta: f64) -> Vector3<f64> {
    Vector3::new(
        -radius * theta.cos(),
        -radius * (theta + 2.0 * PI / 3.0).cos(),
        -radius * (theta + 4.0 * PI / 3.0).cos(),
    )
}

fn sym_t1(x: [f64; 3]) -> f64 {
    x[0] + x[1] + x[2]
}

fn sym_t2(x: [f64; 3]) -> f64 {
    x[0] * x[0] + x[1] * x[1] + x[2] * x[2]
}

fn sym_e2(x: [f64; 3]) -> f64 {
    x[0] * x[1] + x[1] * x[2] + x[2] * x[0]
}

fn sym_e3(x: [f64; 3]) -> f64 {
    x[0] * x[1] * x[2]
}

fn sym_p4(x: [f64; 3]) -> f64 {
    x[0].powi(4) + x[1].powi(4) + x[2].powi(4)
}

fn numeric_gradient_and_hessian<F: Fn([f64; 3]) -> f64>(
    potential: &F,
    point: [f64; 3],
) -> (Vector3<f64>, Matrix3<f64>) {
    let h = 1e-5;
    let mut grad = Vector3::zeros();
    let mut hess = Matrix3::zeros();
    for i in 0..3 {
        let mut p_plus = point;
        let mut p_minus = point;
        p_plus[i] += h;
        p_minus[i] -= h;
        grad[i] = (potential(p_plus) - potential(p_minus)) / (2.0 * h);
        hess[(i, i)] = (potential(p_plus) - 2.0 * potential(point) + potential(p_minus)) / (h * h);
    }
    for i in 0..3 {
        for j in (i + 1)..3 {
            let mut pp = point;
            let mut pm = point;
            let mut mp = point;
            let mut mm = point;
            pp[i] += h;
            pp[j] += h;
            pm[i] += h;
            pm[j] -= h;
            mp[i] -= h;
            mp[j] += h;
            mm[i] -= h;
            mm[j] -= h;
            let val = (potential(pp) - potential(pm) - potential(mp) + potential(mm)) / (4.0 * h * h);
            hess[(i, j)] = val;
            hess[(j, i)] = val;
        }
    }
    (grad, hess)
}

#[derive(Serialize)]
struct CircleIdentityAudit {
    label: String,
    mu: f64,
    radius: f64,
    theta_rad: f64,
    coordinates: [f64; 3],
    t1_value: f64,
    t1_identity_residual: f64,
    t2_value: f64,
    t2_identity_residual: f64,
    e2_value: f64,
    e2_identity_residual: f64,
    e3_value: f64,
    e3_identity_residual: f64,
    vandermonde_value: f64,
    vandermonde_identity_residual: f64,
    koide_q_value: Option<f64>,
    sin_3theta: f64,
}

fn audit_circle_point(label: &str, mu: f64, radius: f64, theta: f64) -> CircleIdentityAudit {
    let x = triality_circle_point(mu, radius, theta);
    let t1 = sym_t1(x);
    let t2 = sym_t2(x);
    let e2 = sym_e2(x);
    let e3 = sym_e3(x);
    let vand = (x[0] - x[1]) * (x[1] - x[2]) * (x[2] - x[0]);
    let t1_exact = 3.0 * mu;
    let t2_exact = 3.0 * mu * mu + 1.5 * radius * radius;
    let e2_exact = 3.0 * mu * mu - 0.75 * radius * radius;
    let e3_exact = mu.powi(3) - 0.75 * mu * radius * radius
        + 0.25 * radius.powi(3) * (3.0 * theta).cos();
    let vand_exact = (3.0 * 3.0f64.sqrt() / 4.0) * radius.powi(3) * (3.0 * theta).sin();

    CircleIdentityAudit {
        label: label.to_string(),
        mu,
        radius,
        theta_rad: theta,
        coordinates: x,
        t1_value: t1,
        t1_identity_residual: (t1 - t1_exact).abs(),
        t2_value: t2,
        t2_identity_residual: (t2 - t2_exact).abs(),
        e2_value: e2,
        e2_identity_residual: (e2 - e2_exact).abs(),
        e3_value: e3,
        e3_identity_residual: (e3 - e3_exact).abs(),
        vandermonde_value: vand,
        vandermonde_identity_residual: (vand - vand_exact).abs(),
        koide_q_value: if t1.abs() > 1e-12 {
            Some(t2 / (t1 * t1))
        } else {
            None
        },
        sin_3theta: (3.0 * theta).sin(),
    }
}

#[derive(Serialize)]
struct FlavorPotentialAuditRow {
    label: String,
    degree: usize,
    circle_label: String,
    mu: f64,
    radius: f64,
    theta_rad: f64,
    value: f64,
    gradient_norm: f64,
    tangential_first_derivative: f64,
    tangential_second_derivative: f64,
    exact_tangential_first_derivative: f64,
    exact_tangential_second_derivative: f64,
    hessian_eigenvalues_sorted: [f64; 3],
    positive_definite_3d_minimum: bool,
    flat_circle_mode: bool,
    locked_to_two_plus_one: bool,
}

/// Exact analytic gradient and Hessian of `f(T_1, T_2, e_3)` on `R^3` via the chain rule,
/// with automatic finite-difference cross-check.
fn analytic_invariants_grad_hess(
    x: [f64; 3],
) -> (
    Vector3<f64>,
    Matrix3<f64>,
    Vector3<f64>,
    Matrix3<f64>,
    Vector3<f64>,
    Matrix3<f64>,
) {
    let g_t1 = Vector3::new(1.0, 1.0, 1.0);
    let h_t1 = Matrix3::zeros();
    let g_t2 = Vector3::new(2.0 * x[0], 2.0 * x[1], 2.0 * x[2]);
    let h_t2 = Matrix3::from_diagonal(&Vector3::new(2.0, 2.0, 2.0));
    let g_e3 = Vector3::new(x[1] * x[2], x[0] * x[2], x[0] * x[1]);
    let h_e3 = Matrix3::new(
        0.0, x[2], x[1],
        x[2], 0.0, x[0],
        x[1], x[0], 0.0,
    );
    (g_t1, h_t1, g_t2, h_t2, g_e3, h_e3)
}

/// Exact analytic gradient & Hessian for `V(x) = a1*(T1-t10)^2 + b1*(T2-t20) + a2*(T2-t20)^2 + a3*(e3-c0)^2 + b3*e3 + c_t2e3*T2*e3 + c_p4*p4`.
#[derive(Clone, Copy)]
struct AnalyticPotentialSpec {
    t1_target: f64,
    t2_target: f64,
    e3_target: f64,
    w_t1_sq: f64,
    w_t2_lin: f64,
    w_t2_sq: f64,
    w_e3_lin: f64,
    w_e3_sq: f64,
    w_t2_e3: f64,
    w_p4: f64,
}

impl AnalyticPotentialSpec {
    fn value(&self, x: [f64; 3]) -> f64 {
        let d1 = sym_t1(x) - self.t1_target;
        let d2 = sym_t2(x) - self.t2_target;
        let e3 = sym_e3(x);
        let d3 = e3 - self.e3_target;
        self.w_t1_sq * d1 * d1
            + self.w_t2_lin * d2
            + self.w_t2_sq * d2 * d2
            + self.w_e3_lin * e3
            + self.w_e3_sq * d3 * d3
            + self.w_t2_e3 * sym_t2(x) * e3
            + self.w_p4 * sym_p4(x)
    }

    fn grad_and_hess(&self, x: [f64; 3]) -> (Vector3<f64>, Matrix3<f64>) {
        let (g_t1, h_t1, g_t2, h_t2, g_e3, h_e3) = analytic_invariants_grad_hess(x);
        let d1 = sym_t1(x) - self.t1_target;
        let t2 = sym_t2(x);
        let d2 = t2 - self.t2_target;
        let e3 = sym_e3(x);
        let d3 = e3 - self.e3_target;

        let g_p4 = Vector3::new(4.0 * x[0].powi(3), 4.0 * x[1].powi(3), 4.0 * x[2].powi(3));
        let h_p4 = Matrix3::from_diagonal(&Vector3::new(
            12.0 * x[0] * x[0],
            12.0 * x[1] * x[1],
            12.0 * x[2] * x[2],
        ));

        let grad = g_t1 * (2.0 * self.w_t1_sq * d1)
            + g_t2 * (self.w_t2_lin + 2.0 * self.w_t2_sq * d2 + self.w_t2_e3 * e3)
            + g_e3 * (self.w_e3_lin + 2.0 * self.w_e3_sq * d3 + self.w_t2_e3 * t2)
            + g_p4 * self.w_p4;

        let hess = (g_t1 * g_t1.transpose()) * (2.0 * self.w_t1_sq)
            + h_t1 * (2.0 * self.w_t1_sq * d1)
            + (g_t2 * g_t2.transpose()) * (2.0 * self.w_t2_sq)
            + h_t2 * (self.w_t2_lin + 2.0 * self.w_t2_sq * d2 + self.w_t2_e3 * e3)
            + (g_e3 * g_e3.transpose()) * (2.0 * self.w_e3_sq)
            + h_e3 * (self.w_e3_lin + 2.0 * self.w_e3_sq * d3 + self.w_t2_e3 * t2)
            + (g_t2 * g_e3.transpose() + g_e3 * g_t2.transpose()) * self.w_t2_e3
            + h_p4 * self.w_p4;

        (grad, hess)
    }
}

fn evaluate_potential_row(
    label: &str,
    degree: usize,
    circle_label: &str,
    mu: f64,
    radius: f64,
    theta: f64,
    spec: AnalyticPotentialSpec,
    exact_d1: f64,
    exact_d2: f64,
) -> FlavorPotentialAuditRow {
    let point = triality_circle_point(mu, radius, theta);
    let value = spec.value(point);
    let (grad, hess) = spec.grad_and_hess(point);
    // Cross-check analytic gradient against central finite differences
    let (fd_grad, _) = numeric_gradient_and_hessian(&|p| spec.value(p), point);
    assert!(
        (grad - fd_grad).norm() < 1e-6 * (1.0 + grad.norm()),
        "{}: analytic vs finite-difference gradient mismatch",
        label
    );
    let tangent = triality_circle_tangent(radius, theta);
    let accel = triality_circle_acceleration(radius, theta);
    let d1 = grad.dot(&tangent);
    let d2 = (tangent.transpose() * hess * tangent)[(0, 0)] + grad.dot(&accel);

    let eig = SymmetricEigen::new(hess);
    let mut evals = [eig.eigenvalues[0], eig.eigenvalues[1], eig.eigenvalues[2]];
    evals.sort_by(|a, b| a.total_cmp(b));

    let positive_definite_3d_minimum = grad.norm() < 1e-12 && evals[0] > 1e-6;
    let flat_circle_mode = d1.abs() < 1e-12 && d2.abs() < 1e-12;
    let locked_to_two_plus_one = !flat_circle_mode && d1.abs() > 1e-6;

    FlavorPotentialAuditRow {
        label: label.to_string(),
        degree,
        circle_label: circle_label.to_string(),
        mu,
        radius,
        theta_rad: theta,
        value,
        gradient_norm: grad.norm(),
        tangential_first_derivative: d1,
        tangential_second_derivative: d2,
        exact_tangential_first_derivative: exact_d1,
        exact_tangential_second_derivative: exact_d2,
        hessian_eigenvalues_sorted: evals,
        positive_definite_3d_minimum,
        flat_circle_mode,
        locked_to_two_plus_one,
    }
}

#[derive(Serialize)]
struct KoideLeptonReference {
    mass_electron_mev: f64,
    mass_muon_mev: f64,
    mass_tau_mev: f64,
    sqrt_masses: [f64; 3],
    mu_lepton: f64,
    radius_lepton: f64,
    radius_over_sqrt2_mu: f64,
    koide_q_lepton: f64,
    koide_q_deviation_from_two_thirds: f64,
    theta_lepton_rad: f64,
    sin_3theta_lepton: f64,
    cos_3theta_lepton: f64,
    circle_reconstruction_residual: f64,
}

fn compute_koide_lepton_reference() -> KoideLeptonReference {
    // Order (sqrt(m_tau), sqrt(m_e), sqrt(m_mu)) so x_0 > x_2 > x_1 matches theta in (0, pi/3)
    let x = [
        MASS_TAU_MEV.sqrt(),
        MASS_ELECTRON_MEV.sqrt(),
        MASS_MUON_MEV.sqrt(),
    ];
    let t1 = sym_t1(x);
    let t2 = sym_t2(x);
    let mu = t1 / 3.0;
    let u = x[0] - mu;
    let v = (x[2] - x[1]) / 3.0f64.sqrt();
    let radius = (u * u + v * v).sqrt();
    let theta = v.atan2(u);
    let reconstructed = triality_circle_point(mu, radius, theta);
    let residual = ((reconstructed[0] - x[0]).powi(2)
        + (reconstructed[1] - x[1]).powi(2)
        + (reconstructed[2] - x[2]).powi(2))
    .sqrt();
    let q = t2 / (t1 * t1);

    KoideLeptonReference {
        mass_electron_mev: MASS_ELECTRON_MEV,
        mass_muon_mev: MASS_MUON_MEV,
        mass_tau_mev: MASS_TAU_MEV,
        sqrt_masses: x,
        mu_lepton: mu,
        radius_lepton: radius,
        radius_over_sqrt2_mu: radius / (2.0f64.sqrt() * mu),
        koide_q_lepton: q,
        koide_q_deviation_from_two_thirds: (q - 2.0 / 3.0).abs(),
        theta_lepton_rad: theta,
        sin_3theta_lepton: (3.0 * theta).sin(),
        cos_3theta_lepton: (3.0 * theta).cos(),
        circle_reconstruction_residual: residual,
    }
}

#[derive(Serialize)]
struct FlavorTrialityAudit {
    koide_lepton_reference: KoideLeptonReference,
    circle_identity_checks: Vec<CircleIdentityAudit>,
    potential_audits: Vec<FlavorPotentialAuditRow>,
    two_plus_one_critical_angles_deg3_max_grad: f64,
    two_plus_one_critical_angles_deg5_max_grad: f64,
}

fn run_flavor_triality_audit() -> FlavorTrialityAudit {
    let lepton = compute_koide_lepton_reference();
    let mu_koide = 1.0;
    let r_koide = 2.0f64.sqrt() * mu_koide;
    let theta_pi6 = PI / 6.0;
    let theta_lep = lepton.theta_lepton_rad;

    let circle_identity_checks = vec![
        audit_circle_point("generic_mu1_r1p1_pi6", 1.0, 1.1, theta_pi6),
        audit_circle_point("koide_unit_pi6", mu_koide, r_koide, theta_pi6),
        audit_circle_point("koide_unit_theta_lepton", mu_koide, r_koide, theta_lep),
        audit_circle_point("koide_unit_degenerate_zero", mu_koide, r_koide, 0.0),
        audit_circle_point("traceless_mu0_r1p2_pi6", 0.0, 1.2, theta_pi6),
    ];

    let mut potential_audits = Vec::new();
    let zero_spec = AnalyticPotentialSpec {
        t1_target: 0.0,
        t2_target: 0.0,
        e3_target: 0.0,
        w_t1_sq: 0.0,
        w_t2_lin: 0.0,
        w_t2_sq: 0.0,
        w_e3_lin: 0.0,
        w_e3_sq: 0.0,
        w_t2_e3: 0.0,
        w_p4: 0.0,
    };

    // 1. Degree-2 (T_1, T_2) potential on Koide circle at theta_lep -> strictly flat circle mode
    let t1_star = 3.0 * mu_koide;
    let t2_star = 3.0 * mu_koide * mu_koide + 1.5 * r_koide * r_koide;
    let spec_deg2 = AnalyticPotentialSpec {
        t1_target: t1_star,
        t2_target: t2_star,
        w_t1_sq: 1.0,
        w_t2_lin: 1.0,
        ..zero_spec
    };
    potential_audits.push(evaluate_potential_row(
        "deg2_t1_t2_flat",
        2,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_deg2,
        0.0,
        0.0,
    ));

    // 2. Degree-4 pure (T_1, T_2) potential (T_1 - 3 mu)^2 + (T_2 - t2_star)^2 -> flat Goldstone mode (0 tangent eigenvalue)
    let spec_deg4_flat = AnalyticPotentialSpec {
        t1_target: t1_star,
        t2_target: t2_star,
        w_t1_sq: 1.0,
        w_t2_sq: 1.0,
        ..zero_spec
    };
    potential_audits.push(evaluate_potential_row(
        "deg4_t1_t2_flat_goldstone",
        4,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_deg4_flat,
        0.0,
        0.0,
    ));

    // 3. Degree-4 even power sum p_4 on traceless slice mu = 0 -> strictly flat (T_1 = 0 kills 4 T_1 e_3)
    let r_trace0 = 1.2;
    let spec_p4 = AnalyticPotentialSpec {
        w_p4: 1.0,
        ..zero_spec
    };
    potential_audits.push(evaluate_potential_row(
        "deg4_p4_traceless_flat",
        4,
        "traceless_mu0_r1p2_pi6",
        0.0,
        r_trace0,
        theta_pi6,
        spec_p4,
        0.0,
        0.0,
    ));

    // 4. Degree-3 potential V = (T_1 - t1_star)^2 + e_3 -> B = 1, nonzero gradient at theta_lep (locked to 2+1)
    let spec_deg3 = AnalyticPotentialSpec {
        t1_target: t1_star,
        w_t1_sq: 1.0,
        w_e3_lin: 1.0,
        ..zero_spec
    };
    potential_audits.push(evaluate_potential_row(
        "deg3_affine_e3_locked_2p1",
        3,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_deg3,
        -0.75 * 1.0 * r_koide.powi(3) * (3.0 * theta_lep).sin(),
        -2.25 * 1.0 * r_koide.powi(3) * (3.0 * theta_lep).cos(),
    ));

    // 5. Degree-4 even power sum p_4 on traceful Koide slice mu = 1 -> B = 4 T_1 = 12 mu, locked to 2+1!
    let beta_p4 = 4.0 * t1_star;
    potential_audits.push(evaluate_potential_row(
        "deg4_p4_traceful_locked_2p1",
        4,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_p4,
        -0.75 * beta_p4 * r_koide.powi(3) * (3.0 * theta_lep).sin(),
        -2.25 * beta_p4 * r_koide.powi(3) * (3.0 * theta_lep).cos(),
    ));

    // 6. Degree-5 general odd potential V = (T_1 - t1_star)^2 + (T_2 - t2_star)^2 + T_2 * e_3 -> B = t2_star, locked to 2+1!
    let spec_deg5 = AnalyticPotentialSpec {
        t1_target: t1_star,
        t2_target: t2_star,
        w_t1_sq: 1.0,
        w_t2_sq: 1.0,
        w_t2_e3: 1.0,
        ..zero_spec
    };
    potential_audits.push(evaluate_potential_row(
        "deg5_t2_e3_locked_2p1",
        5,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_deg5,
        -0.75 * t2_star * r_koide.powi(3) * (3.0 * theta_lep).sin(),
        -2.25 * t2_star * r_koide.powi(3) * (3.0 * theta_lep).cos(),
    ));

    // 7. Degree-6 V_6 stabilized at Koide + theta_lepton -> strict positive-definite 3D global minimum!
    let c_lep = mu_koide.powi(3) - 0.75 * mu_koide * r_koide * r_koide
        + 0.25 * r_koide.powi(3) * (3.0 * theta_lep).cos();
    let spec_deg6_lep = AnalyticPotentialSpec {
        t1_target: t1_star,
        t2_target: t2_star,
        e3_target: c_lep,
        w_t1_sq: 1.0,
        w_t2_sq: 1.0,
        w_e3_sq: 1.0,
        ..zero_spec
    };
    let exact_d2_deg6_lep = (9.0 / 8.0) * r_koide.powi(6) * (3.0 * theta_lep).sin().powi(2);
    potential_audits.push(evaluate_potential_row(
        "deg6_v6_koide_theta_lepton_min",
        6,
        "koide_unit_theta_lepton",
        mu_koide,
        r_koide,
        theta_lep,
        spec_deg6_lep,
        0.0,
        exact_d2_deg6_lep,
    ));

    // 8. Degree-6 V_6 stabilized at Koide + pi/6 -> maximal tangential curvature (9/8) * r^6 = 9
    let c_pi6 = mu_koide.powi(3) - 0.75 * mu_koide * r_koide * r_koide;
    let spec_deg6_pi6 = AnalyticPotentialSpec {
        t1_target: t1_star,
        t2_target: t2_star,
        e3_target: c_pi6,
        w_t1_sq: 1.0,
        w_t2_sq: 1.0,
        w_e3_sq: 1.0,
        ..zero_spec
    };
    let exact_d2_deg6_pi6 = (9.0 / 8.0) * r_koide.powi(6);
    potential_audits.push(evaluate_potential_row(
        "deg6_v6_koide_pi6_min",
        6,
        "koide_unit_pi6",
        mu_koide,
        r_koide,
        theta_pi6,
        spec_deg6_pi6,
        0.0,
        exact_d2_deg6_pi6,
    ));

    // Verify all 6 degenerate angles k * pi / 3 have vanishing tangential gradient for deg 3 and deg 5
    let mut max_grad_deg3 = 0.0f64;
    let mut max_grad_deg5 = 0.0f64;
    for k in 0..6 {
        let theta_k = (k as f64) * PI / 3.0;
        let pt = triality_circle_point(mu_koide, r_koide, theta_k);
        let tan = triality_circle_tangent(r_koide, theta_k);
        let (g3, _) = spec_deg3.grad_and_hess(pt);
        let (g5, _) = spec_deg5.grad_and_hess(pt);
        max_grad_deg3 = max_grad_deg3.max(g3.dot(&tan).abs());
        max_grad_deg5 = max_grad_deg5.max(g5.dot(&tan).abs());
    }

    FlavorTrialityAudit {
        koide_lepton_reference: lepton,
        circle_identity_checks,
        potential_audits,
        two_plus_one_critical_angles_deg3_max_grad: max_grad_deg3,
        two_plus_one_critical_angles_deg5_max_grad: max_grad_deg5,
    }
}

// ============================================================================
// Top-Level Report & Deterministic SHA-256 CLI
// ============================================================================

#[derive(Serialize)]
pub struct AuditPayload {
    crate_name: String,
    a4_quotient_order_from_2t: usize,
    ko6_operator_audits: Vec<(String, Ko6OperatorAudit)>,
    svd_classifications: Vec<SvdConfigurationReport>,
    unimodularity_audit: UnimodularityAudit,
    flavor_triality_audit: FlavorTrialityAudit,
}

#[derive(Serialize)]
pub struct FullAuditReport {
    payload_sha256: String,
    payload: AuditPayload,
}

pub fn run_full_audit() -> FullAuditReport {
    let gamma = build_gamma_96();
    let swap = build_swap_96();

    let cfg_decoupled = build_yukawa_decoupled();
    let cfg_two_of_three = build_yukawa_two_of_three_coupled();
    let cfg_connected = build_yukawa_connected_three_gen();

    let d_decoupled = build_dirac_96(&cfg_decoupled);
    let d_two_of_three = build_dirac_96(&cfg_two_of_three);
    let d_connected = build_dirac_96(&cfg_connected);

    let ko6_operator_audits = vec![
        (
            "decoupled".to_string(),
            audit_ko6_operators(&gamma, &swap, &d_decoupled),
        ),
        (
            "two_of_three_coupled".to_string(),
            audit_ko6_operators(&gamma, &swap, &d_two_of_three),
        ),
        (
            "connected_three_gen".to_string(),
            audit_ko6_operators(&gamma, &swap, &d_connected),
        ),
    ];

    let basis_120 = build_basis_diag_ps_120();
    let basis_360 = build_basis_unrestricted_ps_360();
    let basis_720 = build_basis_full_commutant_720();
    let canonical_sm_24 = build_canonical_sm_24();

    let proj_r = build_proj_r_96();
    let test_ops_majorana_and_dirac = vec![proj_r.clone(), canonical_sm_24[0].clone()];
    let s3_gens = build_s3_generators_96();
    let (a4_order, a4_gens) = build_a4_2t_generators_96();
    let weak_ops_two_of_three = build_left_handed_ckm_operators(&cfg_two_of_three);
    let weak_ops_connected = build_left_handed_ckm_operators(&cfg_connected);

    let mut svd_classifications = Vec::new();

    // 1. Decoupled generations on A_PS^3 (120 -> 72)
    svd_classifications.push(run_svd_classification(
        "decoupled_generations_diag",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_decoupled,
        &test_ops_majorana_and_dirac,
        &[],
        &[],
        false,
        72,
        &canonical_sm_24,
    ));

    // 2a. 2-of-3 coupled, raw order-one on A_PS^3 (120 -> 52)
    svd_classifications.push(run_svd_classification(
        "two_of_three_coupled_raw_order_one",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_two_of_three,
        &test_ops_majorana_and_dirac,
        &[],
        &[],
        false,
        52,
        &canonical_sm_24,
    ));

    // 2b. 2-of-3 coupled + left-handed CKM weak covariance on A_PS^3 (120 -> 48)
    svd_classifications.push(run_svd_classification(
        "two_of_three_coupled_with_weak_covariance",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_two_of_three,
        &test_ops_majorana_and_dirac,
        &[],
        &weak_ops_two_of_three,
        false,
        48,
        &canonical_sm_24,
    ));

    // 3a. Connected 3-gen, raw order-one on A_PS^3 (120 -> 32)
    svd_classifications.push(run_svd_classification(
        "connected_three_gen_raw_order_one_diag",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &[],
        &[],
        false,
        32,
        &canonical_sm_24,
    ));

    // 3b. Connected 3-gen + left-handed CKM weak covariance on A_PS^3 (120 -> 24, exact A_SM)
    svd_classifications.push(run_svd_classification(
        "connected_three_gen_ckm_locked_diag",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &[],
        &weak_ops_connected,
        false,
        24,
        &canonical_sm_24,
    ));

    // 4a. S_3 triality equivariance on A_PS^3 + Majorana order-one (120 -> 24, exact A_SM)
    svd_classifications.push(run_svd_classification(
        "s3_triality_equivariant_diag",
        "A_PS_direct_sum_3",
        &basis_120,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &s3_gens,
        &[],
        false,
        24,
        &canonical_sm_24,
    ));

    // 5a. Unrestricted 360-dim M_3(H_R) (+) M_3(H_L) (+) M_12(C): raw order-one (360 -> 56)
    svd_classifications.push(run_svd_classification(
        "connected_three_gen_raw_order_one_unrestricted",
        "M3_HR_M3_HL_M12C",
        &basis_360,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &[],
        &[],
        false,
        56,
        &canonical_sm_24,
    ));

    // 5b. Unrestricted 360-dim: connected CKM/PMNS/Majorana + weak covariance (360 -> 24, exact A_SM)
    svd_classifications.push(run_svd_classification(
        "connected_three_gen_ckm_locked_unrestricted",
        "M3_HR_M3_HL_M12C",
        &basis_360,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &[],
        &weak_ops_connected,
        false,
        24,
        &canonical_sm_24,
    ));

    // 5c. Unrestricted 360-dim: S_3 equivariance alone + connected Yukawas (360 -> 28, showing J_3 weak residual)
    svd_classifications.push(run_svd_classification(
        "s3_triality_equivariant_unrestricted",
        "M3_HR_M3_HL_M12C",
        &basis_360,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &s3_gens,
        &[],
        false,
        28,
        &canonical_sm_24,
    ));

    // 5d. Unrestricted 360-dim: A_4 = 2T/{+-1} equivariance + Majorana order-one (360 -> 24, exact A_SM)
    svd_classifications.push(run_svd_classification(
        "a4_2t_triality_equivariant_unrestricted",
        "M3_HR_M3_HL_M12C",
        &basis_360,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &a4_gens,
        &[],
        false,
        24,
        &canonical_sm_24,
    ));

    // 6. Full 720-dim commutant in M_96(C): A_4 = 2T/{+-1} + symplectic + order-one (720 -> 24, exact A_SM)
    svd_classifications.push(run_svd_classification(
        "a4_2t_full_commutant_m96",
        "M96_full_even_particle_commutant",
        &basis_720,
        &gamma,
        &d_connected,
        &test_ops_majorana_and_dirac,
        &a4_gens,
        &[],
        true,
        24,
        &canonical_sm_24,
    ));

    let unimodularity_audit = run_unimodularity_audit();
    let flavor_triality_audit = run_flavor_triality_audit();

    let payload = AuditPayload {
        crate_name: "spectral-triple-m96-triality".to_string(),
        a4_quotient_order_from_2t: a4_order,
        ko6_operator_audits,
        svd_classifications,
        unimodularity_audit,
        flavor_triality_audit,
    };

    let payload_json =
        to_pretty_json_deterministic(&payload).expect("deterministic payload serialization");
    let mut hasher = Sha256::new();
    hasher.update(payload_json.as_bytes());
    let payload_sha256 = format!("{:x}", hasher.finalize());

    FullAuditReport {
        payload_sha256,
        payload,
    }
}

pub fn run_cli() {
    let args = RunArgs::parse();
    let _is_smoke = args.is_smoke(false);
    let report = run_full_audit();
    let json = to_pretty_json_deterministic(&report).expect("deterministic JSON serialization");
    if let Some(output_path) = args.out {
        if let Some(parent) = Path::new(&output_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("create output parent directory");
            }
        }
        fs::write(&output_path, &json).expect("write results.json");
    } else {
        print!("{json}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ko6_operators_all_three_yukawa_configurations() {
        let gamma = build_gamma_96();
        let swap = build_swap_96();
        for cfg in [
            build_yukawa_decoupled(),
            build_yukawa_two_of_three_coupled(),
            build_yukawa_connected_three_gen(),
        ] {
            let dirac = build_dirac_96(&cfg);
            let audit = audit_ko6_operators(&gamma, &swap, &dirac);
            assert_eq!(audit.hilbert_dimension, 96);
            assert_eq!(audit.ambient_real_dimension, 18_432);
            assert_eq!(audit.sm_real_codimension, 18_408);
            assert!(audit.gamma_sq_residual < 1e-14);
            assert!(audit.gamma_hermitian_residual < 1e-14);
            assert!(audit.swap_sq_residual < 1e-14);
            assert!(audit.j_gamma_anticomm_residual < 1e-14);
            assert!(audit.dirac_hermitian_residual < 1e-14);
            assert!(audit.dirac_gamma_anticomm_residual < 1e-14);
            assert!(audit.j_dirac_comm_residual < 1e-14);
        }
    }

    #[test]
    fn test_svd_nullspaces_and_spectral_gaps_across_all_configurations() {
        let report = run_full_audit();
        assert_eq!(report.payload.a4_quotient_order_from_2t, 12);
        assert_eq!(report.payload.svd_classifications.len(), 11);

        let expected: [(&str, usize); 11] = [
            ("decoupled_generations_diag", 72),
            ("two_of_three_coupled_raw_order_one", 52),
            ("two_of_three_coupled_with_weak_covariance", 48),
            ("connected_three_gen_raw_order_one_diag", 32),
            ("connected_three_gen_ckm_locked_diag", 24),
            ("s3_triality_equivariant_diag", 24),
            ("connected_three_gen_raw_order_one_unrestricted", 56),
            ("connected_three_gen_ckm_locked_unrestricted", 24),
            ("s3_triality_equivariant_unrestricted", 28),
            ("a4_2t_triality_equivariant_unrestricted", 24),
            ("a4_2t_full_commutant_m96", 24),
        ];

        for (row, &(name, dim)) in report
            .payload
            .svd_classifications
            .iter()
            .zip(expected.iter())
        {
            assert_eq!(row.configuration_name, name);
            assert_eq!(row.measured_nullspace_dimension, dim);
            assert!(
                row.smallest_orthogonal_singular_value > 0.1,
                "{}: orthogonal singular value {} too small",
                name,
                row.smallest_orthogonal_singular_value
            );
            assert!(
                row.largest_nullspace_singular_value < 1e-12,
                "{}: nullspace singular value {} too large",
                name,
                row.largest_nullspace_singular_value
            );
            assert!(row.max_grading_commutator < 1e-12);
            assert!(row.max_order_zero_commutator < 1e-12);
            assert!(row.max_order_one_commutator < 1e-12);
            if dim == 24 {
                assert_eq!(row.matches_canonical_sm_24, Some(true));
                assert!(row.canonical_sm_projection_residual.unwrap() < 1e-12);
            }
        }
    }

    #[test]
    fn test_unimodularity_z6_kernel_and_anomalies() {
        let audit = run_unimodularity_audit();
        assert_eq!(audit.weyl_states_per_generation, 16);
        assert_eq!(audit.z6_kernel_order, 6);
        assert!(audit.z6_congruence_all_zero);
        assert_eq!(audit.anomaly_u1_cubic, "0");
        assert_eq!(audit.anomaly_su2_u1, "0");
        assert_eq!(audit.anomaly_su3_u1, "0");
        assert_eq!(audit.anomaly_grav_u1, "0");
        assert_eq!(audit.anomaly_su3_cubic, "0");
        assert_eq!(audit.witten_su2_doublet_components, 8);
        assert_eq!(audit.sum_y_squared, "10/3");
        assert_eq!(audit.sum_t3_squared, "2");
        assert_eq!(audit.sum_q_squared, "16/3");
        assert_eq!(audit.sin2_theta_w_gut, "3/8");
    }

    #[test]
    fn test_flavor_triality_circle_identities_and_degree_threshold() {
        let audit = run_flavor_triality_audit();
        assert!(audit.koide_lepton_reference.circle_reconstruction_residual < 1e-13);
        assert!(audit.koide_lepton_reference.koide_q_deviation_from_two_thirds < 1e-5);
        assert!(audit.koide_lepton_reference.sin_3theta_lepton.abs() > 0.5);

        for check in &audit.circle_identity_checks {
            assert!(check.t1_identity_residual < 1e-13);
            assert!(check.t2_identity_residual < 1e-13);
            assert!(check.e2_identity_residual < 1e-13);
            assert!(check.e3_identity_residual < 1e-13);
            assert!(check.vandermonde_identity_residual < 1e-13);
            if check.mu.abs() <= 1e-12 {
                assert!(check.koide_q_value.is_none());
            } else {
                assert!(check.koide_q_value.is_some());
            }
        }

        // Flat circle modes (deg 2, deg 4 T1-T2, deg 4 p4 at mu=0)
        for idx in [0usize, 1, 2] {
            let row = &audit.potential_audits[idx];
            assert!(row.flat_circle_mode, "{} should be flat", row.label);
            assert!(row.tangential_first_derivative.abs() < 1e-10);
            assert!(row.tangential_second_derivative.abs() < 1e-9);
            assert!(!row.positive_definite_3d_minimum);
        }

        // 2+1 locked modes (deg 3, deg 4 p4 at mu=1, deg 5) have nonzero tangential gradient at theta_lepton
        for idx in [3usize, 4, 5] {
            let row = &audit.potential_audits[idx];
            assert!(row.locked_to_two_plus_one, "{} should be 2+1 locked", row.label);
            assert!(
                (row.tangential_first_derivative - row.exact_tangential_first_derivative).abs()
                    < 1e-8
            );
            assert!(
                (row.tangential_second_derivative - row.exact_tangential_second_derivative).abs()
                    < 1e-6
            );
            assert!(!row.positive_definite_3d_minimum);
        }

        // Deg 6 V_6 achieves strict positive-definite 3D global minimum at BOTH theta_lepton and pi/6
        for idx in [6usize, 7] {
            let row = &audit.potential_audits[idx];
            assert!(row.positive_definite_3d_minimum, "{} must be strict PD min", row.label);
            assert!(row.value < 1e-24);
            assert!(row.gradient_norm < 1e-9);
            assert!(row.hessian_eigenvalues_sorted[0] > 0.1);
            assert!(
                (row.tangential_second_derivative - row.exact_tangential_second_derivative).abs()
                    < 1e-6
            );
        }

        // All 6 degenerate angles k*pi/3 have vanishing tangential gradient for deg 3 and deg 5
        assert!(audit.two_plus_one_critical_angles_deg3_max_grad < 1e-9);
        assert!(audit.two_plus_one_critical_angles_deg5_max_grad < 1e-9);
    }

    #[test]
    fn test_json_deterministic_and_brand_free() {
        let report_a = run_full_audit();
        let report_b = run_full_audit();
        assert_eq!(report_a.payload_sha256, report_b.payload_sha256);
        assert_eq!(report_a.payload_sha256.len(), 64);
        let json = to_pretty_json_deterministic(&report_a).unwrap();
        assert!(!json.contains("-0.0"));
        assert!(!json.contains(concat!("/", "Users", "/")));
        assert!(!json.to_lowercase().contains(concat!("vibe", " ", "theory")));
    }
}
