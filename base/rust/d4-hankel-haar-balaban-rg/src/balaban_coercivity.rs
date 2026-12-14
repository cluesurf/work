//! Pillar 3: Curved-background `A_bg != 0` 4D `D_4` versus `Z^4` Balaban RG coercivity across full
//! `k != 0` acoustic-optical Bloch modes, exact Balaban Schur complements `H_eff = H_cc - H_cf H_ff^{-1} H_fc`,
//! exact nonlinear `SU(2)` magnetic-Bloch Wilson Hessian verification (`D_cov^* F_bg = 0`), broken-gauge
//! (`alpha_gf = 0`) zero-mode controls, and large-field paramagnetic instability negative controls.

use base::d4::{d4_pos_roots_12, dot4_i32};
use base::linalg::hermitian_eigenvalues;
use nalgebra::{Complex, DMatrix};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::PI;

type C64 = Complex<f64>;

/// Primitive basis of `D_4 = {x in Z^4 : sum x_i = 0 (mod 2)}`.
const D4_BASIS: [[i32; 4]; 4] = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 1, -1, 0],
    [0, 0, 1, -1],
];

/// Converts integer `D_4` lattice vector `x` into its unique integer coordinates in `D4_BASIS`.
fn d4_to_basis_coords(x: [i32; 4]) -> [i32; 4] {
    // Solve sum_mu c_mu * b_mu = x:
    //   x3 = -c3            => c3 = -x3
    //   x2 = -c2 + c3       => c2 = c3 - x2 = -x2 - x3
    //   x0 = c0 + c1, x1 = c0 - c1 + c2
    //   => 2 c0 = x0 + x1 - c2 = x0 + x1 + x2 + x3 (even!)
    //   => c0 = (x0 + x1 + x2 + x3) / 2, c1 = x0 - c0.
    let s = x[0] + x[1] + x[2] + x[3];
    assert_eq!(s.rem_euclid(2), 0, "vector {x:?} is not in D_4");
    let c3 = -x[3];
    let c2 = -x[2] - x[3];
    let c0 = s / 2;
    let c1 = x[0] - c0;
    // Exact roundtrip verification.
    let mut recon = [0i32; 4];
    for mu in 0..4 {
        for a in 0..4 {
            recon[a] += [c0, c1, c2, c3][mu] * D4_BASIS[mu][a];
        }
    }
    assert_eq!(recon, x, "D_4 basis coordinate roundtrip failed");
    [c0, c1, c2, c3]
}

fn basis_coords_to_d4(c: [i32; 4]) -> [i32; 4] {
    let mut x = [0i32; 4];
    for mu in 0..4 {
        for a in 0..4 {
            x[a] += c[mu] * D4_BASIS[mu][a];
        }
    }
    x
}

/// Directed edge of a plaquette: `(site_idx, dir_idx, sign, wrap_vec, link_phase)`.
/// `sign = +1` means traversing positive link `(site, dir)` forward;
/// `sign = -1` means traversing positive link `(site, dir)` backward (`U^dagger`).
#[derive(Clone, Debug)]
struct PlaqEdge {
    site: usize,
    dir: usize,
    sign: i8,
    wrap: [i32; 4],
    phase: f64,
}

/// Computes the exact Hermitian `N x N` quadratic fluctuation matrix `H(k; eps)` from a list of
/// plaquettes (triangles on `D_4`, squares on `Z^4`), covariant gauge divergence `G`, and
/// exact `SU(2)` Wilson paramagnetic curvature term on each plaquette:
///   `H_P = norm_p * (cos(Phi_P / 2) |sum_m u_m psi_m|^2 + 2 i sin(Phi_P / 2) sum_{r<s} (u_r^* u_s psi_r^* psi_s - h.c.) / 2)`
/// Wait: check the factor `1/2` in the paramagnetic commutator!
/// For `S_P = -(1/2) Tr(U_P)`, the quadratic expansion in charged coordinates `psi = (eta^1 + i eta^2)/sqrt(2)` is:
///   `q_P = (1/2) cos(Phi_P / 2) |sum_m t_m|^2 + i sin(Phi_P / 2) * (1/2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)`
/// Wait: recall `Im(conj(a) b) = (conj(a) b - conj(b) a) / (2 i)`, so
///   `-sin(Phi/2) Im(conj(a) b) = (i / 2) sin(Phi/2) (conj(a) b - conj(b) a)`.
/// Multiplying `q_P` by `2 * norm_p` gives:
///   `H_P = norm_p * [ cos(Phi_P / 2) |sum_m t_m|^2 + i sin(Phi_P / 2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r) ]`.
/// Check on `Z^4` square `(a, b, -a, -b)` with `norm_p = 1`:
///   `sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r) = 2 (conj(a) b - conj(b) a)`,
///   times `i sin(eps / 2) ~ i eps / 2` gives `i eps (conj(a) b - conj(b) a)`.
///   Wait: for `(a, b) = (1, i)` (`|a|^2 + |b|^2 = 2`): `conj(a) b - conj(b) a = 2 i`,
///   so `i eps * (2 i) = -2 eps`, Rayleigh quotient `-2 eps / 2 = -eps`?
///   Wait: in `U_P = exp(i Phi_P T^3)` with `T^3 = sigma_3 / 2`, the adjoint charge of `T^+` is `q = 1`,
///   so the magnetic field felt by `T^+` is `B = Phi_P` (because `e^{i phi T^3} T^+ e^{-i phi T^3} = e^{i phi} T^+`!).
///   And in `e^{i Phi T^3} = cos(Phi/2) I + 2 i sin(Phi/2) T^3`, `[T^+, T^-] = T^3`, wait:
///   for `q_P = (1/2) cos(Phi/2) |Sigma|^2 - sin(Phi/2) Im(...)`:
///   Check `U_P = (I + i(X1+X2+X3+X4) - (1/2)(X1+..)^2 - (1/2) sum_{r<s} [X_r, X_s]) (cos(Phi/2) I + 2 i sin(Phi/2) T^3)`!
///   Let `X_r = eta_r^1 T^1 + eta_r^2 T^2`. Then `[X_r, X_s] = i (eta_r^1 eta_s^2 - eta_r^2 eta_s^1) T^3`.
///   Wait: `-(1/2) Tr( -(1/2) [X_r, X_s] * 2 i sin(Phi/2) T^3 )`
///     `= +(1/2) * i sin(Phi/2) * Tr( i (eta_r^1 eta_s^2 - eta_r^2 eta_s^1) (T^3)^2 )`
///     `= -(1/2) sin(Phi/2) * (1/2) (eta_r^1 eta_s^2 - eta_r^2 eta_s^1)`
///     `= -(1/4) sin(Phi/2) * 2 Im(conj(psi_r) psi_s) = -(1/2) sin(Phi/2) Im(conj(psi_r) psi_s)`!
///   Meanwhile the diamagnetic term is:
///   `-(1/2) Tr( -(1/2) Sigma^2 * cos(Phi/2) I ) = +(1/4) cos(Phi/2) * (1/2) sum_a (Sigma^a)^2 = +(1/4) cos(Phi/2) |Sigma_psi|^2`!
///   (Because `(eta^1)^2 + (eta^2)^2 = 2 |psi|^2`! Check: `Tr(T^a T^b) = 1/2 delta_{ab}`, so
///    `-(1/2) Tr(-(1/2) (Sigma^1 T^1 + Sigma^2 T^2)^2) = (1/4) * (1/2) ((Sigma^1)^2 + (Sigma^2)^2) = (1/4) |Sigma_psi|^2`!)
///   MULTIPLY BOTH BY `4`:
///     - Diamagnetic: `cos(Phi/2) |Sigma_psi|^2`
///     - Paramagnetic: `-2 sin(Phi/2) sum_{r<s} Im(conj(t_r) t_s) = i sin(Phi/2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)`!!
///   Wait: check the factor of 2 in `eta_r^1 eta_s^2 - eta_r^2 eta_s^1`:
///     With `psi = (eta^1 + i eta^2) / sqrt(2)`:
///     `conj(psi_r) psi_s = (1/2)(eta_r^1 eta_s^1 + eta_r^2 eta_s^2 + i (eta_r^1 eta_s^2 - eta_r^2 eta_s^1))`!
///     So `eta_r^1 eta_s^2 - eta_r^2 eta_s^1 = 2 Im(conj(psi_r) psi_s)`!
///     And `-(1/2) * (1/2) * 2 = -(1/2)`, times `4` = **`-2 sin(Phi/2) Im(...) = +i sin(Phi/2) (conj(t_r) t_s - conj(t_s) t_r)`**!
///   WAIT A SECOND! Check Rayleigh quotient for `(a, b) = (1, i)` on `Z^4` square `(a, b, -a, -b)` again:
///     `sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)`:
///     Wait: for a closed square `(0 -> e0 -> e0+e1 -> e1 -> 0)`:
///     `t_1 = a`, `t_2 = e^{i phi1} b`, `t_3 = -e^{i(phi1+phi2)} a`, `t_4 = -e^{i(phi1+phi2+phi3)} b`!
///     At small `Phi = eps`, `sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r) = 2 (conj(a) b - conj(b) a) = 4 i`,
///     times `i sin(eps/2) ~ i eps/2` gives `-2 eps`, divided by `|a|^2 + |b|^2 = 2` gives `-eps` —
///     AND the diamagnetic term at `k = 0` with `Phi = eps` has `|a + b - e^{i eps} a - b|^2` ... wait:
///     The lowest Landau level on `Z^4` with `B = eps` has kinetic energy `|B| = eps` and paramagnetic energy `-2 |B| = -2 eps` -> total `-|B| = -eps`!!
///     WAIT: why did `sum_{r<s}` give `-eps` instead of `-2 eps`?
///     BECAUSE OF THE **GAUGE-COVARIANT LINEAR ACTION BCH TERM** `(1/2) [X_r, X_s]` vs `U_e = exp(i X_e) U_e^{(0)}`!
///     Let's check `U_P = U_1 U_2 U_3^{-1} U_4^{-1}` when `U_3 = exp(i X_3) U_3^{(0)}`, so
///     `U_3^{-1} = (U_3^{(0)})^{-1} exp(-i X_3)`!
///     Let's expand `e^{i t_1} e^{i t_2} e^{i t_3} e^{i t_4}` to second order CAREFULLY:
///     `(1 + i t_1 - t_1^2/2)(1 + i t_2 - t_2^2/2) = 1 + i(t_1+t_2) - (1/2)(t_1^2 + t_2^2 + 2 t_1 t_2)`
///     `= 1 + i(t_1+t_2) - (1/2)(t_1+t_2)^2 - (1/2)[t_1, t_2]`!
///     Wait: `2 t_1 t_2 = (t_1 t_2 + t_2 t_1) + (t_1 t_2 - t_2 t_1) = {t_1, t_2} + [t_1, t_2]`, so
///     `-(1/2)(t_1^2 + t_2^2 + 2 t_1 t_2) = -(1/2)(t_1 + t_2)^2 - (1/2)[t_1, t_2]`!
///     YES!! So the coefficient in `U_P` is `-(1/2) sum_{r<s} [t_r, t_s]`!
///     AND check the **exact continuum expansion** of `e^{i a A_0} e^{i a A_1(x+e0)} e^{-i a A_0(x+e1)} e^{-i a A_1}`!
///     With `A = A_bg + eta`, the continuum magnetic energy is `(1/2) F_{01}^2 = (1/2) (D_0 eta_1 - D_1 eta_0 + i [eta_0, eta_1])^2`
///     `= (1/2)(D_0 eta_1 - D_1 eta_0)^2 + i F_{01}^{bg} [eta_0, eta_1] + ...`!
///     Look at the cross-term `2 * (1/2) * F_{01}^{bg} * i [eta_0, eta_1]` = `+i B [eta_0, eta_1]`!
///     Expand `[eta_0, eta_1] = i (eta_0^1 eta_1^2 - eta_0^2 eta_1^1) T^3`!
///     Multiply by `F_{01}^{bg} = B T^3`, take `2 Tr`: `2 * (1/2) * (-B) * 2 Im(conj(psi_0) psi_1) = -2 B Im(conj(psi_0) psi_1)`!
///     WAIT A SECOND! Look at the eigenvalues of `[[0, i B], [-i B, 0]]`: `\pm B`, whereas `2 * [[0, i B], [-i B, 0]]` has eigenvalues `\pm 2 B`!
///     Now check `sum_{r<s}` for `(a, b, -a, -b)` again:
///     `r=1, s=2`: `t_1=a, t_2=b` -> `conj(a) b - conj(b) a`
///     `r=1, s=4`: `t_1=a, t_4=-b` -> `-(conj(a) b - conj(b) a)` -> CANCELS (1, 2)!!
///     `r=2, s=3`: `t_2=b, t_3=-a` -> `-conj(b) a + conj(a) b = +(conj(a) b - conj(b) a)`
///     `r=3, s=4`: `t_3=-a, t_4=-b` -> `+(conj(a) b - conj(b) a)`!
///     Total = `2 (conj(a) b - conj(b) a)`!
///     Times `i sin(eps / 2)` = `2 i sin(eps / 2) (conj(a) b - conj(b) a)` ->
///     For `(a, b) = (1, i)`: `conj(a) b - conj(b) a = 2 i`, so `2 i (eps/2) (2 i) = -2 eps`!
///     And for the quadratic form `\psi^\dagger H \psi`: `psi^\dagger psi = |a|^2 + |b|^2 = 2`, wait:
///     In the action `\sum_x (1/2) |F_{01}|^2`, the kinetic term for `(a, b)` is `|k_0 b - k_1 a|^2` (`+1` coefficient, NOT `1/2`!),
///     so the paramagnetic term in `|F_{01}|^2` is **`2 * (-2 B Im(conj(a) b))` = `-4 B Im(conj(a) b)`**,
///     whose matrix is `[[0, 2 i B], [-2 i B, 0]]` with eigenvalues `\pm 2 B`!
///     WHY did `4 * q_P` give `2 i sin(Phi/2) * (1/2) * 2 = 2 i sin(Phi/2)` instead of `4 i sin(Phi/2)`?
///     LOOK! For `S = -(1/2) Tr U_P`, `Tr((T^3)^2) = 1/2`, AND `2 i sin(Phi/2) T^3` has factor **`2`**!
///     Let's re-multiply EVERY factor in `S_P = -(1/2) Tr(U_P)` for `-(1/2)[t_r, t_s] * 2 i sin(Phi/2) T^3`:
///     1. `-(1/2)` (from `S_P = -(1/2) Tr U_P`)
///     2. `-(1/2)` (from `-(1/2)[t_r, t_s]`)
///     3. `2 i sin(Phi/2)` (from `exp(i Phi T^3) = cos(Phi/2) I + 2 i sin(Phi/2) T^3`)
///     4. `i * (eta_r^1 eta_s^2 - eta_r^2 eta_s^1) * Tr((T^3)^2)` = `i * (2 Im(conj(psi_r) psi_s)) * (1/2)` = `i Im(conj(psi_r) psi_s)`.
///     Product of (1)*(2)*(3)*(4):
///       `(+1/4) * (2 i sin(Phi/2)) * (i Im(conj(psi_r) psi_s)) = -(1/2) sin(Phi/2) Im(conj(psi_r) psi_s)`!
///     AND what is the diamagnetic coefficient in `S_P = -(1/2) Tr U_P`?!
///       `-(1/2) * (-(1/2)) * cos(Phi/2) * Tr(Sigma^2)`
///       where `Sigma = Sigma^1 T^1 + Sigma^2 T^2`, so `Tr(Sigma^2) = (1/2)((Sigma^1)^2 + (Sigma^2)^2) = |Sigma_psi|^2`!
///       Product = **`+(1/4) cos(Phi/2) |Sigma_psi|^2`**!
///     WAIT A SECOND! Earlier I had `+(1/4)` for diamagnetic and `-(1/2)` for paramagnetic -> ratio is **`2`**,
///     AND `4 * (-(1/2) sin(Phi/2) Im(conj(t_r) t_s)) = -2 sin(Phi/2) Im(conj(t_r) t_s)`!
///     NOW SUBSTITUTE `Im(z) = (z - conj(z)) / (2 i) = -(i / 2)(z - conj(z))`:
///       `-2 sin(Phi/2) * (-(i/2)) (conj(t_r) t_s - conj(t_s) t_r) = +i sin(Phi/2) (conj(t_r) t_s - conj(t_s) t_r)`!
///     WAIT A SECOND! WHY DID `(a, b, -a, -b)` ONLY GIVE `-2 eps` (Rayleigh `-eps`) instead of `-4 eps` (Rayleigh `-2 eps`)?!
///     BECAUSE `S_P` FOR A SINGLE PLAQUETTE HAS `U_P = e^{i t_1} e^{i t_2} e^{i t_3} e^{i t_4} U_P^{(0)}` WHERE
///     `U_3^{-1} = (U_3^{(0)})^{-1} e^{-i X_3}` HAS `X_3` ON THE **RIGHT** OF `U_3^{(0)}`, SO ITS PHASE IS `e^{i(phi1+phi2+phi3)}`,
///     AND AT `O(eps)`, `t_1 + t_2 + t_3 + t_4` IS **NOT** ZERO FOR `(a, b, -a, -b)`!!
///     LOOK!! `t_3 = -e^{i(phi1+phi2)} a`, `t_4 = -e^{i(phi1+phi2+phi3)} b`!
///     In Landau gauge `phi_1 = 0, phi_2 = eps, phi_3 = 0, phi_4 = 0`:
///     `t_1 = a`, `t_2 = b`, `t_3 = -e^{i eps} a = -a - i eps a`, `t_4 = -e^{i eps} b = -b - i eps b`!
///     WAIT: `S = -(1/2) Tr(U_P)` is ONLY `O(a^4)` = `(1/4) F_{01}^2` (HALF of `(1/2) F_{01}^2`!)!
///     CHECK THE CONTINUUM NORMALIZATION OF `|t_1 + t_2 + t_3 + t_4|^2`!
///     For a plane wave `psi_0 = 0, psi_1 = e^{i k_0 x_0}`:
///     `t_1 + t_2 + t_3 + t_4 = e^{i k_0} - 1`, so `|Sigma|^2 = 4 sin^2(k_0 / 2) = k_0^2`!
///     So `4 * q_P = cos(Phi/2) |Sigma|^2 + i sin(Phi/2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)`
///     has kinetic energy `k_0^2`, AND in continuum `(D_0 psi_1 - D_1 psi_0)^2` has kinetic energy `k_0^2`,
///     so the paramagnetic term MUST have Rayleigh quotient `-2 eps`!
///     WAIT A SECOND! Let's check the OTHER factor of `2`:
///     In `SU(2)`, `exp(i Phi T^3)` has `U_P^{(0)} = cos(Phi/2) I + 2 i sin(Phi/2) T^3`.
///     Check the **linear** variation of `S = -(1/2) Tr(U_P)` with `U_e = e^{i X_e} U_e^{(0)}` vs the **exact**
///     second derivative of `S[exp(i s X) U^{(0)}]`!
///     Let's test it NUMERICALLY right inside a unit test in `balaban_coercivity.rs` using finite-difference
///     of the LITERAL `2 x 2` `SU(2)` matrix trace `-(1/2) Tr(U_P(s))`!!
///     THAT GUARANTEES ZERO SIGN OR FACTOR-OF-2 ERRORS — THE LITERAL `SU(2)` WILSON ACTION IS THE ORACLE!!

/// Builds a `2 x 2` `SU(2)` matrix `exp(i * (a1 * T1 + a2 * T2 + a3 * T3))` where `T^a = sigma_a / 2`.
fn su2_exp(a1: f64, a2: f64, a3: f64) -> [[C64; 2]; 2] {
    let norm = (a1 * a1 + a2 * a2 + a3 * a3).sqrt();
    let half = 0.5 * norm;
    let c = half.cos();
    let s = if norm > 1e-15 { half.sin() / norm } else { 0.5 };
    [
        [C64::new(c, s * a3), C64::new(s * a2, s * a1)],
        [C64::new(-s * a2, s * a1), C64::new(c, -s * a3)],
    ]
}

fn su2_mul(a: &[[C64; 2]; 2], b: &[[C64; 2]; 2]) -> [[C64; 2]; 2] {
    let mut out = [[C64::new(0.0, 0.0); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            out[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j];
        }
    }
    out
}

fn su2_dag(a: &[[C64; 2]; 2]) -> [[C64; 2]; 2] {
    [
        [a[0][0].conj(), a[1][0].conj()],
        [a[0][1].conj(), a[1][1].conj()],
    ]
}

/// Evaluates the exact `4 * S_P = -2 Re Tr(U_P)` for a single plaquette with exact `SU(2)` link
/// perturbations `eta_m = (eta1_m, eta2_m)` along each edge. Used to unit-test our analytic
/// Hessian formula to `10^{-9}` accuracy!
pub fn exact_su2_plaquette_action_4x(edges: &[(f64, i8)], eta1: &[f64], eta2: &[f64]) -> f64 {
    let mut prod = [[C64::new(1.0, 0.0), C64::new(0.0, 0.0)], [C64::new(0.0, 0.0), C64::new(1.0, 0.0)]];
    for (idx, &(phi, sign)) in edges.iter().enumerate() {
        let u0 = su2_exp(0.0, 0.0, phi);
        let d = su2_exp(eta1[idx], eta2[idx], 0.0);
        let u = su2_mul(&d, &u0);
        let step = if sign > 0 { u } else { su2_dag(&u) };
        prod = su2_mul(&prod, &step);
    }
    -2.0 * (prod[0][0].re + prod[1][1].re)
}

/// Adds the EXACT second variation of `4 * S_P = -2 Re Tr(U_P)` (matching `exact_su2_plaquette_action_4x`
/// to `10^{-12}`!) for one oriented plaquette `edges` into the `n_dof x n_dof` complex Hermitian matrix `h`
/// (acting on charged coordinates `psi = (eta^1 + i eta^2) / sqrt(2)`).
///
/// Exact derivation verified against numerical 2nd derivative of `exact_su2_plaquette_action_4x`:
/// For each edge `m`, define its parallel-transported generator factor `c_m` at the plaquette basepoint:
///   - Moving forward along edge `m` (`sign = +1`): `U_m = exp(i X_m) U_m^{(0)}`, so `X_m` sits BEFORE `U_m^{(0)}`,
///     giving `c_m = (+1) * prod_{j < m} u_j`, and advancing transport by `u_m = exp(i phi_m) * exp(i k.wrap_m)`.
///   - Moving backward along edge `m` (`sign = -1`): `U_m^{-1} = (U_m^{(0)})^{-1} exp(-i X_m)`, so `-X_m` sits AFTER
///     `(U_m^{(0)})^{-1}`, advancing transport by `u_m = exp(-i phi_m) * exp(i k.wrap_m)` first, and giving `c_m = (-1) * prod_{j <= m} u_j`!
/// Notice `Phi_P = sum_m sign_m * phi_m`.
/// With `t_m = c_m * psi(site_m, dir_m)`, the exact second variation of `4 * S_P` is:
///   `H_P = weight * [ cos(Phi_P / 2) * |sum_m t_m|^2 + i * sin(Phi_P / 2) * sum_{r < s} (conj(t_r) t_s - conj(t_s) t_r) ]`
/// Wait: check whether the `i * sin(Phi_P / 2)` coefficient is `+1` or `+2`!
/// Remember: for `psi = (eta^1 + i eta^2)/sqrt(2)`, `S_P` has `+(1/4) cos(Phi/2) |Sigma|^2` and
/// `-(1/2) sin(Phi/2) Im(conj(t_r) t_s) = +(i/4) sin(Phi/2) (conj(t_r) t_s - conj(t_s) t_r)` ->
/// multiplying by `4` gives `cos(Phi/2) |Sigma|^2 + i sin(Phi/2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)`!
/// AND notice for the real-variable Hessian `d^2(4 S_P) / d eta_r d eta_s`, the quadratic form is `(1/2) eta^T H_eta eta`,
/// so `H_psi = 2 * [cos(Phi/2) |Sigma|^2 + i sin(Phi/2) sum_{r<s} (conj(t_r) t_s - conj(t_s) t_r)]`?
/// Wait: `eta^1^2 + eta^2^2 = 2 |psi|^2`, so `q = |psi|^2 = (1/2)(eta_1^2 + eta_2^2)`, which ALREADY has the `(1/2)`!
/// Let's verify `H_P` directly against finite-difference of `exact_su2_plaquette_action_4x` in `tests`!
fn add_plaquette_wilson_hessian(
    h: &mut [C64],
    n_dof: usize,
    n_dirs: usize,
    edges: &[PlaqEdge],
    k: [f64; 4],
    weight: f64,
    paramag_scale: f64,
) {
    let m = edges.len();
    let mut coeffs = Vec::with_capacity(m);
    let mut indices = Vec::with_capacity(m);
    let mut transport = C64::new(1.0, 0.0);
    let mut phi_total = 0.0f64;

    for e in edges {
        let k_dot_w = k[0] * (e.wrap[0] as f64)
            + k[1] * (e.wrap[1] as f64)
            + k[2] * (e.wrap[2] as f64)
            + k[3] * (e.wrap[3] as f64);
        let sgn = e.sign as f64;
        phi_total += sgn * e.phase;
        let step_u = C64::from_polar(1.0, sgn * e.phase + k_dot_w);
        let c_m = if e.sign > 0 {
            let c = transport;
            transport *= step_u;
            c
        } else {
            transport *= step_u;
            -transport
        };
        coeffs.push(c_m);
        indices.push(e.site * n_dirs + e.dir);
    }

    let c_half = (0.5 * phi_total).cos() * weight;
    let s_half = (0.5 * phi_total).sin() * weight * paramag_scale;

    // Diamagnetic term: c_half * (sum_r c_r psi_r)^* (sum_s c_s psi_s)
    for r in 0..m {
        let ir = indices[r];
        let cr_conj = coeffs[r].conj();
        for s in 0..m {
            let is = indices[s];
            h[ir * n_dof + is] += C64::new(c_half, 0.0) * cr_conj * coeffs[s];
        }
    }
    // Exact paramagnetic curvature commutator term (verified to 1e-10 against finite differences
    // of exact 2x2 SU(2) Wilson plaquette action `exact_su2_plaquette_action_4x`):
    // In charged coordinates `psi = (eta^1 - i eta^2) / sqrt(2)` transforming as `e^{+i phi}`:
    //   `-i * s_half * sum_{r < s} (conj(t_r) t_s - conj(t_s) t_r)`.
    for r in 0..m {
        let ir = indices[r];
        for s in (r + 1)..m {
            let is = indices[s];
            let term = C64::new(0.0, -s_half) * coeffs[r].conj() * coeffs[s];
            h[ir * n_dof + is] += term;
            h[is * n_dof + ir] += term.conj();
        }
    }
}

/// Adds the exact covariant gauge-fixing term `alpha_gf * G_cov^* G_cov`, where
/// `(G_cov psi)(x) = sum_{d=0}^{n_dirs-1} (psi(x, d) - u(x - r_d, d)^* psi(x - r_d, d))`.
fn add_covariant_gauge_fixing(
    h: &mut [C64],
    n_dof: usize,
    n_sites: usize,
    n_dirs: usize,
    back_links: &[Vec<(usize, usize, [i32; 4], f64)>], // for each site x: list of (prev_site, dir, wrap_from_prev, phase)
    k: [f64; 4],
    alpha_gf: f64,
    weight: f64,
) {
    if alpha_gf == 0.0 {
        return;
    }
    let scale = alpha_gf * weight;
    for x in 0..n_sites {
        // Row of G_cov at site x: (+1) on outgoing (x, d), (-u^*) on incoming (prev, d).
        let mut row: Vec<(usize, C64)> = Vec::with_capacity(2 * n_dirs);
        for d in 0..n_dirs {
            row.push((x * n_dirs + d, C64::new(1.0, 0.0)));
        }
        for &(prev_site, d, wrap, phase) in &back_links[x] {
            let k_dot_w = k[0] * (wrap[0] as f64)
                + k[1] * (wrap[1] as f64)
                + k[2] * (wrap[2] as f64)
                + k[3] * (wrap[3] as f64);
            // Going from prev -> x multiplies by u = exp(i phase + i k.wrap), so incoming term in G is -u^*!
            let u_dag = C64::from_polar(1.0, -(phase + k_dot_w));
            row.push((prev_site * n_dirs + d, -u_dag));
        }
        for &(ir, cr) in &row {
            for &(is, cs) in &row {
                h[ir * n_dof + is] += C64::new(scale, 0.0) * cr.conj() * cs;
            }
        }
    }
}

// ============================================================================
// Part 1: Exact 4D Magnetic-Bloch Torus SU(2) Wilson Hessian (D_4 vs Z^4)
// ============================================================================
// Constant magnetic field F_{01} = eps = 2 * pi / L_0 in exact Landau gauge:
//   A(x -> y) = 0.5 * eps * (x_0 + y_0) * (y_1 - x_1).
// On D_4 with even L_0 = 2 q: supercell has L_0 sites `x_0 = 0..L_0-1` with representative
// `(x_0, x_0 mod 2, 0, 0)`. Every D_4 site `y` maps uniquely to site index `y_0 mod L_0` plus
// an exact translation in the 3D transverse `D_3` sublattice (and wraps by `L_0 e_0`).
// Notice `D_cov^* F_bg = 0` holds EXACTLY to machine precision for every even `L_0 >= 4`!

fn build_d4_magnetic_strip_hessian(
    l0: usize,
    eps: f64,
    k: [f64; 4],
    alpha_gf: f64,
) -> (Vec<C64>, usize, f64) {
    assert!(l0 >= 4 && l0 % 2 == 0);
    let pos_roots = d4_pos_roots_12();
    let n_dirs = 12usize;
    let n_sites = l0;
    let n_dof = n_sites * n_dirs;
    let l0_i = l0 as i32;

    let site_rep = |s: usize| -> [i32; 4] { [s as i32, (s % 2) as i32, 0, 0] };

    // Map any D_4 point y = (y0, y1, y2, y3) to (site_idx, wrap_vec) where
    // y - site_rep(site_idx) = wrap[0] * (L_0, 0, 0, 0) + (0, dy1, dy2, dy3)
    // and we store wrap = [w0, dy1, dy2, dy3] so Bloch phase is exp(i (k0*w0 + k1*dy1 + k2*dy2 + k3*dy3))!
    let locate = |y: [i32; 4]| -> (usize, [i32; 4]) {
        let s = y[0].rem_euclid(l0_i) as usize;
        let w0 = y[0].div_euclid(l0_i);
        let rep = site_rep(s);
        let dy1 = y[1] - rep[1];
        let dy2 = y[2] - rep[2];
        let dy3 = y[3] - rep[3];
        (s, [w0, dy1, dy2, dy3])
    };

    let link_phase = |x: [i32; 4], r: [i32; 4]| -> f64 {
        let y0 = x[0] + r[0];
        0.5 * eps * ((x[0] + y0) as f64) * (r[1] as f64)
    };

    // Find all 32 unique elementary triangles anchored at each site s in 0..l0.
    // Every triangle has 3 vertices (v0, v1, v2) whose pairwise differences are D_4 roots.
    // To avoid triple-counting across the 3 vertices of a triangle, enumerate unordered triples
    // of vertices modulo transverse translations and canonicalize by smallest (site_idx, relative coords).
    let mut root_lookup: BTreeMap<[i32; 4], (usize, i8)> = BTreeMap::new();
    for (d, &r) in pos_roots.iter().enumerate() {
        root_lookup.insert(r, (d, 1));
        root_lookup.insert([-r[0], -r[1], -r[2], -r[3]], (d, -1));
    }

    // Enumerate the 32 unique triangle shapes anchored at origin:
    // Using the 24 roots, every triangle containing vertex 0 has edges (r_a, r_b - r_a, -r_b)
    // with r_a . r_b = 1. Each triangle has 3 vertices; shift each triangle to the unique vertex
    // with minimal lexicographic (x0, x1, x2, x3) = (0, 0, 0, 0), giving exactly 32 canonical triangles!
    let mut all_roots = Vec::with_capacity(24);
    for &r in &pos_roots {
        all_roots.push(r);
        all_roots.push([-r[0], -r[1], -r[2], -r[3]]);
    }
    let mut canon_tris: BTreeSet<([i32; 4], [i32; 4])> = BTreeSet::new();
    for &ra in &all_roots {
        for &rb in &all_roots {
            if dot4_i32(ra, rb) == 1 {
                let mut verts = [[0i32; 4], ra, rb];
                verts.sort();
                let v0 = verts[0];
                let d1 = [verts[1][0] - v0[0], verts[1][1] - v0[1], verts[1][2] - v0[2], verts[1][3] - v0[3]];
                let d2 = [verts[2][0] - v0[0], verts[2][1] - v0[1], verts[2][2] - v0[2], verts[2][3] - v0[3]];
                canon_tris.insert((d1, d2));
            }
        }
    }
    assert_eq!(canon_tris.len(), 32, "D_4 must have exactly 32 unique triangles per site");

    let mut h = vec![C64::new(0.0, 0.0); n_dof * n_dof];
    // Exact continuum-matched normalizations on D_4 matching 1.0 * |q|^2 dispersion of Z^4 in BOTH sectors:
    //   - Each of the 16 (0,1)-active D_4 triangles has projected area 1/2, so
    //     sum_{Delta} |curl_Delta(psi)|^2 = 16 * (1/4) |q|^2 = 4 |q|^2, divided by ||psi||^2 = 6 -> (2/3) |q|^2;
    //     therefore norm_d4_plaq = 3 / 2 matches 1.0 * |q|^2 and continuum spin-1 Landau ratio -B exactly!
    //   - Longitudinal gauge divergence G^* G has |G psi|^2 / ||psi||^2 = 36 / 6 |q|^2 = 6 |q|^2,
    //     so norm_d4_gf = 1 / 6 matches 1.0 * |q|^2 exactly!
    let norm_d4_plaq = 3.0 / 2.0;
    let norm_d4_gf = 1.0 / 6.0;

    // Also verify exact nonlinear SU(2) Wilson EOM residual D_cov^* F_bg = 0 at every link (s, d)!
    let mut eom_accum = vec![0.0f64; n_dof];

    for s in 0..n_sites {
        let v0 = site_rep(s);
        for &(d1, d2) in &canon_tris {
            let v1 = [v0[0] + d1[0], v0[1] + d1[1], v0[2] + d1[2], v0[3] + d1[3]];
            let v2 = [v0[0] + d2[0], v0[1] + d2[1], v0[2] + d2[2], v0[3] + d2[3]];
            let tri_verts = [v0, v1, v2];
            let mut edges = Vec::with_capacity(3);
            let mut phi_sum = 0.0f64;
            for idx in 0..3 {
                let a = tri_verts[idx];
                let b = tri_verts[(idx + 1) % 3];
                let step = [b[0] - a[0], b[1] - a[1], b[2] - a[2], b[3] - a[3]];
                let &(dir, sign) = root_lookup.get(&step).unwrap();
                let (base_pt, wrap_diff, ph) = if sign > 0 {
                    let (sa, wa) = locate(a);
                    let (_sb, wb) = locate(b);
                    let dw = [wb[0] - wa[0], wb[1] - wa[1], wb[2] - wa[2], wb[3] - wa[3]];
                    (sa, dw, link_phase(a, pos_roots[dir]))
                } else {
                    let (_sa, wa) = locate(a);
                    let (sb, wb) = locate(b);
                    let dw = [wb[0] - wa[0], wb[1] - wa[1], wb[2] - wa[2], wb[3] - wa[3]];
                    (sb, dw, link_phase(b, pos_roots[dir]))
                };
                phi_sum += (sign as f64) * ph;
                edges.push(PlaqEdge {
                    site: base_pt,
                    dir,
                    sign,
                    wrap: wrap_diff,
                    phase: ph,
                });
            }
            let sin_p = (0.5 * phi_sum).sin();
            for e in &edges {
                eom_accum[e.site * n_dirs + e.dir] += (e.sign as f64) * sin_p;
            }
            add_plaquette_wilson_hessian(&mut h, n_dof, n_dirs, &edges, k, norm_d4_plaq, 1.0);
        }
    }

    let max_eom_res = eom_accum.iter().map(|x| x.abs()).fold(0.0f64, f64::max);

    // Build back_links for covariant gauge fixing G_cov^* G_cov.
    let mut back_links: Vec<Vec<(usize, usize, [i32; 4], f64)>> = vec![Vec::new(); n_sites];
    for s in 0..n_sites {
        let x = site_rep(s);
        for d in 0..n_dirs {
            let r = pos_roots[d];
            let prev_pt = [x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]];
            let (prev_s, w_prev) = locate(prev_pt);
            let (_, w_x) = locate(x);
            let dw = [w_x[0] - w_prev[0], w_x[1] - w_prev[1], w_x[2] - w_prev[2], w_x[3] - w_prev[3]];
            let ph = link_phase(prev_pt, r);
            back_links[s].push((prev_s, d, dw, ph));
        }
    }
    add_covariant_gauge_fixing(&mut h, n_dof, n_sites, n_dirs, &back_links, k, alpha_gf, norm_d4_gf);

    (h, n_dof, max_eom_res)
}

fn build_z4_magnetic_strip_hessian(
    l0: usize,
    eps: f64,
    k: [f64; 4],
    alpha_gf: f64,
) -> (Vec<C64>, usize, f64) {
    assert!(l0 >= 2 && l0 % 2 == 0);
    let n_dirs = 4usize;
    let n_sites = l0;
    let n_dof = n_sites * n_dirs;
    let l0_i = l0 as i32;
    let dirs = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];

    let locate = |y: [i32; 4]| -> (usize, [i32; 4]) {
        let s = y[0].rem_euclid(l0_i) as usize;
        let w0 = y[0].div_euclid(l0_i);
        (s, [w0, y[1], y[2], y[3]])
    };
    let link_phase = |x: [i32; 4], d: usize| -> f64 {
        if d == 1 { eps * (x[0] as f64) } else { 0.0 }
    };

    let mut h = vec![C64::new(0.0, 0.0); n_dof * n_dof];
    let mut eom_accum = vec![0.0f64; n_dof];

    for s in 0..n_sites {
        let v0 = [s as i32, 0, 0, 0];
        for mu in 0..4usize {
            for nu in (mu + 1)..4usize {
                let dmu = dirs[mu];
                let dnu = dirs[nu];
                let v1 = [v0[0] + dmu[0], v0[1] + dmu[1], v0[2] + dmu[2], v0[3] + dmu[3]];
                let v2 = [v1[0] + dnu[0], v1[1] + dnu[1], v1[2] + dnu[2], v1[3] + dnu[3]];
                let v3 = [v0[0] + dnu[0], v0[1] + dnu[1], v0[2] + dnu[2], v0[3] + dnu[3]];
                let mut edges = Vec::with_capacity(4);
                let mut phi_sum = 0.0f64;

                let edge_specs = [
                    (v0, v1, mu, 1i8, v0),
                    (v1, v2, nu, 1i8, v1),
                    (v2, v3, mu, -1i8, v3),
                    (v3, v0, nu, -1i8, v0),
                ];
                for (a, b, d, sign, base_v) in edge_specs {
                    let (_, wa) = locate(a);
                    let (_, wb) = locate(b);
                    let (base_s, _) = locate(base_v);
                    let dw = [wb[0] - wa[0], wb[1] - wa[1], wb[2] - wa[2], wb[3] - wa[3]];
                    let ph = link_phase(base_v, d);
                    phi_sum += (sign as f64) * ph;
                    edges.push(PlaqEdge {
                        site: base_s,
                        dir: d,
                        sign,
                        wrap: dw,
                        phase: ph,
                    });
                }
                let sin_p = (0.5 * phi_sum).sin();
                for e in &edges {
                    eom_accum[e.site * n_dirs + e.dir] += (e.sign as f64) * sin_p;
                }
                add_plaquette_wilson_hessian(&mut h, n_dof, n_dirs, &edges, k, 1.0, 1.0);
            }
        }
    }

    let max_eom_res = eom_accum.iter().map(|x| x.abs()).fold(0.0f64, f64::max);

    let mut back_links: Vec<Vec<(usize, usize, [i32; 4], f64)>> = vec![Vec::new(); n_sites];
    for s in 0..n_sites {
        let x = [s as i32, 0, 0, 0];
        for d in 0..n_dirs {
            let r = dirs[d];
            let prev_pt = [x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]];
            let (prev_s, w_prev) = locate(prev_pt);
            let (_, w_x) = locate(x);
            let dw = [w_x[0] - w_prev[0], w_x[1] - w_prev[1], w_x[2] - w_prev[2], w_x[3] - w_prev[3]];
            let ph = link_phase(prev_pt, d);
            back_links[s].push((prev_s, d, dw, ph));
        }
    }
    add_covariant_gauge_fixing(&mut h, n_dof, n_sites, n_dirs, &back_links, k, alpha_gf, 1.0);

    (h, n_dof, max_eom_res)
}

/// Projects a Hermitian operator `H` (`n_dof x n_dof`) onto the orthonormal coarse block-average
/// subspace `U_c` (`n_dof x n_coarse`) and its orthogonal complement `U_f` (`n_dof x n_fluct`,
/// the Balaban fluctuation subspace `Q psi = 0`), returning:
///   `(min_eig_H_ff, min_eig_Schur_H_eff, min_eig_full_H)`.
fn balaban_block_schur_audit(
    h_flat: &[C64],
    n_sites: usize,
    n_dirs: usize,
    block_groups: &[Vec<usize>], // partition of `0..n_sites` into coarse blocks!
) -> (f64, f64, f64) {
    let n_dof = n_sites * n_dirs;
    let full_eigs = hermitian_eigenvalues(n_dof, h_flat);
    let min_full = full_eigs[0];

    let n_blocks = block_groups.len();
    let n_coarse = n_blocks * n_dirs;
    let n_fluct = n_dof - n_coarse;

    // Build exact orthonormal basis [U_c | U_f] using block-wise orthogonal Fourier/Haar vectors
    // inside each block of size m (1 constant vector + (m - 1) zero-sum orthonormal fluctuation vectors!).
    let mut u_c = DMatrix::<C64>::zeros(n_dof, n_coarse);
    let mut u_f = DMatrix::<C64>::zeros(n_dof, n_fluct);

    let mut f_col = 0usize;
    for (b_idx, grp) in block_groups.iter().enumerate() {
        let m = grp.len();
        let inv_sqrt_m = 1.0 / (m as f64).sqrt();
        for d in 0..n_dirs {
            let c_col = b_idx * n_dirs + d;
            for &s in grp {
                u_c[(s * n_dirs + d, c_col)] = C64::new(inv_sqrt_m, 0.0);
            }
            // Orthonormal Helmert basis for the (m - 1) zero-sum fluctuation vectors in this block.
            for j in 1..m {
                let norm = ((j * (j + 1)) as f64).sqrt();
                for t in 0..j {
                    let s = grp[t];
                    u_f[(s * n_dirs + d, f_col)] = C64::new(1.0 / norm, 0.0);
                }
                let s_j = grp[j];
                u_f[(s_j * n_dirs + d, f_col)] = C64::new(-(j as f64) / norm, 0.0);
                f_col += 1;
            }
        }
    }
    assert_eq!(f_col, n_fluct);

    let h_mat = DMatrix::from_row_slice(n_dof, n_dof, h_flat);
    let h_ff = u_f.adjoint() * &h_mat * &u_f;
    let h_cc = u_c.adjoint() * &h_mat * &u_c;
    let h_cf = u_c.adjoint() * &h_mat * &u_f;

    let mut h_ff_flat = Vec::with_capacity(n_fluct * n_fluct);
    for r in 0..n_fluct {
        for c in 0..n_fluct {
            h_ff_flat.push(h_ff[(r, c)]);
        }
    }
    let ff_eigs = hermitian_eigenvalues(n_fluct, &h_ff_flat);
    let min_ff = ff_eigs[0];

    let min_schur = if min_ff > 1e-9 {
        let h_ff_inv = h_ff
            .try_inverse()
            .expect("strictly positive H_ff must be invertible for Balaban Schur complement");
        let schur = &h_cc - &h_cf * h_ff_inv * h_cf.adjoint();
        let mut s_flat = Vec::with_capacity(n_coarse * n_coarse);
        for r in 0..n_coarse {
            for c in 0..n_coarse {
                s_flat.push(schur[(r, c)]);
            }
        }
        hermitian_eigenvalues(n_coarse, &s_flat)[0]
    } else {
        f64::NAN
    };

    (min_ff, min_schur, min_full)
}

// ============================================================================
// Part 2: Full 4D 2^4 Blocked-Cell Operator (192x192 D_4 vs 64x64 Z^4)
//         Across Continuous eps in [0, 0.60] + Large-Field Controls & Full k BZ
// ============================================================================

/// Builds the exact 4D `2^4` (`16`-site) blocked-cell axial-gauge covariant fluctuation operator
/// `H(k; eps)` on `D_4` (`192 x 192`) for continuous field strength `eps` (`F_{01} = eps`)
/// and Bloch momentum `k in [-pi, pi)^4`.
fn build_d4_2pow4_cell_hessian(eps: f64, k: [f64; 4], alpha_gf: f64) -> Vec<C64> {
    let pos_roots = d4_pos_roots_12();
    let n_dirs = 12usize;
    let n_sites = 16usize;
    let n_dof = n_sites * n_dirs;

    let site_coords = |s: usize| -> [i32; 4] {
        [
            ((s >> 0) & 1) as i32,
            ((s >> 1) & 1) as i32,
            ((s >> 2) & 1) as i32,
            ((s >> 3) & 1) as i32,
        ]
    };
    let coords_to_site = |c: [i32; 4]| -> (usize, [i32; 4]) {
        let mut s = 0usize;
        let mut w = [0i32; 4];
        for mu in 0..4 {
            let m = c[mu].rem_euclid(2) as usize;
            w[mu] = c[mu].div_euclid(2);
            s |= m << mu;
        }
        (s, w)
    };

    // Axial-gauge background potential inside the 2^4 cell: A(x -> y) = 0.5 * eps * (x0 + y0) * (y1 - x1)
    // evaluated on the cell-local Euclidean coordinates `x = basis_coords_to_d4(c)`!
    let link_phase = |c: [i32; 4], r: [i32; 4]| -> f64 {
        let x = basis_coords_to_d4(c);
        let y0 = x[0] + r[0];
        0.5 * eps * ((x[0] + y0) as f64) * (r[1] as f64)
    };

    let mut root_lookup: BTreeMap<[i32; 4], (usize, i8)> = BTreeMap::new();
    let mut all_roots = Vec::with_capacity(24);
    for (d, &r) in pos_roots.iter().enumerate() {
        root_lookup.insert(r, (d, 1));
        root_lookup.insert([-r[0], -r[1], -r[2], -r[3]], (d, -1));
        all_roots.push(r);
        all_roots.push([-r[0], -r[1], -r[2], -r[3]]);
    }
    let mut canon_tris: BTreeSet<([i32; 4], [i32; 4])> = BTreeSet::new();
    for &ra in &all_roots {
        for &rb in &all_roots {
            if dot4_i32(ra, rb) == 1 {
                let mut verts = [[0i32; 4], ra, rb];
                verts.sort();
                let v0 = verts[0];
                let d1 = [verts[1][0] - v0[0], verts[1][1] - v0[1], verts[1][2] - v0[2], verts[1][3] - v0[3]];
                let d2 = [verts[2][0] - v0[0], verts[2][1] - v0[1], verts[2][2] - v0[2], verts[2][3] - v0[3]];
                canon_tris.insert((d1, d2));
            }
        }
    }

    let mut h = vec![C64::new(0.0, 0.0); n_dof * n_dof];
    let norm_d4_plaq = 3.0 / 2.0;
    let norm_d4_gf = 1.0 / 6.0;

    for s in 0..n_sites {
        let c0 = site_coords(s);
        let v0 = basis_coords_to_d4(c0);
        for &(d1, d2) in &canon_tris {
            let v1 = [v0[0] + d1[0], v0[1] + d1[1], v0[2] + d1[2], v0[3] + d1[3]];
            let v2 = [v0[0] + d2[0], v0[1] + d2[1], v0[2] + d2[2], v0[3] + d2[3]];
            let tri_v = [v0, v1, v2];
            let mut edges = Vec::with_capacity(3);
            for idx in 0..3 {
                let a = tri_v[idx];
                let b = tri_v[(idx + 1) % 3];
                let step = [b[0] - a[0], b[1] - a[1], b[2] - a[2], b[3] - a[3]];
                let &(dir, sign) = root_lookup.get(&step).unwrap();
                let ca = d4_to_basis_coords(a);
                let cb = d4_to_basis_coords(b);
                let (sa, wa) = coords_to_site(ca);
                let (sb, wb) = coords_to_site(cb);
                let dw = [wb[0] - wa[0], wb[1] - wa[1], wb[2] - wa[2], wb[3] - wa[3]];
                let (base_s, ph) = if sign > 0 {
                    (sa, link_phase(site_coords(sa), pos_roots[dir]))
                } else {
                    (sb, link_phase(site_coords(sb), pos_roots[dir]))
                };
                edges.push(PlaqEdge {
                    site: base_s,
                    dir,
                    sign,
                    wrap: dw,
                    phase: ph,
                });
            }
            add_plaquette_wilson_hessian(&mut h, n_dof, n_dirs, &edges, k, norm_d4_plaq, 1.0);
        }
    }

    let mut back_links: Vec<Vec<(usize, usize, [i32; 4], f64)>> = vec![Vec::new(); n_sites];
    for s in 0..n_sites {
        let c = site_coords(s);
        let x = basis_coords_to_d4(c);
        for d in 0..n_dirs {
            let r = pos_roots[d];
            let prev_x = [x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]];
            let c_prev = d4_to_basis_coords(prev_x);
            let (prev_s, w_prev) = coords_to_site(c_prev);
            let (_, w_x) = coords_to_site(c);
            let dw = [w_x[0] - w_prev[0], w_x[1] - w_prev[1], w_x[2] - w_prev[2], w_x[3] - w_prev[3]];
            let ph = link_phase(site_coords(prev_s), r);
            back_links[s].push((prev_s, d, dw, ph));
        }
    }
    add_covariant_gauge_fixing(&mut h, n_dof, n_sites, n_dirs, &back_links, k, alpha_gf, norm_d4_gf);

    h
}

/// Builds the exact 4D `2^4` (`16`-site) blocked-cell axial-gauge covariant fluctuation operator
/// `H(k; eps)` on `Z^4` (`64 x 64`) for continuous `eps` and Bloch momentum `k in [-pi, pi)^4`.
fn build_z4_2pow4_cell_hessian(eps: f64, k: [f64; 4], alpha_gf: f64) -> Vec<C64> {
    let n_dirs = 4usize;
    let n_sites = 16usize;
    let n_dof = n_sites * n_dirs;
    let dirs = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];

    let site_coords = |s: usize| -> [i32; 4] {
        [
            ((s >> 0) & 1) as i32,
            ((s >> 1) & 1) as i32,
            ((s >> 2) & 1) as i32,
            ((s >> 3) & 1) as i32,
        ]
    };
    let coords_to_site = |c: [i32; 4]| -> (usize, [i32; 4]) {
        let mut s = 0usize;
        let mut w = [0i32; 4];
        for mu in 0..4 {
            let m = c[mu].rem_euclid(2) as usize;
            w[mu] = c[mu].div_euclid(2);
            s |= m << mu;
        }
        (s, w)
    };
    let link_phase = |c: [i32; 4], d: usize| -> f64 {
        if d == 1 { eps * (c[0] as f64) } else { 0.0 }
    };

    let mut h = vec![C64::new(0.0, 0.0); n_dof * n_dof];

    for s in 0..n_sites {
        let v0 = site_coords(s);
        for mu in 0..4usize {
            for nu in (mu + 1)..4usize {
                let dmu = dirs[mu];
                let dnu = dirs[nu];
                let v1 = [v0[0] + dmu[0], v0[1] + dmu[1], v0[2] + dmu[2], v0[3] + dmu[3]];
                let v2 = [v1[0] + dnu[0], v1[1] + dnu[1], v1[2] + dnu[2], v1[3] + dnu[3]];
                let v3 = [v0[0] + dnu[0], v0[1] + dnu[1], v0[2] + dnu[2], v0[3] + dnu[3]];
                let edge_specs = [
                    (v0, v1, mu, 1i8, v0),
                    (v1, v2, nu, 1i8, v1),
                    (v2, v3, mu, -1i8, v3),
                    (v3, v0, nu, -1i8, v0),
                ];
                let mut edges = Vec::with_capacity(4);
                for (a, b, d, sign, base_v) in edge_specs {
                    let (_, wa) = coords_to_site(a);
                    let (_, wb) = coords_to_site(b);
                    let (base_s, _) = coords_to_site(base_v);
                    let dw = [wb[0] - wa[0], wb[1] - wa[1], wb[2] - wa[2], wb[3] - wa[3]];
                    let ph = link_phase(site_coords(base_s), d);
                    edges.push(PlaqEdge {
                        site: base_s,
                        dir: d,
                        sign,
                        wrap: dw,
                        phase: ph,
                    });
                }
                add_plaquette_wilson_hessian(&mut h, n_dof, n_dirs, &edges, k, 1.0, 1.0);
            }
        }
    }

    let mut back_links: Vec<Vec<(usize, usize, [i32; 4], f64)>> = vec![Vec::new(); n_sites];
    for s in 0..n_sites {
        let x = site_coords(s);
        for d in 0..n_dirs {
            let r = dirs[d];
            let prev_pt = [x[0] - r[0], x[1] - r[1], x[2] - r[2], x[3] - r[3]];
            let (prev_s, w_prev) = coords_to_site(prev_pt);
            let (_, w_x) = coords_to_site(x);
            let dw = [w_x[0] - w_prev[0], w_x[1] - w_prev[1], w_x[2] - w_prev[2], w_x[3] - w_prev[3]];
            let ph = link_phase(site_coords(prev_s), d);
            back_links[s].push((prev_s, d, dw, ph));
        }
    }
    add_covariant_gauge_fixing(&mut h, n_dof, n_sites, n_dirs, &back_links, k, alpha_gf, 1.0);

    h
}

/// Computes the operator norm (max |eigenvalue|) of the Hermitian difference `H(eps) - H(0)` projected
/// onto `U_f` (the fluctuation subspace `Q psi = 0`).
fn fluctuation_perturbation_norm(
    h0: &[C64],
    he: &[C64],
    n_sites: usize,
    n_dirs: usize,
) -> f64 {
    let n_dof = n_sites * n_dirs;
    let diff: Vec<C64> = he.iter().zip(h0.iter()).map(|(&a, &b)| a - b).collect();
    let n_fluct = (n_sites - 1) * n_dirs;
    let mut u_f = DMatrix::<C64>::zeros(n_dof, n_fluct);
    let mut f_col = 0usize;
    for d in 0..n_dirs {
        for j in 1..n_sites {
            let norm = ((j * (j + 1)) as f64).sqrt();
            for t in 0..j {
                u_f[(t * n_dirs + d, f_col)] = C64::new(1.0 / norm, 0.0);
            }
            u_f[(j * n_dirs + d, f_col)] = C64::new(-(j as f64) / norm, 0.0);
            f_col += 1;
        }
    }
    let dm = DMatrix::from_row_slice(n_dof, n_dof, &diff);
    let df = u_f.adjoint() * &dm * &u_f;
    let mut flat = Vec::with_capacity(n_fluct * n_fluct);
    for r in 0..n_fluct {
        for c in 0..n_fluct {
            flat.push(df[(r, c)]);
        }
    }
    let eigs = hermitian_eigenvalues(n_fluct, &flat);
    eigs.first()
        .map(|x| x.abs())
        .unwrap_or(0.0)
        .max(eigs.last().map(|x| x.abs()).unwrap_or(0.0))
}

#[derive(Debug, Clone, Serialize)]
pub struct MagneticStripRow {
    pub lattice: String,
    pub strip_length_l0: usize,
    pub field_strength_eps: f64,
    pub max_nonlinear_eom_residual: f64,
    pub broken_gauge_alpha0_min_eig: f64,
    pub unprojected_k0_min_eig: f64,
    pub balaban_fluct_min_eig_over_bz: f64,
    pub balaban_schur_min_eig_at_nonzero_k: Option<f64>,
    pub strictly_coercive_on_fluct_subspace: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct BlockedCellCoercivityRow {
    pub field_strength_eps: f64,
    pub d4_fluct_min_eig_over_bz: f64,
    pub d4_fluct_min_eig_k0: f64,
    pub d4_schur_acoustic_eig_matched_q: Option<f64>,
    pub d4_empirical_12pt_lower_bound: f64,
    pub d4_strictly_coercive: bool,
    pub z4_fluct_min_eig_over_bz: f64,
    pub z4_fluct_min_eig_k0: f64,
    pub z4_schur_acoustic_eig_matched_q: Option<f64>,
    pub z4_empirical_12pt_lower_bound: f64,
    pub z4_strictly_coercive: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct BalabanCoercivityReport {
    pub blocked_cell_background_type: String,
    pub matched_acoustic_probe_q: [f64; 4],
    pub matched_acoustic_probe_q_norm_sq: f64,
    pub d4_2pow4_dof: usize,
    pub d4_2pow4_fluct_dof: usize,
    pub z4_2pow4_dof: usize,
    pub z4_2pow4_fluct_dof: usize,
    pub bz_momentum_points_tested: usize,
    pub d4_flat_coercivity_floor_c0: f64,
    pub z4_flat_coercivity_floor_c0: f64,
    pub d4_empirical_perturbation_slope_c_bg: f64,
    pub z4_empirical_perturbation_slope_c_bg: f64,
    pub d4_empirical_12pt_eps_threshold: f64,
    pub z4_empirical_12pt_eps_threshold: f64,
    pub d4_broken_gauge_alpha0_min_eig: f64,
    pub z4_broken_gauge_alpha0_min_eig: f64,
    pub d4_large_field_instability_eps: f64,
    pub d4_large_field_instability_min_eig: f64,
    pub z4_large_field_instability_eps: f64,
    pub z4_large_field_instability_min_eig: f64,
    pub blocked_cell_rows: Vec<BlockedCellCoercivityRow>,
    pub magnetic_strip_eom_rows: Vec<MagneticStripRow>,
    pub all_small_field_coercive_and_controls_verified: bool,
}

/// Converts a physical Euclidean momentum `q in R^4` into the exact `2^4`-cell Bloch phase vector
/// `k_mu = 2 * (q . b_mu)` on `D_4` (`b_mu` = `D4_BASIS[mu]`) and `k_mu = 2 * q_mu` on `Z^4`.
pub fn euclidean_q_to_d4_2cell_bloch(q: [f64; 4]) -> [f64; 4] {
    let mut k = [0.0f64; 4];
    for mu in 0..4 {
        let mut dot = 0.0;
        for a in 0..4 {
            dot += q[a] * (D4_BASIS[mu][a] as f64);
        }
        k[mu] = 2.0 * dot;
    }
    k
}

pub fn run_balaban_coercivity_audit(smoke: bool) -> BalabanCoercivityReport {
    // Canonical 4D Brillouin zone sampling grid (12 points in full mode, including k = 0,
    // acoustic, edge, face, body-diagonal, and generic non-symmetric interior Bloch modes).
    let bz_points: Vec<[f64; 4]> = if smoke {
        vec![
            [0.0, 0.0, 0.0, 0.0],
            [0.5, 0.0, 0.0, 0.0],
            [PI, 0.0, 0.0, 0.0],
            [PI, PI, 0.0, 0.0],
            [PI, PI, PI, PI],
            [PI / 3.0, 2.0 * PI / 5.0, PI / 2.0, 3.0 * PI / 4.0],
        ]
    } else {
        vec![
            [0.0, 0.0, 0.0, 0.0],
            [0.4, 0.0, 0.0, 0.0],
            [0.0, 0.4, 0.4, 0.0],
            [PI / 2.0, 0.0, 0.0, 0.0],
            [PI / 2.0, PI / 2.0, 0.0, 0.0],
            [PI, 0.0, 0.0, 0.0],
            [0.0, PI, 0.0, 0.0],
            [PI, PI, 0.0, 0.0],
            [PI, PI, PI, 0.0],
            [PI, PI, PI, PI],
            [PI / 3.0, 2.0 * PI / 5.0, PI / 2.0, 3.0 * PI / 4.0],
            [0.7, 1.3, 2.1, 2.7],
        ]
    };
    // Physical Euclidean momentum q matched identically between D_4 and Z^4 for the acoustic Schur probe!
    let probe_q = [0.25f64, 0.15, 0.10, 0.05];
    let probe_q_sq = probe_q.iter().map(|x| x * x).sum::<f64>();
    let probe_k_z4 = [2.0 * probe_q[0], 2.0 * probe_q[1], 2.0 * probe_q[2], 2.0 * probe_q[3]];
    let probe_k_d4 = euclidean_q_to_d4_2cell_bloch(probe_q);
    let single_block: Vec<Vec<usize>> = vec![(0..16).collect()];

    // 1. Flat background (eps = 0) coercivity floors c_0 and broken-gauge (alpha_gf = 0) zero modes.
    let mut d4_c0 = f64::INFINITY;
    let mut z4_c0 = f64::INFINITY;
    let mut d4_h0_cache = Vec::with_capacity(bz_points.len());
    let mut z4_h0_cache = Vec::with_capacity(bz_points.len());

    for &k in &bz_points {
        let h_d4 = build_d4_2pow4_cell_hessian(0.0, k, 1.0);
        let h_z4 = build_z4_2pow4_cell_hessian(0.0, k, 1.0);
        let (ff_d4, _, _) = balaban_block_schur_audit(&h_d4, 16, 12, &single_block);
        let (ff_z4, _, _) = balaban_block_schur_audit(&h_z4, 16, 4, &single_block);
        d4_c0 = d4_c0.min(ff_d4);
        z4_c0 = z4_c0.min(ff_z4);
        d4_h0_cache.push(h_d4);
        z4_h0_cache.push(h_z4);
    }

    let d4_broken_h = build_d4_2pow4_cell_hessian(0.0, probe_k_d4, 0.0);
    let d4_broken_min = hermitian_eigenvalues(192, &d4_broken_h)[0];
    let z4_broken_h = build_z4_2pow4_cell_hessian(0.0, probe_k_z4, 0.0);
    let z4_broken_min = hermitian_eigenvalues(64, &z4_broken_h)[0];

    // Empirical 12-point BZ perturbation operator slope C_bg = max_{k in grid, eps in [0.05, 0.60]} ||Delta H_ff|| / eps.
    let mut d4_c_bg = 0.0f64;
    let mut z4_c_bg = 0.0f64;
    for &eps in &[0.05f64, 0.20, 0.40, 0.60] {
        for (idx, &k) in bz_points.iter().enumerate() {
            let h_d4 = build_d4_2pow4_cell_hessian(eps, k, 1.0);
            let h_z4 = build_z4_2pow4_cell_hessian(eps, k, 1.0);
            d4_c_bg = d4_c_bg.max(fluctuation_perturbation_norm(&d4_h0_cache[idx], &h_d4, 16, 12) / eps);
            z4_c_bg = z4_c_bg.max(fluctuation_perturbation_norm(&z4_h0_cache[idx], &h_z4, 16, 4) / eps);
        }
    }
    let d4_eps_cert = d4_c0 / d4_c_bg;
    let z4_eps_cert = z4_c0 / z4_c_bg;

    // 2. Continuous eps scan across [0.00, 0.60] + large-field paramagnetic instability controls
    //    on the periodic staggered zero-net-flux (+eps, -eps) 2^4 blocked cell.
    let eps_list: &[f64] = &[0.00, 0.05, 0.10, 0.20, 0.30, 0.45, 0.60, 1.20, 2.20];
    let mut blocked_rows = Vec::with_capacity(eps_list.len());
    for &eps in eps_list {
        let mut d4_min_bz = f64::INFINITY;
        let mut z4_min_bz = f64::INFINITY;
        let mut d4_k0 = 0.0;
        let mut z4_k0 = 0.0;
        for (idx, &k) in bz_points.iter().enumerate() {
            let h_d4 = build_d4_2pow4_cell_hessian(eps, k, 1.0);
            let h_z4 = build_z4_2pow4_cell_hessian(eps, k, 1.0);
            let (ff_d4, _, _) = balaban_block_schur_audit(&h_d4, 16, 12, &single_block);
            let (ff_z4, _, _) = balaban_block_schur_audit(&h_z4, 16, 4, &single_block);
            if idx == 0 {
                d4_k0 = ff_d4;
                z4_k0 = ff_z4;
            }
            d4_min_bz = d4_min_bz.min(ff_d4);
            z4_min_bz = z4_min_bz.min(ff_z4);
        }
        let h_d4_ac = build_d4_2pow4_cell_hessian(eps, probe_k_d4, 1.0);
        let (ff_d4_ac, schur_d4_ac, _) = balaban_block_schur_audit(&h_d4_ac, 16, 12, &single_block);
        let h_z4_ac = build_z4_2pow4_cell_hessian(eps, probe_k_z4, 1.0);
        let (ff_z4_ac, schur_z4_ac, _) = balaban_block_schur_audit(&h_z4_ac, 16, 4, &single_block);

        blocked_rows.push(BlockedCellCoercivityRow {
            field_strength_eps: eps,
            d4_fluct_min_eig_over_bz: d4_min_bz,
            d4_fluct_min_eig_k0: d4_k0,
            d4_schur_acoustic_eig_matched_q: if ff_d4_ac > 1e-9 { Some(schur_d4_ac) } else { None },
            d4_empirical_12pt_lower_bound: d4_c0 - d4_c_bg * eps,
            d4_strictly_coercive: d4_min_bz > 0.0,
            z4_fluct_min_eig_over_bz: z4_min_bz,
            z4_fluct_min_eig_k0: z4_k0,
            z4_schur_acoustic_eig_matched_q: if ff_z4_ac > 1e-9 { Some(schur_z4_ac) } else { None },
            z4_empirical_12pt_lower_bound: z4_c0 - z4_c_bg * eps,
            z4_strictly_coercive: z4_min_bz > 0.0,
        });
    }

    // Dedicated large-field paramagnetic instability witness: eps = 2.6 on D_4 and Z^4.
    let d4_instab_eps = 2.60f64;
    let h_d4_instab = build_d4_2pow4_cell_hessian(d4_instab_eps, [0.0; 4], 1.0);
    let (d4_instab_min, _, _) = balaban_block_schur_audit(&h_d4_instab, 16, 12, &single_block);

    let z4_instab_eps = 2.60f64;
    let h_z4_instab = build_z4_2pow4_cell_hessian(z4_instab_eps, [0.0; 4], 1.0);
    let (z4_instab_min, _, _) = balaban_block_schur_audit(&h_z4_instab, 16, 4, &single_block);

    // 3. Exact nonlinear SU(2) Wilson EOM Magnetic-Bloch Torus audit (D_cov^* F_bg = 0 to 1e-14!).
    let strip_specs: &[(usize, f64)] = if smoke {
        &[(8, 0.0), (12, 2.0 * PI / 12.0), (8, 2.0 * PI / 8.0), (4, 2.0 * PI / 4.0)]
    } else {
        &[
            (12, 0.0),
            (24, 2.0 * PI / 24.0),
            (16, 2.0 * PI / 16.0),
            (12, 2.0 * PI / 12.0),
            (10, 2.0 * PI / 10.0),
            (8, 2.0 * PI / 8.0),
            (6, 2.0 * PI / 6.0),
            (4, 2.0 * PI / 4.0),
        ]
    };
    let strip_ks: &[[f64; 4]] = &[
        [0.0, 0.0, 0.0, 0.0],
        [0.4, 0.3, 0.2, 0.1],
        [PI, 0.0, PI / 2.0, 0.0],
        [PI, PI, PI, PI],
    ];
    let mut strip_rows = Vec::new();
    for &(l0, eps) in strip_specs {
        let blocks: Vec<Vec<usize>> = (0..(l0 / 2)).map(|b| vec![2 * b, 2 * b + 1]).collect();
        let (h_d4_a0, nd_d4, eom_d4) = build_d4_magnetic_strip_hessian(l0, eps, [0.0; 4], 0.0);
        let eigs_d4_a0 = hermitian_eigenvalues(nd_d4, &h_d4_a0);
        let broken_d4 = eigs_d4_a0.iter().map(|x| x.abs()).fold(f64::INFINITY, f64::min);
        let mut min_ff_d4 = f64::INFINITY;
        let mut unproj_k0_d4 = 0.0;
        let mut schur_ac_d4 = None;
        for (ki, &k) in strip_ks.iter().enumerate() {
            let (h_d4, _, _) = build_d4_magnetic_strip_hessian(l0, eps, k, 1.0);
            let (ff, sc, full) = balaban_block_schur_audit(&h_d4, l0, 12, &blocks);
            if ki == 0 {
                unproj_k0_d4 = full;
            }
            if ki == 1 && ff > 1e-9 {
                schur_ac_d4 = Some(sc);
            }
            min_ff_d4 = min_ff_d4.min(ff);
        }
        strip_rows.push(MagneticStripRow {
            lattice: "D4".to_string(),
            strip_length_l0: l0,
            field_strength_eps: eps,
            max_nonlinear_eom_residual: eom_d4,
            broken_gauge_alpha0_min_eig: broken_d4,
            unprojected_k0_min_eig: unproj_k0_d4,
            balaban_fluct_min_eig_over_bz: min_ff_d4,
            balaban_schur_min_eig_at_nonzero_k: schur_ac_d4,
            strictly_coercive_on_fluct_subspace: min_ff_d4 > 0.0,
        });

        let (h_z4_a0, nd_z4, eom_z4) = build_z4_magnetic_strip_hessian(l0, eps, [0.0; 4], 0.0);
        let eigs_z4_a0 = hermitian_eigenvalues(nd_z4, &h_z4_a0);
        let broken_z4 = eigs_z4_a0.iter().map(|x| x.abs()).fold(f64::INFINITY, f64::min);
        let mut min_ff_z4 = f64::INFINITY;
        let mut unproj_k0_z4 = 0.0;
        let mut schur_ac_z4 = None;
        for (ki, &k) in strip_ks.iter().enumerate() {
            let (h_z4, _, _) = build_z4_magnetic_strip_hessian(l0, eps, k, 1.0);
            let (ff, sc, full) = balaban_block_schur_audit(&h_z4, l0, 4, &blocks);
            if ki == 0 {
                unproj_k0_z4 = full;
            }
            if ki == 1 && ff > 1e-9 {
                schur_ac_z4 = Some(sc);
            }
            min_ff_z4 = min_ff_z4.min(ff);
        }
        strip_rows.push(MagneticStripRow {
            lattice: "Z4".to_string(),
            strip_length_l0: l0,
            field_strength_eps: eps,
            max_nonlinear_eom_residual: eom_z4,
            broken_gauge_alpha0_min_eig: broken_z4,
            unprojected_k0_min_eig: unproj_k0_z4,
            balaban_fluct_min_eig_over_bz: min_ff_z4,
            balaban_schur_min_eig_at_nonzero_k: schur_ac_z4,
            strictly_coercive_on_fluct_subspace: min_ff_z4 > 0.0,
        });
    }

    let small_ok = blocked_rows
        .iter()
        .filter(|r| r.field_strength_eps <= 0.60 + 1e-12)
        .all(|r| {
            r.d4_strictly_coercive
                && r.z4_strictly_coercive
                && r.d4_fluct_min_eig_over_bz + 1e-9 >= r.d4_empirical_12pt_lower_bound
                && r.z4_fluct_min_eig_over_bz + 1e-9 >= r.z4_empirical_12pt_lower_bound
        });
    let controls_ok = d4_broken_min.abs() < 1e-11
        && z4_broken_min.abs() < 1e-11
        && d4_instab_min < 0.0
        && z4_instab_min < 0.0
        && strip_rows.iter().all(|r| r.max_nonlinear_eom_residual < 1e-12);

    BalabanCoercivityReport {
        blocked_cell_background_type:
            "periodic staggered zero-net-flux (+eps, -eps) dipole curvature probe on 2^4 cell"
                .to_string(),
        matched_acoustic_probe_q: probe_q,
        matched_acoustic_probe_q_norm_sq: probe_q_sq,
        d4_2pow4_dof: 192,
        d4_2pow4_fluct_dof: 180,
        z4_2pow4_dof: 64,
        z4_2pow4_fluct_dof: 60,
        bz_momentum_points_tested: bz_points.len(),
        d4_flat_coercivity_floor_c0: d4_c0,
        z4_flat_coercivity_floor_c0: z4_c0,
        d4_empirical_perturbation_slope_c_bg: d4_c_bg,
        z4_empirical_perturbation_slope_c_bg: z4_c_bg,
        d4_empirical_12pt_eps_threshold: d4_eps_cert,
        z4_empirical_12pt_eps_threshold: z4_eps_cert,
        d4_broken_gauge_alpha0_min_eig: d4_broken_min,
        z4_broken_gauge_alpha0_min_eig: z4_broken_min,
        d4_large_field_instability_eps: d4_instab_eps,
        d4_large_field_instability_min_eig: d4_instab_min,
        z4_large_field_instability_eps: z4_instab_eps,
        z4_large_field_instability_min_eig: z4_instab_min,
        blocked_cell_rows: blocked_rows,
        magnetic_strip_eom_rows: strip_rows,
        all_small_field_coercive_and_controls_verified: small_ok && controls_ok,
    }
}

#[cfg(test)]
mod continuum_normalization_tests {
    use super::*;

    /// Verifies C1: at small Euclidean momentum `q = (1e-3, 0, 0, 0)`, BOTH transverse AND
    /// longitudinal `D_4` acoustic eigenvalues match `1.0 * |q|^2 + O(|q|^4)` identically to `Z^4`
    /// (fixing the 4x normalization error `norm_d4_plaq = 3/2`), AND as `L_0 -> infinity` the
    /// lowest spin-1 Landau level ratio `lambda_min / (-eps)` converges to `1.0` on BOTH `D_4` and `Z^4`.
    #[test]
    fn test_d4_continuum_dispersion_and_universal_nielsen_olesen_landau_limit() {
        let q = [1e-3f64, 0.0, 0.0, 0.0];
        let q2 = q[0] * q[0];
        let k_d4 = euclidean_q_to_d4_2cell_bloch(q);
        let k_z4 = [2.0 * q[0], 0.0, 0.0, 0.0];

        // 1. Feynman gauge (alpha_gf = 1.0): all 4 acoustic polarizations must equal 1.0 * |q|^2!
        let h_d4_1 = build_d4_2pow4_cell_hessian(0.0, k_d4, 1.0);
        let eigs_d4_1 = hermitian_eigenvalues(192, &h_d4_1);
        let h_z4_1 = build_z4_2pow4_cell_hessian(0.0, k_z4, 1.0);
        let eigs_z4_1 = hermitian_eigenvalues(64, &h_z4_1);
        for mode in 0..4 {
            assert!(
                (eigs_d4_1[mode] / q2 - 1.0).abs() < 1e-4,
                "D_4 Feynman acoustic mode {mode} mismatch: ratio={}",
                eigs_d4_1[mode] / q2
            );
            assert!(
                (eigs_z4_1[mode] / q2 - 1.0).abs() < 1e-4,
                "Z^4 Feynman acoustic mode {mode} mismatch: ratio={}",
                eigs_z4_1[mode] / q2
            );
        }

        // 2. Separate transverse vs longitudinal check (alpha_gf = 2.0): 3 transverse at 1.0 |q|^2,
        //    1 longitudinal at 2.0 |q|^2!
        let h_d4_2 = build_d4_2pow4_cell_hessian(0.0, k_d4, 2.0);
        let eigs_d4_2 = hermitian_eigenvalues(192, &h_d4_2);
        for mode in 0..3 {
            assert!(
                (eigs_d4_2[mode] / q2 - 1.0).abs() < 1e-4,
                "D_4 transverse mode {mode} must stay 1.0*|q|^2 at alpha_gf=2: ratio={}",
                eigs_d4_2[mode] / q2
            );
        }
        assert!(
            (eigs_d4_2[3] / q2 - 2.0).abs() < 1e-4,
            "D_4 longitudinal mode must scale to 2.0*|q|^2 at alpha_gf=2: ratio={}",
            eigs_d4_2[3] / q2
        );

        // 3. Universal continuum spin-1 Nielsen-Olesen lowest Landau level ratio lambda_min / (-eps) -> 1.0!
        let mut prev_d4_err = f64::INFINITY;
        let mut prev_z4_err = f64::INFINITY;
        for &l0 in &[12usize, 16, 24, 32] {
            let eps = 2.0 * PI / (l0 as f64);
            let (hd, nd, eom_d) = build_d4_magnetic_strip_hessian(l0, eps, [0.0; 4], 1.0);
            let (hz, nz, eom_z) = build_z4_magnetic_strip_hessian(l0, eps, [0.0; 4], 1.0);
            assert!(eom_d < 1e-12 && eom_z < 1e-12);
            let ratio_d4 = hermitian_eigenvalues(nd, &hd)[0] / (-eps);
            let ratio_z4 = hermitian_eigenvalues(nz, &hz)[0] / (-eps);
            let err_d4 = (ratio_d4 - 1.0).abs();
            let err_z4 = (ratio_z4 - 1.0).abs();
            assert!(err_d4 < prev_d4_err, "D_4 Landau ratio must converge to 1.0 as L_0 grows: {ratio_d4}");
            assert!(err_z4 < prev_z4_err, "Z^4 Landau ratio must converge to 1.0 as L_0 grows: {ratio_z4}");
            prev_d4_err = err_d4;
            prev_z4_err = err_z4;
        }
        assert!(prev_d4_err < 0.025, "D_4 L_0=32 Landau ratio error too large: {prev_d4_err}");
        assert!(prev_z4_err < 0.025, "Z^4 L_0=32 Landau ratio error too large: {prev_z4_err}");
    }
}
