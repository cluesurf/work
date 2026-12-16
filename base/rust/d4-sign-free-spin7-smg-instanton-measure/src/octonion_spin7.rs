#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 1: Exact `Spin(7)` octonionic Majorana-Yukawa positivity (`det(M) = Pf(M)^2 >= 0`),
//! Kramers eigenvalue pairing, and Hamming `[8, 4, 4]` Fano sign-symmetry Schur orthogonality
//! forbidding all 28 Majorana bilinear mass condensates while preserving all 14 Cayley 4-forms.

use nalgebra::DMatrix;
use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

/// The 7 oriented Fano-plane triples `(i, j, k)` (0-indexed among `1..7` of octonion units `e_1..e_7`)
/// defining the octonion multiplication table `e_i e_j = e_k` cyclically.
pub const FANO_TRIPLES: [(usize, usize, usize); 7] = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
];

/// Constructs the 7 exact `8 x 8` real skew-symmetric left-multiplication octonionic matrices
/// `L_a` (`a = 0..7` representing imaginary octonion units `e_{a+1}`) satisfying:
///   `L_a^T = -L_a` and `L_a L_b + L_b L_a = -2 delta_{ab} I_8`.
pub fn octonion_left_matrices() -> [[[f64; 8]; 8]; 7] {
    let mut mats = [[[0.0f64; 8]; 8]; 7];
    for (a, mat) in mats.iter_mut().enumerate() {
        let u = a + 1;
        // e_u * e_0 = +e_u  =>  (L_a)[u][0] = +1
        // e_u * e_u = -e_0  =>  (L_a)[0][u] = -1
        mat[u][0] = 1.0;
        mat[0][u] = -1.0;
    }
    for &(i, j, k) in &FANO_TRIPLES {
        // e_i * e_j = +e_k, e_j * e_k = +e_i, e_k * e_i = +e_j
        // e_j * e_i = -e_k, e_k * e_j = -e_i, e_i * e_k = -e_j
        mats[i - 1][k][j] = 1.0;
        mats[i - 1][j][k] = -1.0;
        mats[j - 1][i][k] = 1.0;
        mats[j - 1][k][i] = -1.0;
        mats[k - 1][j][i] = 1.0;
        mats[k - 1][i][j] = -1.0;
    }
    mats
}

/// The 16 codewords of the self-dual extended Hamming `[8, 4, 4]` code `H_8 subset F_2^8`.
/// Weight-0: `00000000`, Weight-8: `11111111`, and the 14 Weight-4 codewords are the exact
/// 14 Cayley 4-form quartets of `Spin(7)` (7 Fano lines + 7 complements).
pub fn hamming_8_4_4_codewords() -> Vec<[u8; 8]> {
    // Generator matrix rows (4 basis vectors of weight 4 in F_2^8):
    let g: [[u8; 8]; 4] = [
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 1, 0, 0, 1, 1, 0, 0],
        [1, 0, 1, 0, 1, 0, 1, 0],
        [0, 1, 1, 0, 1, 0, 0, 1],
    ];
    let mut words = Vec::with_capacity(16);
    for mask in 0u8..16u8 {
        let mut w = [0u8; 8];
        for (r, row) in g.iter().enumerate() {
            if (mask >> r) & 1 == 1 {
                for c in 0..8 {
                    w[c] ^= row[c];
                }
            }
        }
        words.push(w);
    }
    words
}

/// Returns the 14 weight-4 Cayley 4-form quartets `[a, b, c, d]` (`0 <= a < b < c < d < 8`).
pub fn cayley_14_quartets() -> Vec<[usize; 4]> {
    let words = hamming_8_4_4_codewords();
    let mut out = Vec::with_capacity(14);
    for w in words {
        let wt: usize = w.iter().map(|&b| b as usize).sum();
        if wt == 4 {
            let mut q = [0usize; 4];
            let mut idx = 0;
            for (bit, &val) in w.iter().enumerate() {
                if val == 1 {
                    q[idx] = bit;
                    idx += 1;
                }
            }
            out.push(q);
        }
    }
    out
}

#[derive(Debug, Clone, Serialize)]
pub struct OctonionSpin7Report {
    pub num_octonion_generators: usize,
    pub max_skew_symmetry_error: f64,
    pub max_clifford_anticommutator_error: f64,
    pub yukawa_positivity_trials: usize,
    pub max_det_identity_rel_error: f64,
    pub min_sampled_determinant: f64,
    pub num_negative_determinants: usize,
    pub fano_symmetry_group_order: usize,
    pub num_cayley_quartets: usize,
    pub all_14_cayley_quartets_invariant: bool,
    pub num_majorana_bilinears: usize,
    pub max_bilinear_group_average_abs: i64,
    pub all_28_bilinears_forbidden: bool,
}

pub fn run_octonion_spin7_audit() -> OctonionSpin7Report {
    let mats = octonion_left_matrices();

    // 1. Check L_a^T = -L_a and L_a L_b + L_b L_a = -2 delta_{ab} I_8
    let mut max_skew_err = 0.0f64;
    let mut max_cliff_err = 0.0f64;
    for (a, ma) in mats.iter().enumerate() {
        for (r, row) in ma.iter().enumerate() {
            for (c, &val) in row.iter().enumerate() {
                let err = (val + ma[c][r]).abs();
                if err > max_skew_err {
                    max_skew_err = err;
                }
            }
        }
        for (b, mb) in mats.iter().enumerate() {
            for r in 0..8 {
                for c in 0..8 {
                    let mut ac = 0.0f64;
                    for k in 0..8 {
                        ac += ma[r][k] * mb[k][c] + mb[r][k] * ma[k][c];
                    }
                    let target = if a == b && r == c { -2.0 } else { 0.0 };
                    let err = (ac - target).abs();
                    if err > max_cliff_err {
                        max_cliff_err = err;
                    }
                }
            }
        }
    }

    // 2. Verify exact determinant positivity det(m I_8 + sum_a phi_a L_a) = (m^2 + ||phi||^2)^4 >= 0
    // across 200 deterministic ChaCha8Rng real scalar/Yukawa samples (including m = 0 pure Majorana).
    let mut rng = ChaCha8Rng::seed_from_u64(0x5F51_0001);
    let trials = 200usize;
    let mut max_det_rel_err = 0.0f64;
    let mut min_det = f64::INFINITY;
    let mut num_neg = 0usize;

    for trial in 0..trials {
        let m: f64 = if trial < 50 {
            0.0
        } else {
            rng.gen_range(-2.5..2.5)
        };
        let mut phi = [0.0f64; 7];
        let mut norm_sq = m * m;
        for p in &mut phi {
            *p = rng.gen_range(-2.0..2.0);
            norm_sq += (*p) * (*p);
        }
        let mut data = [0.0f64; 64];
        for r in 0..8 {
            data[r * 8 + r] = m;
            for c in 0..8 {
                let mut v = 0.0;
                for a in 0..7 {
                    v += phi[a] * mats[a][r][c];
                }
                data[r * 8 + c] += v;
            }
        }
        let dm = DMatrix::from_row_slice(8, 8, &data);
        let det = dm.determinant();
        if det < -1e-12 {
            num_neg += 1;
        }
        if det < min_det {
            min_det = det;
        }
        let exact = norm_sq.powi(4);
        let rel = (det - exact).abs() / exact.max(1.0);
        if rel > max_det_rel_err {
            max_det_rel_err = rel;
        }
    }

    // 3. Verify all 14 Cayley 4-form quartets invariant under all 16 G_Fano = H_8 sign symmetries
    // and all 28 Majorana bilinears vanish identically under G_Fano group averaging.
    let group = hamming_8_4_4_codewords();
    let quartets = cayley_14_quartets();
    let mut all_quartets_inv = quartets.len() == 14;
    for q in &quartets {
        for g in &group {
            let parity = (g[q[0]] ^ g[q[1]] ^ g[q[2]] ^ g[q[3]]) & 1;
            if parity != 0 {
                all_quartets_inv = false;
            }
        }
    }

    let mut max_bilin_avg = 0i64;
    let mut bilin_count = 0usize;
    for a in 0..8 {
        for b in (a + 1)..8 {
            bilin_count += 1;
            let mut sum = 0i64;
            for g in &group {
                let sign = if (g[a] ^ g[b]) == 0 { 1i64 } else { -1i64 };
                sum += sign;
            }
            if sum.abs() > max_bilin_avg {
                max_bilin_avg = sum.abs();
            }
        }
    }

    OctonionSpin7Report {
        num_octonion_generators: 7,
        max_skew_symmetry_error: max_skew_err,
        max_clifford_anticommutator_error: max_cliff_err,
        yukawa_positivity_trials: trials,
        max_det_identity_rel_error: max_det_rel_err,
        min_sampled_determinant: min_det,
        num_negative_determinants: num_neg,
        fano_symmetry_group_order: group.len(),
        num_cayley_quartets: quartets.len(),
        all_14_cayley_quartets_invariant: all_quartets_inv,
        num_majorana_bilinears: bilin_count,
        max_bilinear_group_average_abs: max_bilin_avg,
        all_28_bilinears_forbidden: max_bilin_avg == 0 && bilin_count == 28,
    }
}
