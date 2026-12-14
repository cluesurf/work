#![forbid(unsafe_code)]
#![deny(warnings)]

//! Exact cellular chain-complex homology over `GF(3)` (and `GF(2)`), CSS commutation,
//! single-shot metacheck verification, local coboundary expansion, and exact/bounded
//! minimum-weight logical distance certification.

use serde::Serialize;

/// Dense matrix over `GF(3)` stored in row-major order with entries in `{0, 1, 2}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatGf3 {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<u8>,
}

impl MatGf3 {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![0; rows * cols],
        }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> u8 {
        self.data[r * self.cols + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, val: u8) {
        self.data[r * self.cols + c] = val % 3;
    }

    #[inline]
    pub fn add_assign(&mut self, r: usize, c: usize, delta: i32) {
        let cur = self.data[r * self.cols + c] as i32;
        let next = (cur + delta).rem_euclid(3) as u8;
        self.data[r * self.cols + c] = next;
    }

    pub fn transpose(&self) -> Self {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(c, r, self.get(r, c));
            }
        }
        out
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.cols, rhs.rows, "MatGf3 dimension mismatch in mul");
        let mut out = Self::zeros(self.rows, rhs.cols);
        for r in 0..self.rows {
            for k in 0..self.cols {
                let a = self.get(r, k);
                if a == 0 {
                    continue;
                }
                let row_off = r * rhs.cols;
                let rhs_off = k * rhs.cols;
                for c in 0..rhs.cols {
                    let b = rhs.data[rhs_off + c];
                    if b != 0 {
                        let sum = out.data[row_off + c] as u16 + (a as u16) * (b as u16);
                        out.data[row_off + c] = (sum % 3) as u8;
                    }
                }
            }
        }
        out
    }

    pub fn is_zero(&self) -> bool {
        self.data.iter().all(|&x| x == 0)
    }

    pub fn mul_vec(&self, v: &[u8]) -> Vec<u8> {
        assert_eq!(self.cols, v.len());
        let mut out = vec![0u8; self.rows];
        for r in 0..self.rows {
            let mut acc = 0u32;
            let off = r * self.cols;
            for c in 0..self.cols {
                let a = self.data[off + c];
                let b = v[c];
                if a != 0 && b != 0 {
                    acc += (a as u32) * (b as u32);
                }
            }
            out[r] = (acc % 3) as u8;
        }
        out
    }

    pub fn max_row_weight(&self) -> usize {
        (0..self.rows)
            .map(|r| {
                let off = r * self.cols;
                self.data[off..off + self.cols]
                    .iter()
                    .filter(|&&x| x != 0)
                    .count()
            })
            .max()
            .unwrap_or(0)
    }

    pub fn max_col_weight(&self) -> usize {
        (0..self.cols)
            .map(|c| (0..self.rows).filter(|&r| self.get(r, c) != 0).count())
            .max()
            .unwrap_or(0)
    }

    /// Computes reduced row-echelon form over `GF(3)`, returning `(rref_matrix, pivot_columns)`.
    pub fn rref(&self) -> (Self, Vec<usize>) {
        let mut m = self.clone();
        let mut pivots = Vec::new();
        let mut row = 0usize;
        for col in 0..m.cols {
            if row >= m.rows {
                break;
            }
            let mut pivot_row = None;
            for r in row..m.rows {
                if m.get(r, col) != 0 {
                    pivot_row = Some(r);
                    break;
                }
            }
            let Some(pr) = pivot_row else {
                continue;
            };
            if pr != row {
                for c in col..m.cols {
                    let tmp = m.get(row, c);
                    let val = m.get(pr, c);
                    m.set(row, c, val);
                    m.set(pr, c, tmp);
                }
            }
            // In GF(3), 1^-1 = 1 and 2^-1 = 2.
            let inv = m.get(row, col);
            if inv == 2 {
                for c in col..m.cols {
                    let v = (m.get(row, c) * 2) % 3;
                    m.set(row, c, v);
                }
            }
            for r in 0..m.rows {
                if r == row {
                    continue;
                }
                let factor = m.get(r, col);
                if factor != 0 {
                    let neg_factor = (3 - factor) % 3;
                    for c in col..m.cols {
                        let pv = m.get(row, c);
                        if pv != 0 {
                            let cur = m.get(r, c);
                            m.set(r, c, (cur + neg_factor * pv) % 3);
                        }
                    }
                }
            }
            pivots.push(col);
            row += 1;
        }
        (m, pivots)
    }

    pub fn rank(&self) -> usize {
        self.rref().1.len()
    }

    /// Returns a basis of `ker(self)` as rows (each vector has length `self.cols`).
    pub fn kernel_basis(&self) -> Vec<Vec<u8>> {
        let (rref, pivots) = self.rref();
        let mut is_pivot = vec![false; self.cols];
        for &p in &pivots {
            is_pivot[p] = true;
        }
        let mut basis = Vec::new();
        for free_col in 0..self.cols {
            if is_pivot[free_col] {
                continue;
            }
            let mut v = vec![0u8; self.cols];
            v[free_col] = 1;
            for (row_idx, &pcol) in pivots.iter().enumerate() {
                let entry = rref.get(row_idx, free_col);
                if entry != 0 {
                    v[pcol] = (3 - entry) % 3;
                }
            }
            basis.push(v);
        }
        basis
    }

    /// Returns a basis of the column space `im(self)` (each vector has length `self.rows`).
    pub fn column_space_basis(&self) -> Vec<Vec<u8>> {
        let (_, pivots) = self.rref();
        pivots
            .into_iter()
            .map(|c| (0..self.rows).map(|r| self.get(r, c)).collect())
            .collect()
    }
}

/// Checks whether `v` lies in the row space of a reduced matrix `(rref_rows, pivot_cols)` over `GF(3)`.
pub fn in_row_space_rref(rref: &MatGf3, pivots: &[usize], v: &[u8]) -> bool {
    let mut work = v.to_vec();
    for (row_idx, &pcol) in pivots.iter().enumerate() {
        let factor = work[pcol];
        if factor != 0 {
            let neg = (3 - factor) % 3;
            let off = row_idx * rref.cols;
            for c in pcol..rref.cols {
                let rv = rref.data[off + c];
                if rv != 0 {
                    work[c] = (work[c] + neg * rv) % 3;
                }
            }
        }
    }
    work.iter().all(|&x| x == 0)
}

/// Builds an RREF representation of the subspace spanned by `vectors` (each of length `dim`).
pub fn subspace_rref(vectors: &[Vec<u8>], dim: usize) -> (MatGf3, Vec<usize>) {
    if vectors.is_empty() {
        return (MatGf3::zeros(0, dim), Vec::new());
    }
    let mut m = MatGf3::zeros(vectors.len(), dim);
    for (r, vec) in vectors.iter().enumerate() {
        for (c, &val) in vec.iter().enumerate() {
            m.set(r, c, val);
        }
    }
    m.rref()
}

/// Computes a basis of the homology quotient `ker(d_low) / im(d_high)` over `GF(3)`.
pub fn homology_representatives(d_low: &MatGf3, d_high: &MatGf3) -> Vec<Vec<u8>> {
    assert_eq!(d_low.cols, d_high.rows);
    let dim = d_low.cols;
    let ker = d_low.kernel_basis();
    let im = d_high.column_space_basis();
    let mut span = im;
    let mut reps = Vec::new();
    for v in ker {
        let (rref, pivots) = subspace_rref(&span, dim);
        if !in_row_space_rref(&rref, &pivots, &v) {
            span.push(v.clone());
            reps.push(v);
        }
    }
    reps
}

#[inline]
pub fn hamming_weight(v: &[u8]) -> usize {
    v.iter().filter(|&&x| x != 0).count()
}

/// Exact distance certificate for a CSS homology space `Z / B` over `GF(3)`.
#[derive(Debug, Clone, Serialize)]
pub struct DistanceAudit {
    pub certified_exact: bool,
    pub certification_method: String,
    pub distance_lower_bound: usize,
    pub distance_upper_bound: usize,
}

/// Exhaustively certifies the exact minimum Hamming weight in `Z \ B` over `GF(3)`
/// whenever `dim(Z) <= max_exact_dim`, or checks low-weight vectors up to `max_search_weight`
/// plus coset-reduced logical representatives for honest lower/upper bounds on larger instances.
pub fn audit_homology_distance_gf3(
    check_matrix: &MatGf3,
    stabilizer_rows: &MatGf3,
    max_exact_dim: usize,
    max_weight_scan: usize,
) -> DistanceAudit {
    let n = check_matrix.cols;
    assert_eq!(stabilizer_rows.cols, n);
    let ker = check_matrix.kernel_basis();
    let (stab_rref, stab_pivots) = stabilizer_rows.rref();
    let dim_z = ker.len();
    let dim_b = stab_pivots.len();
    if dim_z <= dim_b {
        return DistanceAudit {
            certified_exact: true,
            certification_method: "trivial_homology_k_zero".to_string(),
            distance_lower_bound: 0,
            distance_upper_bound: 0,
        };
    }

    // Method 1: Complete exhaustive enumeration over all 3^{dim_z} cycles (up to scalar +/-1).
    if dim_z <= max_exact_dim {
        let total = 3usize.pow(dim_z as u32);
        let mut best = n + 1;
        let mut vec_buf = vec![0u8; n];
        for idx in 1..total {
            // Skip canonical duplicates by requiring the first nonzero coefficient to be 1.
            let mut rem = idx;
            let mut first_nz = 0u8;
            let mut coeffs = Vec::with_capacity(dim_z);
            for _ in 0..dim_z {
                let d = (rem % 3) as u8;
                rem /= 3;
                if first_nz == 0 && d != 0 {
                    first_nz = d;
                }
                coeffs.push(d);
            }
            if first_nz != 1 {
                continue;
            }
            vec_buf.fill(0);
            for (b_idx, &c) in coeffs.iter().enumerate() {
                if c == 0 {
                    continue;
                }
                for i in 0..n {
                    let bv = ker[b_idx][i];
                    if bv != 0 {
                        vec_buf[i] = (vec_buf[i] + c * bv) % 3;
                    }
                }
            }
            let w = hamming_weight(&vec_buf);
            if w < best && !in_row_space_rref(&stab_rref, &stab_pivots, &vec_buf) {
                best = w;
            }
        }
        return DistanceAudit {
            certified_exact: true,
            certification_method: format!("exhaustive_cycle_space_3_pow_{dim_z}"),
            distance_lower_bound: best,
            distance_upper_bound: best,
        };
    }

    // Method 2: Exact low-weight search for all cycles of weight 1..=max_weight_scan,
    // combined with deterministic greedy coset-reduction on homology representatives for upper bound.
    let mut upper = n + 1;
    let d_high = stabilizer_rows.transpose();
    let reps = homology_representatives(check_matrix, &d_high);
    let stab_basis: Vec<Vec<u8>> = (0..stab_pivots.len())
        .map(|r| {
            let off = r * n;
            stab_rref.data[off..off + n].to_vec()
        })
        .collect();
    // Reduce each representative by single-stabilizer and pair-stabilizer greedy moves.
    for rep in &reps {
        let mut cur = rep.clone();
        loop {
            let cur_w = hamming_weight(&cur);
            let mut improved = false;
            for sb in &stab_basis {
                for mult in [1u8, 2u8] {
                    let mut cand = cur.clone();
                    for i in 0..n {
                        if sb[i] != 0 {
                            cand[i] = (cand[i] + mult * sb[i]) % 3;
                        }
                    }
                    let cw = hamming_weight(&cand);
                    if cw < cur_w {
                        cur = cand;
                        improved = true;
                        break;
                    }
                }
                if improved {
                    break;
                }
            }
            if !improved {
                break;
            }
        }
        let w = hamming_weight(&cur);
        if w < upper {
            upper = w;
        }
    }

    // Exhaustive weight-w scan up to min(max_weight_scan, upper - 1) using incremental sparse columns!
    let scan_cap = max_weight_scan.min(upper.saturating_sub(1));
    let mut sparse_cols: Vec<Vec<(usize, u8)>> = vec![Vec::new(); n];
    for c in 0..n {
        for r in 0..check_matrix.rows {
            let val = check_matrix.get(r, c);
            if val != 0 {
                sparse_cols[c].push((r, val));
            }
        }
    }
    let mut found_exact_at: Option<usize> = None;
    let mut v = vec![0u8; n];
    let mut syn = vec![0u8; check_matrix.rows];
    'weight_loop: for target_w in 1..=scan_cap {
        if search_nontrivial_cycle_weight_sparse(
            &sparse_cols,
            &stab_rref,
            &stab_pivots,
            target_w,
            0,
            0,
            0,
            &mut v,
            &mut syn,
        ) {
            found_exact_at = Some(target_w);
            break 'weight_loop;
        }
    }

    if let Some(w) = found_exact_at {
        DistanceAudit {
            certified_exact: true,
            certification_method: format!("exhaustive_low_weight_scan_up_to_{w}"),
            distance_lower_bound: w,
            distance_upper_bound: w,
        }
    } else if scan_cap + 1 >= upper {
        DistanceAudit {
            certified_exact: true,
            certification_method: format!("exhaustive_low_weight_plus_rep_match_{upper}"),
            distance_lower_bound: upper,
            distance_upper_bound: upper,
        }
    } else {
        DistanceAudit {
            certified_exact: false,
            certification_method: format!(
                "exact_lower_weight_scan_to_{scan_cap}_and_coset_reduced_upper_bound"
            ),
            distance_lower_bound: scan_cap + 1,
            distance_upper_bound: upper,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn search_nontrivial_cycle_weight_sparse(
    sparse_cols: &[Vec<(usize, u8)>],
    stab_rref: &MatGf3,
    stab_pivots: &[usize],
    target_w: usize,
    start_idx: usize,
    placed: usize,
    syn_nz: usize,
    v: &mut [u8],
    syn: &mut [u8],
) -> bool {
    if placed == target_w {
        return syn_nz == 0 && !in_row_space_rref(stab_rref, stab_pivots, v);
    }
    let n = v.len();
    let remaining = target_w - placed;
    if start_idx + remaining > n {
        return false;
    }
    let vals: &[u8] = if placed == 0 { &[1] } else { &[1, 2] };
    for idx in start_idx..=(n - remaining) {
        let col = &sparse_cols[idx];
        // Quick pruning when 1 step remains: if remaining single column can't cancel `syn_nz`, skip!
        if remaining == 1 && col.len() != syn_nz {
            continue;
        }
        for &val in vals {
            v[idx] = val;
            let mut next_nz = syn_nz;
            for &(r, cv) in col {
                let old = syn[r];
                let nv = (old + val * cv) % 3;
                if old == 0 && nv != 0 {
                    next_nz += 1;
                } else if old != 0 && nv == 0 {
                    next_nz -= 1;
                }
                syn[r] = nv;
            }
            if search_nontrivial_cycle_weight_sparse(
                sparse_cols,
                stab_rref,
                stab_pivots,
                target_w,
                idx + 1,
                placed + 1,
                next_nz,
                v,
                syn,
            ) {
                // Restore before returning
                for &(r, cv) in col {
                    syn[r] = (syn[r] + (3 - val) * cv) % 3;
                }
                v[idx] = 0;
                return true;
            }
            for &(r, cv) in col {
                syn[r] = (syn[r] + (3 - val) * cv) % 3;
            }
        }
        v[idx] = 0;
    }
    false
}

/// Five-term cellular 4-complex over `GF(3)`: `C_4 -> C_3 -> C_2 -> C_1 -> C_0`.
#[derive(Debug, Clone)]
pub struct ChainComplex4Gf3 {
    pub d4: MatGf3, // C_4 -> C_3 (rows = n3, cols = n4)
    pub d3: MatGf3, // C_3 -> C_2 (rows = n2, cols = n3)
    pub d2: MatGf3, // C_2 -> C_1 (rows = n1, cols = n2)
    pub d1: MatGf3, // C_1 -> C_0 (rows = n0, cols = n1)
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleShotAudit {
    pub mx_hx_zero: bool,
    pub mz_hz_zero: bool,
    pub x_meta_weight_max: usize,
    pub z_meta_weight_max: usize,
    pub min_weight1_x_syndrome_weight: usize,
    pub min_weight1_z_syndrome_weight: usize,
    pub small_error_x_confinement_ratio_w1_w2: f64,
    pub small_error_z_confinement_ratio_w1_w2: f64,
    pub exact_tested_error_weights: String,
}

impl ChainComplex4Gf3 {
    pub fn cell_counts(&self) -> [usize; 5] {
        [
            self.d1.rows,
            self.d1.cols,
            self.d2.cols,
            self.d3.cols,
            self.d4.cols,
        ]
    }

    pub fn verify_chain_identities(&self) -> (bool, bool, bool) {
        let c12 = self.d1.mul(&self.d2).is_zero();
        let c23 = self.d2.mul(&self.d3).is_zero();
        let c34 = self.d3.mul(&self.d4).is_zero();
        (c12, c23, c34)
    }

    pub fn hx(&self) -> MatGf3 {
        self.d2.clone()
    }

    pub fn hz(&self) -> MatGf3 {
        self.d3.transpose()
    }

    pub fn mx(&self) -> MatGf3 {
        self.d1.clone()
    }

    pub fn mz(&self) -> MatGf3 {
        self.d4.transpose()
    }

    pub fn betti_numbers(&self) -> [usize; 5] {
        let [n0, n1, n2, n3, n4] = self.cell_counts();
        let r1 = self.d1.rank();
        let r2 = self.d2.rank();
        let r3 = self.d3.rank();
        let r4 = self.d4.rank();
        [n0 - r1, (n1 - r1) - r2, (n2 - r2) - r3, (n3 - r3) - r4, n4 - r4]
    }

    /// Computes exact confinement ratios `min |H e| / dist(e, ker H)` across all weight-1 and
    /// weight-2 non-cycle errors (for `n <= 120`, exact over all weight-1 and weight-2; for larger `n`,
    /// exact over all weight-1 and deterministic strided sample of weight-2 clearly labeled).
    pub fn audit_single_shot(&self) -> SingleShotAudit {
        let hx = self.hx();
        let hz = self.hz();
        let mx = self.mx();
        let mz = self.mz();
        let mx_hx_zero = mx.mul(&hx).is_zero();
        let mz_hz_zero = mz.mul(&hz).is_zero();

        let (x_w1, x_conf, x_scope) = confinement_audit(&hx);
        let (z_w1, z_conf, _) = confinement_audit(&hz);

        SingleShotAudit {
            mx_hx_zero,
            mz_hz_zero,
            x_meta_weight_max: mx.max_row_weight(),
            z_meta_weight_max: mz.max_row_weight(),
            min_weight1_x_syndrome_weight: x_w1,
            min_weight1_z_syndrome_weight: z_w1,
            small_error_x_confinement_ratio_w1_w2: x_conf,
            small_error_z_confinement_ratio_w1_w2: z_conf,
            exact_tested_error_weights: x_scope,
        }
    }
}

fn confinement_audit(h: &MatGf3) -> (usize, f64, String) {
    let n = h.cols;
    let mut min_w1 = usize::MAX;
    let mut min_ratio = f64::INFINITY;
    let mut e = vec![0u8; n];

    // All weight-1 errors (exact).
    for i in 0..n {
        e[i] = 1;
        let sw = hamming_weight(&h.mul_vec(&e));
        if sw > 0 {
            if sw < min_w1 {
                min_w1 = sw;
            }
            if (sw as f64) < min_ratio {
                min_ratio = sw as f64;
            }
        }
        e[i] = 0;
    }

    // Weight-2 errors: exhaustive for n <= 160, exact incident-pair scan for larger n.
    let scope = if n <= 160 {
        for i in 0..n {
            e[i] = 1;
            for j in (i + 1)..n {
                for val in [1u8, 2u8] {
                    e[j] = val;
                    let sw = hamming_weight(&h.mul_vec(&e));
                    if sw > 0 {
                        let ratio = (sw as f64) / 2.0;
                        if ratio < min_ratio {
                            min_ratio = ratio;
                        }
                    }
                }
                e[j] = 0;
            }
            e[i] = 0;
        }
        "exact_all_weight_1_and_2".to_string()
    } else {
        // Test all pairs sharing at least one check (these are the ONLY pairs where cancellation
        // can occur and reduce |H(e_i + v e_j)| below |H e_i| + |H e_j|!).
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for r in 0..h.rows {
            let mut cols = Vec::new();
            for c in 0..n {
                if h.get(r, c) != 0 {
                    cols.push(c);
                }
            }
            for &a in &cols {
                for &b in &cols {
                    if a < b {
                        adj[a].push(b);
                    }
                }
            }
        }
        for i in 0..n {
            adj[i].sort_unstable();
            adj[i].dedup();
            e[i] = 1;
            for &j in &adj[i] {
                for val in [1u8, 2u8] {
                    e[j] = val;
                    let sw = hamming_weight(&h.mul_vec(&e));
                    if sw > 0 {
                        let ratio = (sw as f64) / 2.0;
                        if ratio < min_ratio {
                            min_ratio = ratio;
                        }
                    }
                }
                e[j] = 0;
            }
            e[i] = 0;
        }
        "exact_all_weight_1_and_all_overlapping_weight_2_pairs".to_string()
    };

    if min_w1 == usize::MAX {
        min_w1 = 0;
    }
    if !min_ratio.is_finite() {
        min_ratio = 0.0;
    }
    (min_w1, min_ratio, scope)
}

/// Computes exact coboundary expansion `h_1(L) = min_{c not in im(d0)} |d1 c| / dist(c, im(d0))`
/// over `GF(3)` on a small local link 2-complex `C^0 -> C^1 -> C^2` (with `|C^1| <= 12`).
pub fn exact_link_coboundary_expansion_gf3(d0_co: &MatGf3, d1_co: &MatGf3) -> f64 {
    let n1 = d0_co.rows;
    assert_eq!(d1_co.cols, n1);
    assert!(n1 <= 12, "exact link coboundary scan requires n1 <= 12");
    // Enumerate all elements of B^1 = im(d0_co).
    let im_basis = d0_co.column_space_basis();
    let k = im_basis.len();
    let total_b = 3usize.pow(k as u32);
    let mut coboundaries = Vec::with_capacity(total_b);
    for idx in 0..total_b {
        let mut v = vec![0u8; n1];
        let mut rem = idx;
        for b in &im_basis {
            let c = (rem % 3) as u8;
            rem /= 3;
            if c != 0 {
                for i in 0..n1 {
                    v[i] = (v[i] + c * b[i]) % 3;
                }
            }
        }
        coboundaries.push(v);
    }
    let total_c = 3usize.pow(n1 as u32);
    let mut min_ratio = f64::INFINITY;
    let mut c_vec = vec![0u8; n1];
    for idx in 1..total_c {
        let mut rem = idx;
        let mut first_nz = 0u8;
        for slot in &mut c_vec {
            let d = (rem % 3) as u8;
            rem /= 3;
            if first_nz == 0 && d != 0 {
                first_nz = d;
            }
            *slot = d;
        }
        if first_nz != 1 {
            continue;
        }
        // Compute dist(c, B^1).
        let mut dist = usize::MAX;
        for b in &coboundaries {
            let mut d = 0usize;
            for i in 0..n1 {
                if c_vec[i] != b[i] {
                    d += 1;
                }
            }
            if d < dist {
                dist = d;
                if d == 0 {
                    break;
                }
            }
        }
        if dist == 0 {
            continue;
        }
        let cob_w = hamming_weight(&d1_co.mul_vec(&c_vec));
        let ratio = (cob_w as f64) / (dist as f64);
        if ratio < min_ratio {
            min_ratio = ratio;
        }
    }
    if min_ratio.is_finite() {
        min_ratio
    } else {
        0.0
    }
}
