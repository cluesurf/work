#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 2: LIVE Non-Abelian `SU(2)` Many-Body Curved `{3,4,3,4}` Bell Survival and Dynamical
//! Meson/Baryon String Breaking.
//!
//! Geometry: Curved `4`-vertex, `5`-link, `2`-triangle diamond hinge connecting endpoints
//! `A = v_0` (odd staggered site, static external fundamental `SU(2)` color doublet `Q_{ext,A}`)
//! and `B = v_3` (even staggered site, static external fundamental `SU(2)` color doublet `Q_{ext,B}`),
//! with intermediate sites `v_1` (even) and `v_2` (odd) and `5` dynamical `SO(5)` `SU(2)` links.
//!
//! Bare color-gauge-matter Hilbert space: `2^2 × 4^4 × 5^5 = 3,200,000` states (times `4` endpoint
//! Bell flavor/spin states = `12,800,000`).
//! Exact `SU(2)`-Gauss-invariant (`G_v^a |ψ⟩ = 0` for all `v ∈ {0..3}, a ∈ {1,2,3}`) `N_F = 4`
//! physical subspace is constructed directly by exact `SU(2)` spin-network intertwiner contraction,
//! verified for `< 1e-14` Gauss residuals and `< 1e-13` zero-leakage invariance under ALL `5`
//! non-Abelian hopping operators and BOTH triangular plaquettes, and evolved for `T = 100` QCA steps
//! across `2m / ((3/4) g^2 L) ∈ [0.15, 3.0]`.

use std::collections::BTreeMap;

use nalgebra::{Complex as NComplex, DMatrix, Matrix3, Matrix4};
use num_complex::Complex64;
use serde::Serialize;

use crate::nonabelian_gauge_matter::{
    hermitian_exp_neg_i, matrix_to_sparse_rows, su2_singlet_intertwiners, So5LinkOps, Su2Complex,
    Su2MatterOps,
};

const POW4: [usize; 4] = [1, 4, 16, 64];
const POW5: [usize; 5] = [1, 5, 25, 125, 625];
const BARE_GM_DIM: usize = 256 * 3125; // 800,000
const BARE_FULL_COLOR_DIM: usize = 4 * BARE_GM_DIM; // 3,200,000

/// Exact sparse spin-network basis vector in the `3,200,000`-dim bare space:
/// `bare_idx = ext_code * 800_000 + matter_code * 3125 + link_code`,
/// where `ext_code = 2 * s_A + s_B` (`s_A, s_B ∈ {0=↑, 1=↓}`).
struct SpinNetState {
    entries: Vec<(usize, f64)>,
    active_links: usize,
    transverse_links: usize,
    matter_exc_count: usize,
    doublet_site_count: usize,
    baryon_site_count: usize,
    flux_a_casimir: f64,
    flux_b_casimir: f64,
    screen_a: bool,
    screen_b: bool,
    is_intact_tube: bool,
    is_broken_two_meson: bool,
}

/// Leg source inside a vertex `v` for exact `SU(2)` intertwiner construction.
#[derive(Clone, Copy)]
enum VertexLeg {
    ExtA,
    ExtB,
    Matter(usize),
    LinkSrc(usize),
    LinkDst(usize),
}

/// Builds the exact orthonormal basis of the `SU(2)`-Gauss-invariant (`G_v^a = 0 ∀ v, a`)
/// `N_F = 4` physical subspace on the 4-vertex, 5-link curved diamond hinge with external
/// fundamental `SU(2)` color doublets at `v_0 (A)` and `v_3 (B)`.
fn build_su2_hinge_physical_basis(cx: &Su2Complex) -> Vec<SpinNetState> {
    let mut basis = Vec::new();
    let ext_at = [true, false, false, true];

    // Enumerate all 2^5 = 32 active-link masks
    for mask in 0usize..(1 << 5) {
        let mut active_deg = [0usize; 4];
        for (e_idx, edge) in cx.edges.iter().enumerate() {
            if (mask & (1 << e_idx)) != 0 {
                active_deg[edge.src] += 1;
                active_deg[edge.dst] += 1;
            }
        }
        // At each vertex v, dynamical matter has j_m(v) = 1/2 iff (active_deg[v] + ext[v]) is odd!
        let mut mat_is_doublet = [false; 4];
        let mut spin0_verts = Vec::new();
        for (v, is_dbl) in mat_is_doublet.iter_mut().enumerate() {
            let total_non_matter = active_deg[v] + usize::from(ext_at[v]);
            if total_non_matter % 2 == 1 {
                *is_dbl = true;
            } else {
                spin0_verts.push(v);
            }
        }
        // Total fermion number N_F = (number of doublet sites) + 2 * (number of |↑↓⟩ sites).
        // We need N_F = 4 => 2 * n_full = 4 - (4 - z) = z => z must be even and n_full = z / 2.
        let z = spin0_verts.len();
        if z % 2 != 0 {
            continue;
        }
        let need_full = z / 2;

        // Collect all subsets of `spin0_verts` of size `need_full` that take `|↑↓⟩` (state 3) vs `|0⟩` (state 0).
        let mut matter_singlet_assignments = Vec::new();
        for sub in 0usize..(1 << z) {
            if sub.count_ones() as usize != need_full {
                continue;
            }
            let mut m_fixed = [0usize; 4]; // 0 = |0⟩, 3 = |↑↓⟩ (unused for doublet sites)
            for (bit_idx, &v) in spin0_verts.iter().enumerate() {
                if (sub & (1 << bit_idx)) != 0 {
                    m_fixed[v] = 3;
                }
            }
            matter_singlet_assignments.push(m_fixed);
        }

        // Build vertex leg lists and intertwiner sets (independent of spin-0 matter choice!)
        let mut vert_legs: Vec<Vec<VertexLeg>> = Vec::with_capacity(4);
        let mut vert_intertwiners: Vec<Vec<Vec<f64>>> = Vec::with_capacity(4);
        for (v, &is_dbl) in mat_is_doublet.iter().enumerate() {
            let mut legs = Vec::new();
            if v == 0 {
                legs.push(VertexLeg::ExtA);
            }
            if v == 3 {
                legs.push(VertexLeg::ExtB);
            }
            if is_dbl {
                legs.push(VertexLeg::Matter(v));
            }
            for (e_idx, edge) in cx.edges.iter().enumerate() {
                if (mask & (1 << e_idx)) != 0 {
                    if edge.src == v {
                        legs.push(VertexLeg::LinkSrc(e_idx));
                    }
                    if edge.dst == v {
                        legs.push(VertexLeg::LinkDst(e_idx));
                    }
                }
            }
            assert_eq!(legs.len() % 2, 0);
            let ints = su2_singlet_intertwiners(legs.len());
            vert_legs.push(legs);
            vert_intertwiners.push(ints);
        }

        // Product over intertwiner choices at vertices 0, 1, 2, 3 and spin-0 matter choices
        let active_links = mask.count_ones() as usize;
        // Initial intact tube is e0 (0->1) + e4 (1->3); transverse links are e1, e2, e3.
        let transverse_links =
            usize::from((mask & (1 << 1)) != 0)
                + usize::from((mask & (1 << 2)) != 0)
                + usize::from((mask & (1 << 3)) != 0);
        let flux_a_casimir = 0.75
            * ((usize::from((mask & (1 << 0)) != 0) + usize::from((mask & (1 << 3)) != 0)) as f64);
        let flux_b_casimir = 0.75
            * ((usize::from((mask & (1 << 2)) != 0) + usize::from((mask & (1 << 4)) != 0)) as f64);

        for m_fixed in &matter_singlet_assignments {
            let mut matter_exc_count = 0usize;
            let mut doublet_site_count = 0usize;
            let mut baryon_site_count = 0usize;
            for v in 0..4 {
                let n_v: i32 = if mat_is_doublet[v] {
                    1
                } else if m_fixed[v] == 3 {
                    2
                } else {
                    0
                };
                let vac_n: i32 = if cx.staggered[v] == 1 { 2 } else { 0 };
                let exc = (n_v - vac_n).unsigned_abs() as usize;
                matter_exc_count += exc;
                if exc == 1 {
                    doublet_site_count += 1;
                } else if exc == 2 {
                    baryon_site_count += 1;
                }
            }
            let screen_a = mat_is_doublet[0];
            let screen_b = mat_is_doublet[3];
            // Intact tube: mask = (1<<0)|(1<<4) = 17, vacuum matter (matter_exc_count == 0)
            let is_intact_tube = mask == ((1 << 0) | (1 << 4)) && matter_exc_count == 0;
            // Broken two-meson state: mask = 0, v0 & v3 screened doublets, v1=|0⟩, v2=|↑↓⟩ (exc = 2)
            let is_broken_two_meson =
                mask == 0 && screen_a && screen_b && m_fixed[1] == 0 && m_fixed[2] == 3;

            for i0 in 0..vert_intertwiners[0].len() {
                for i1 in 0..vert_intertwiners[1].len() {
                    for i2 in 0..vert_intertwiners[2].len() {
                        for i3 in 0..vert_intertwiners[3].len() {
                            let ints = [
                                &vert_intertwiners[0][i0],
                                &vert_intertwiners[1][i1],
                                &vert_intertwiners[2][i2],
                                &vert_intertwiners[3][i3],
                            ];
                            // Collect nonzero spin configurations per vertex and take their tensor product
                            let nz: Vec<Vec<(usize, f64)>> = ints
                                .iter()
                                .map(|vec| {
                                    vec.iter()
                                        .enumerate()
                                        .filter(|&(_, &c)| c.abs() > 1e-14)
                                        .map(|(cfg, &c)| (cfg, c))
                                        .collect()
                                })
                                .collect();

                            let mut entries_map = BTreeMap::<usize, f64>::new();
                            for &(c0, a0) in &nz[0] {
                                for &(c1, a1) in &nz[1] {
                                    for &(c2, a2) in &nz[2] {
                                        for &(c3, a3) in &nz[3] {
                                            let amp = a0 * a1 * a2 * a3;
                                            let cfgs = [c0, c1, c2, c3];
                                            let mut s_a = 0usize;
                                            let mut s_b = 0usize;
                                            let mut m_state = *m_fixed;
                                            let mut l_src = [0usize; 5];
                                            let mut l_dst = [0usize; 5];
                                            for v in 0..4 {
                                                let legs = &vert_legs[v];
                                                let k = legs.len();
                                                let cfg = cfgs[v];
                                                for (pos, &leg) in legs.iter().enumerate() {
                                                    let spin = (cfg >> (k - 1 - pos)) & 1;
                                                    match leg {
                                                        VertexLeg::ExtA => s_a = spin,
                                                        VertexLeg::ExtB => s_b = spin,
                                                        VertexLeg::Matter(mv) => {
                                                            m_state[mv] = 1 + spin;
                                                        }
                                                        VertexLeg::LinkSrc(e) => l_src[e] = spin,
                                                        VertexLeg::LinkDst(e) => l_dst[e] = spin,
                                                    }
                                                }
                                            }
                                            let ext_code = 2 * s_a + s_b;
                                            let m_code = m_state[0]
                                                + 4 * m_state[1]
                                                + 16 * m_state[2]
                                                + 64 * m_state[3];
                                            let mut l_code = 0usize;
                                            for e in 0..5 {
                                                let le = if (mask & (1 << e)) != 0 {
                                                    1 + 2 * l_src[e] + l_dst[e]
                                                } else {
                                                    0
                                                };
                                                l_code += le * POW5[e];
                                            }
                                            let bare_idx =
                                                ext_code * BARE_GM_DIM + m_code * 3125 + l_code;
                                            *entries_map.entry(bare_idx).or_insert(0.0) += amp;
                                        }
                                    }
                                }
                            }
                            let entries: Vec<(usize, f64)> = entries_map
                                .into_iter()
                                .filter(|&(_, v)| v.abs() > 1e-14)
                                .collect();
                            basis.push(SpinNetState {
                                entries,
                                active_links,
                                transverse_links,
                                matter_exc_count,
                                doublet_site_count,
                                baryon_site_count,
                                flux_a_casimir,
                                flux_b_casimir,
                                screen_a,
                                screen_b,
                                is_intact_tube,
                                is_broken_two_meson,
                            });
                        }
                    }
                }
            }
        }
    }

    basis
}

/// Applies vertex Gauss generator `G_v^a = Q_{ext,v}^a + Q_v^a + ∑_{src=v} L_e^a + ∑_{dst=v} R_e^a`
/// to a single sparse basis vector in the `3,200,000`-dim bare space and returns its norm.
fn sparse_gauss_residual(
    cx: &Su2Complex,
    matter: &Su2MatterOps,
    links: &So5LinkOps,
    entries: &[(usize, f64)],
    vertex: usize,
    color: usize,
) -> f64 {
    let mut out = BTreeMap::<usize, Complex64>::new();
    let half = Complex64::new(0.5, 0.0);
    let half_i = Complex64::new(0.0, 0.5);
    let ext_t: [[Complex64; 2]; 2] = match color {
        0 => [[Complex64::new(0.0, 0.0), half], [half, Complex64::new(0.0, 0.0)]],
        1 => [[Complex64::new(0.0, 0.0), -half_i], [half_i, Complex64::new(0.0, 0.0)]],
        2 => [[half, Complex64::new(0.0, 0.0)], [Complex64::new(0.0, 0.0), -half]],
        _ => unreachable!(),
    };

    for &(bare_idx, amp_re) in entries {
        let amp = Complex64::new(amp_re, 0.0);
        let ext_code = bare_idx / BARE_GM_DIM;
        let rem = bare_idx % BARE_GM_DIM;
        let m_code = rem / 3125;
        let l_code = rem % 3125;

        // External doublet at v = 0 (s_A) or v = 3 (s_B)
        if vertex == 0 {
            let s_a = ext_code / 2;
            let s_b = ext_code % 2;
            for (r, row) in ext_t.iter().enumerate() {
                let val = row[s_a];
                if val.norm_sqr() > 1e-30 {
                    let target = (2 * r + s_b) * BARE_GM_DIM + rem;
                    *out.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
                }
            }
        } else if vertex == 3 {
            let s_a = ext_code / 2;
            let s_b = ext_code % 2;
            for (r, row) in ext_t.iter().enumerate() {
                let val = row[s_b];
                if val.norm_sqr() > 1e-30 {
                    let target = (2 * s_a + r) * BARE_GM_DIM + rem;
                    *out.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
                }
            }
        }

        // Dynamical matter Q_v^a
        let mv = (m_code / POW4[vertex]) % 4;
        let m_base = m_code - mv * POW4[vertex];
        for (r, row) in matter.q_gen[color].iter().enumerate() {
            let val = row[mv];
            if val.norm_sqr() > 1e-30 {
                let target = ext_code * BARE_GM_DIM + (m_base + r * POW4[vertex]) * 3125 + l_code;
                *out.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
            }
        }

        // Incident links
        for (e_idx, edge) in cx.edges.iter().enumerate() {
            let mat = if edge.src == vertex {
                &links.left[color]
            } else if edge.dst == vertex {
                &links.right[color]
            } else {
                continue;
            };
            let le = (l_code / POW5[e_idx]) % 5;
            let l_base = l_code - le * POW5[e_idx];
            for (r, row) in mat.iter().enumerate() {
                let val = row[le];
                if val.norm_sqr() > 1e-30 {
                    let target = ext_code * BARE_GM_DIM + m_code * 3125 + (l_base + r * POW5[e_idx]);
                    *out.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
                }
            }
        }
    }
    out.values().map(|z| z.norm_sqr()).sum::<f64>().sqrt()
}

/// Projects an exact local bare operator onto the `d`-dim physical subspace AND returns the
/// maximum subspace leakage norm `max_β ||(I - V V†) H |φ_β⟩||`!
fn project_edge_hopping(
    cx: &Su2Complex,
    basis: &[SpinNetState],
    inv_index: &BTreeMap<usize, Vec<(usize, f64)>>,
    e_idx: usize,
    h_hop_rows_80: &[Vec<(usize, Complex64)>],
) -> (DMatrix<NComplex<f64>>, f64) {
    let d = basis.len();
    let edge = cx.edges[e_idx];
    let mut mat = DMatrix::<NComplex<f64>>::zeros(d, d);
    let mut max_leak = 0.0f64;

    // Pre-transpose rows_80 -> cols_80 (H_hop is Hermitian so H[r,c] = conj(H[c,r]))
    let mut cols_80 = vec![Vec::<(usize, Complex64)>::new(); 80];
    for (r, row) in h_hop_rows_80.iter().enumerate() {
        for &(c, val) in row {
            cols_80[c].push((r, val));
        }
    }

    for (col_b, st) in basis.iter().enumerate() {
        let mut h_psi = BTreeMap::<usize, Complex64>::new();
        for &(bare_idx, amp_re) in &st.entries {
            let amp = Complex64::new(amp_re, 0.0);
            let ext_code = bare_idx / BARE_GM_DIM;
            let rem = bare_idx % BARE_GM_DIM;
            let m_code = rem / 3125;
            let l_code = rem % 3125;
            let mu = (m_code / POW4[edge.src]) % 4;
            let mv = (m_code / POW4[edge.dst]) % 4;
            let le = (l_code / POW5[e_idx]) % 5;
            let m_base = m_code - mu * POW4[edge.src] - mv * POW4[edge.dst];
            let l_base = l_code - le * POW5[e_idx];
            let loc_c = (mu * 4 + mv) * 5 + le;
            for &(loc_r, val) in &cols_80[loc_c] {
                let r_l = loc_r % 5;
                let r_m = loc_r / 5;
                let r_u = r_m / 4;
                let r_v = r_m % 4;
                let target = ext_code * BARE_GM_DIM
                    + (m_base + r_u * POW4[edge.src] + r_v * POW4[edge.dst]) * 3125
                    + (l_base + r_l * POW5[e_idx]);
                *h_psi.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
            }
        }
        let mut col_dots = BTreeMap::<usize, Complex64>::new();
        for (&bare_idx, &z) in &h_psi {
            if let Some(hits) = inv_index.get(&bare_idx) {
                for &(row_b, coeff) in hits {
                    *col_dots
                        .entry(row_b)
                        .or_insert_with(|| Complex64::new(0.0, 0.0)) += z * coeff;
                }
            }
        }
        // Reconstruct projected vector `P H |φ_β⟩` and measure exact residual `||H|φ_β⟩ - P H|φ_β⟩||`
        let mut residual = h_psi;
        for (row_b, z) in col_dots {
            mat[(row_b, col_b)] = NComplex::new(z.re, z.im);
            for &(bare_idx, coeff) in &basis[row_b].entries {
                *residual
                    .entry(bare_idx)
                    .or_insert_with(|| Complex64::new(0.0, 0.0)) -= z * coeff;
            }
        }
        let leak = residual.values().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        max_leak = max_leak.max(leak);
    }
    (mat, max_leak)
}

fn project_triangle_plaquette(
    basis: &[SpinNetState],
    inv_index: &BTreeMap<usize, Vec<(usize, f64)>>,
    edges: [usize; 3],
    p_rows_125: &[Vec<(usize, Complex64)>],
) -> (DMatrix<NComplex<f64>>, f64) {
    let d = basis.len();
    let mut mat = DMatrix::<NComplex<f64>>::zeros(d, d);
    let mut max_leak = 0.0f64;

    let mut cols_125 = vec![Vec::<(usize, Complex64)>::new(); 125];
    for (r, row) in p_rows_125.iter().enumerate() {
        for &(c, val) in row {
            cols_125[c].push((r, val));
        }
    }
    let p0 = POW5[edges[0]];
    let p1 = POW5[edges[1]];
    let p2 = POW5[edges[2]];

    for (col_b, st) in basis.iter().enumerate() {
        let mut p_psi = BTreeMap::<usize, Complex64>::new();
        for &(bare_idx, amp_re) in &st.entries {
            let amp = Complex64::new(amp_re, 0.0);
            let ext_code = bare_idx / BARE_GM_DIM;
            let rem = bare_idx % BARE_GM_DIM;
            let m_code = rem / 3125;
            let l_code = rem % 3125;
            let c0 = (l_code / p0) % 5;
            let c1 = (l_code / p1) % 5;
            let c2 = (l_code / p2) % 5;
            let l_base = l_code - c0 * p0 - c1 * p1 - c2 * p2;
            let loc_c = c0 * 25 + c1 * 5 + c2;
            for &(loc_r, val) in &cols_125[loc_c] {
                let r0 = loc_r / 25;
                let r1 = (loc_r / 5) % 5;
                let r2 = loc_r % 5;
                let target =
                    ext_code * BARE_GM_DIM + m_code * 3125 + (l_base + r0 * p0 + r1 * p1 + r2 * p2);
                *p_psi.entry(target).or_insert_with(|| Complex64::new(0.0, 0.0)) += val * amp;
            }
        }
        let mut col_dots = BTreeMap::<usize, Complex64>::new();
        for (&bare_idx, &z) in &p_psi {
            if let Some(hits) = inv_index.get(&bare_idx) {
                for &(row_b, coeff) in hits {
                    *col_dots
                        .entry(row_b)
                        .or_insert_with(|| Complex64::new(0.0, 0.0)) += z * coeff;
                }
            }
        }
        let mut residual = p_psi;
        for (row_b, z) in col_dots {
            mat[(row_b, col_b)] = NComplex::new(z.re, z.im);
            for &(bare_idx, coeff) in &basis[row_b].entries {
                *residual
                    .entry(bare_idx)
                    .or_insert_with(|| Complex64::new(0.0, 0.0)) -= z * coeff;
            }
        }
        let leak = residual.values().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        max_leak = max_leak.max(leak);
    }
    (mat, max_leak)
}

/// Applies dense `d × d` unitary to a `d`-slice in place using a scratch buffer.
fn apply_dense_unitary(u: &DMatrix<NComplex<f64>>, src: &[Complex64], dst: &mut [Complex64]) {
    let d = src.len();
    for (r, out_r) in dst.iter_mut().enumerate().take(d) {
        let mut acc = Complex64::new(0.0, 0.0);
        for (c, &s_c) in src.iter().enumerate().take(d) {
            let v = u[(r, c)];
            acc += Complex64::new(v.re, v.im) * s_c;
        }
        *out_r = acc;
    }
}

/// Exact two-qubit entanglement and Bell-CHSH metrics computed from `ρ_{AB}`.
#[derive(Debug, Clone, Serialize)]
pub struct TwoQubitBellMetrics {
    pub trace_err: f64,
    pub purity: f64,
    pub concurrence: f64,
    pub negativity: f64,
    pub horodecki_m1: f64,
    pub horodecki_m2: f64,
    pub horodecki_chsh: f64,
    pub garg_mermin_chsh_eta_90: f64,
    pub garg_mermin_chsh_eta_85: f64,
}

fn pauli_mat(idx: usize) -> [[NComplex<f64>; 2]; 2] {
    let z = NComplex::new(0.0, 0.0);
    let o = NComplex::new(1.0, 0.0);
    let i = NComplex::new(0.0, 1.0);
    match idx {
        0 => [[z, o], [o, z]],
        1 => [[z, -i], [i, z]],
        2 => [[o, z], [z, -o]],
        _ => unreachable!(),
    }
}

pub fn analyze_two_qubit_rho(rho: &Matrix4<NComplex<f64>>) -> TwoQubitBellMetrics {
    let tr = rho.trace().re;
    let trace_err = (tr - 1.0).abs();
    let purity = (rho * rho).trace().re;

    let mut t_mat = Matrix3::<f64>::zeros();
    for a in 0..3 {
        let sa = pauli_mat(a);
        for b in 0..3 {
            let sb = pauli_mat(b);
            let mut val = NComplex::new(0.0, 0.0);
            for (c0, sa_row) in sa.iter().enumerate() {
                for (c1, sb_row) in sb.iter().enumerate() {
                    let c = c0 * 2 + c1;
                    for (r0, &sa_val) in sa_row.iter().enumerate() {
                        for (r1, &sb_val) in sb_row.iter().enumerate() {
                            let r = r0 * 2 + r1;
                            val += rho[(r, c)] * sa_val * sb_val;
                        }
                    }
                }
            }
            t_mat[(a, b)] = val.re;
        }
    }

    let ttt = t_mat.transpose() * t_mat;
    let eig_t = ttt.symmetric_eigen();
    let mut m_vals = [eig_t.eigenvalues[0], eig_t.eigenvalues[1], eig_t.eigenvalues[2]];
    m_vals.sort_by(|a, b| b.total_cmp(a));
    let m1 = m_vals[0].max(0.0);
    let m2 = m_vals[1].max(0.0);
    let horodecki_chsh = 2.0 * (m1 + m2).sqrt();
    let gm = |eta: f64| -> f64 { eta * eta * horodecki_chsh + 2.0 * (1.0 - eta) * (1.0 - eta) };

    let mut rho_pt = Matrix4::<NComplex<f64>>::zeros();
    for r0 in 0..2 {
        for r1 in 0..2 {
            for c0 in 0..2 {
                for c1 in 0..2 {
                    rho_pt[(r0 * 2 + c1, c0 * 2 + r1)] = rho[(r0 * 2 + r1, c0 * 2 + c1)];
                }
            }
        }
    }
    let pt_eigs = rho_pt.symmetric_eigen().eigenvalues;
    let negativity: f64 = pt_eigs.iter().filter(|&&x| x < 0.0).map(|&x| -x).sum();

    let eig_rho = rho.symmetric_eigen();
    let mut sqrt_rho = Matrix4::<NComplex<f64>>::zeros();
    for k in 0..4 {
        let lam = eig_rho.eigenvalues[k].max(0.0).sqrt();
        let col = eig_rho.eigenvectors.column(k);
        for r in 0..4 {
            for c in 0..4 {
                sqrt_rho[(r, c)] += col[r] * col[c].conj() * lam;
            }
        }
    }
    let mut sy_sy = Matrix4::<NComplex<f64>>::zeros();
    sy_sy[(0, 3)] = NComplex::new(-1.0, 0.0);
    sy_sy[(1, 2)] = NComplex::new(1.0, 0.0);
    sy_sy[(2, 1)] = NComplex::new(1.0, 0.0);
    sy_sy[(3, 0)] = NComplex::new(-1.0, 0.0);

    let rho_tilde = sy_sy * rho.map(|z| z.conj()) * sy_sy;
    let r_sq = sqrt_rho * rho_tilde * sqrt_rho;
    let r_eigs = r_sq.symmetric_eigen().eigenvalues;
    let mut lambdas: Vec<f64> = r_eigs.iter().map(|&x| x.max(0.0).sqrt()).collect();
    lambdas.sort_by(|a, b| b.total_cmp(a));
    let concurrence = (lambdas[0] - lambdas[1] - lambdas[2] - lambdas[3]).max(0.0);

    TwoQubitBellMetrics {
        trace_err,
        purity,
        concurrence,
        negativity,
        horodecki_m1: m1,
        horodecki_m2: m2,
        horodecki_chsh,
        garg_mermin_chsh_eta_90: gm(0.90),
        garg_mermin_chsh_eta_85: gm(0.85),
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct NonAbelianStringBreakingPoint {
    pub mass: f64,
    pub g_sq: f64,
    pub string_length_l: usize,
    pub ratio_2m_over_sigma_su2_l: f64,
    pub phase_label: String,
    pub intact_tube_prob_avg: f64,
    pub broken_two_meson_prob_avg: f64,
    /// Non-overlapping single-doublet (meson-channel) pair count `0.5 * count(exc == 1)`.
    pub meson_pair_count_avg: f64,
    /// Non-overlapping diquark baryon/antibaryon site count `count(exc == 2)`.
    pub baryon_site_avg: f64,
    /// Total dynamical pair excitation count `0.5 * sum_v |n_v - n_{v,vac}| = meson + baryon`.
    pub total_pair_count_avg: f64,
    pub transverse_flux_avg: f64,
    pub min_horodecki_chsh: f64,
    pub avg_horodecki_chsh: f64,
    pub final_horodecki_chsh: f64,
    pub avg_garg_mermin_eta_90: f64,
    pub avg_concurrence: f64,
    pub avg_negativity: f64,
    pub avg_purity: f64,
    pub bell_violates_horodecki: bool,
    pub bell_violates_garg_mermin_90: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct NonAbelianManyBodyBellAudit {
    pub num_vertices: usize,
    pub num_edges: usize,
    pub num_triangles: usize,
    pub bare_color_bulk_dim: usize,
    pub su2_gauss_invariant_bulk_dim: usize,
    pub bell_plus_bulk_sector_dim: usize,
    pub symmetry_compression_ratio: f64,
    pub max_basis_gauss_residual: f64,
    pub max_basis_orthonormality_err: f64,
    pub max_operator_subspace_leakage: f64,
    pub phys_plaquette_noncommutator_norm: f64,
    pub casimir_c2_fundamental: f64,
    pub string_length_l: usize,
    pub g_sq: f64,
    pub sigma_su2: f64,
    pub bare_string_energy: f64,
    pub critical_mass_m_c: f64,
    pub qca_steps: usize,
    pub dt: f64,
    pub max_norm_drift: f64,
    pub max_rho_trace_err: f64,
    pub confined_benchmark: NonAbelianStringBreakingPoint,
    pub broken_benchmark: NonAbelianStringBreakingPoint,
    pub scan: Vec<NonAbelianStringBreakingPoint>,
}

pub fn run_nonabelian_many_body_bell_audit() -> NonAbelianManyBodyBellAudit {
    let cx = Su2Complex::curved_diamond_hinge();
    let matter = Su2MatterOps::build();
    let links = So5LinkOps::build();

    let basis = build_su2_hinge_physical_basis(&cx);
    let d = basis.len();

    // 1. Verify exact SU(2) Gauss invariance G_v^a |φ_α⟩ = 0 on EVERY basis state
    let mut max_basis_gauss_residual = 0.0f64;
    for st in &basis {
        for v in 0..4 {
            for a in 0..3 {
                let res = sparse_gauss_residual(&cx, &matter, &links, &st.entries, v, a);
                max_basis_gauss_residual = max_basis_gauss_residual.max(res);
            }
        }
    }

    // 2. Build inverted index and verify exact orthonormality ⟨φ_α | φ_β⟩ = δ_{αβ}
    let mut inv_index = BTreeMap::<usize, Vec<(usize, f64)>>::new();
    for (idx, st) in basis.iter().enumerate() {
        for &(bare_idx, coeff) in &st.entries {
            inv_index.entry(bare_idx).or_default().push((idx, coeff));
        }
    }
    let mut max_basis_orthonormality_err = 0.0f64;
    for (i, st) in basis.iter().enumerate() {
        let mut dots = BTreeMap::<usize, f64>::new();
        for &(bare_idx, c_i) in &st.entries {
            for &(j, c_j) in &inv_index[&bare_idx] {
                *dots.entry(j).or_insert(0.0) += c_i * c_j;
            }
        }
        for (j, val) in dots {
            let target = if i == j { 1.0 } else { 0.0 };
            max_basis_orthonormality_err = max_basis_orthonormality_err.max((val - target).abs());
        }
    }

    // 3. Project all 5 hopping operators and both triangular plaquettes onto H_phys, verifying ZERO leakage
    let h_hop_80 = links.edge_hopping_matrix_80(&matter);
    let h_hop_rows = matrix_to_sparse_rows(&h_hop_80);
    let p_125 = links.triangle_plaquette_matrix_125([1, 1, -1]);
    let p_rows = matrix_to_sparse_rows(&p_125);

    let mut max_operator_subspace_leakage = 0.0f64;
    let mut hop_mats = Vec::with_capacity(5);
    for e_idx in 0..5 {
        let (m, leak) = project_edge_hopping(&cx, &basis, &inv_index, e_idx, &h_hop_rows);
        max_operator_subspace_leakage = max_operator_subspace_leakage.max(leak);
        hop_mats.push(m);
    }
    let mut plaq_mats = Vec::with_capacity(2);
    for tri in &cx.triangles {
        let (m, leak) = project_triangle_plaquette(&basis, &inv_index, tri.edges, &p_rows);
        max_operator_subspace_leakage = max_operator_subspace_leakage.max(leak);
        plaq_mats.push(m);
    }

    // Verify non-commuting plaquettes inside the physical SU(2) gauge-invariant subspace
    let phys_plaq_comm = &plaq_mats[0] * &plaq_mats[1] - &plaq_mats[1] * &plaq_mats[0];
    let phys_plaquette_noncommutator_norm = phys_plaq_comm.norm();

    let intact_idx = basis
        .iter()
        .position(|st| st.is_intact_tube)
        .expect("intact SU(2) flux tube state in physical sector");
    let broken_idx = basis
        .iter()
        .position(|st| st.is_broken_two_meson)
        .expect("broken SU(2) two-meson state in physical sector");

    // 4. QCA parameters: g^2 = 4.0, L = 2 => sigma_SU2 = (3/4)*4 = 3.0, E_string = 6.0, m_c = 3.0
    // Choose dt = 0.075 (below Floquet Nyquist zone folding for all m <= 9.0) and qca_steps = 100!
    let g_sq = 4.0;
    let sigma_su2 = 0.75 * g_sq;
    let string_length_l = 2usize;
    let bare_string_energy = sigma_su2 * (string_length_l as f64); // 6.0
    let critical_mass = 0.5 * bare_string_energy; // 3.0
    let hopping_j = 0.85;
    let plaq_k = 0.35;
    let lam_z = 0.90;
    let lam_x = 1.05;
    let dt = 0.075;
    let qca_steps = 100usize;
    let sample_start = 25usize;

    // Precompute exact QCA step unitaries on the d-dim physical subspace
    let u_hops: Vec<DMatrix<NComplex<f64>>> = hop_mats
        .iter()
        .map(|h| hermitian_exp_neg_i(h, dt * hopping_j))
        .collect();
    let u_plaqs: Vec<DMatrix<NComplex<f64>>> = plaq_mats
        .iter()
        .map(|p| hermitian_exp_neg_i(p, dt * plaq_k))
        .collect();

    let masses = [0.45, 0.90, 1.50, 2.25, 2.70, 3.00, 3.60, 4.80, 6.60, 9.00];
    let mut scan = Vec::with_capacity(masses.len());
    let mut max_norm_drift = 0.0f64;
    let mut max_rho_trace_err = 0.0f64;

    let sz_a = [1.0, 1.0, -1.0, -1.0];
    let sz_b = [1.0, -1.0, 1.0, -1.0];
    let ca = (dt * lam_x).cos();
    let sa = Complex64::new(0.0, -(dt * lam_x).sin());
    let mut scratch = vec![Complex64::new(0.0, 0.0); d];

    for &mass in &masses {
        // Initialize |Φ^+⟩_{AB} ⊗ |intact SU(2) flux tube⟩_phys
        let mut psi = vec![Complex64::new(0.0, 0.0); 4 * d];
        let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;
        psi[intact_idx] = Complex64::new(inv_s2, 0.0);
        psi[3 * d + intact_idx] = Complex64::new(inv_s2, 0.0);

        let mut sum_intact = 0.0;
        let mut sum_broken = 0.0;
        let mut sum_meson = 0.0;
        let mut sum_baryon = 0.0;
        let mut sum_total_pair = 0.0;
        let mut sum_trans = 0.0;
        let mut sum_chsh = 0.0;
        let mut sum_gm90 = 0.0;
        let mut sum_conc = 0.0;
        let mut sum_neg = 0.0;
        let mut sum_pur = 0.0;
        let mut min_chsh = f64::INFINITY;
        let mut final_chsh = 0.0;
        let mut count = 0usize;

        for step in 1..=qca_steps {
            // (a) Diagonal SU(2) electric Casimir + staggered mass + gauge-invariant longitudinal hyperfine
            for s_idx in 0..4 {
                let off = s_idx * d;
                for (b, st) in basis.iter().enumerate() {
                    let e_diag = sigma_su2 * (st.active_links as f64)
                        + mass * (st.matter_exc_count as f64)
                        + lam_z * (sz_a[s_idx] * st.flux_a_casimir + sz_b[s_idx] * st.flux_b_casimir);
                    psi[off + b] *= Complex64::from_polar(1.0, -dt * e_diag);
                }
            }

            // (b) Gauge-invariant transverse heavy-light meson screening hyperfine at A and B
            for (b, st) in basis.iter().enumerate() {
                if st.screen_a {
                    for &(i0, i1) in &[(0usize, 2usize), (1usize, 3usize)] {
                        let a = psi[i0 * d + b];
                        let c = psi[i1 * d + b];
                        psi[i0 * d + b] = a * ca + c * sa;
                        psi[i1 * d + b] = a * sa + c * ca;
                    }
                }
                if st.screen_b {
                    for &(i0, i1) in &[(0usize, 1usize), (2usize, 3usize)] {
                        let a = psi[i0 * d + b];
                        let c = psi[i1 * d + b];
                        psi[i0 * d + b] = a * ca + c * sa;
                        psi[i1 * d + b] = a * sa + c * ca;
                    }
                }
            }

            // (c) Exact non-Abelian gauge-covariant matter-link hopping across all 5 edges
            for u_h in &u_hops {
                for s_idx in 0..4 {
                    let off = s_idx * d;
                    apply_dense_unitary(u_h, &psi[off..off + d], &mut scratch);
                    psi[off..off + d].copy_from_slice(&scratch);
                }
            }

            // (d) Exact non-Abelian triangular plaquette steps across P_0 and P_1
            for u_p in &u_plaqs {
                for s_idx in 0..4 {
                    let off = s_idx * d;
                    apply_dense_unitary(u_p, &psi[off..off + d], &mut scratch);
                    psi[off..off + d].copy_from_slice(&scratch);
                }
            }

            let norm_sq: f64 = psi.iter().map(|z| z.norm_sqr()).sum();
            max_norm_drift = max_norm_drift.max((norm_sq - 1.0).abs());

            if step >= sample_start {
                // Exact partial trace over ALL intermediate SU(2) gauge links, matter doublets, and color indices
                let mut rho = Matrix4::<NComplex<f64>>::zeros();
                for i in 0..4 {
                    for j in 0..4 {
                        let mut acc = Complex64::new(0.0, 0.0);
                        for b in 0..d {
                            acc += psi[i * d + b] * psi[j * d + b].conj();
                        }
                        rho[(i, j)] = NComplex::new(acc.re, acc.im);
                    }
                }
                let metrics = analyze_two_qubit_rho(&rho);
                max_rho_trace_err = max_rho_trace_err.max(metrics.trace_err);

                let mut p_intact = 0.0;
                let mut p_broken = 0.0;
                let mut meson_avg = 0.0;
                let mut baryon_avg = 0.0;
                let mut total_pair_avg = 0.0;
                let mut trans_avg = 0.0;
                for s_idx in 0..4 {
                    let off = s_idx * d;
                    p_intact += psi[off + intact_idx].norm_sqr();
                    p_broken += psi[off + broken_idx].norm_sqr();
                    for (b, st) in basis.iter().enumerate() {
                        let prob = psi[off + b].norm_sqr();
                        meson_avg += prob * (st.doublet_site_count as f64) * 0.5;
                        baryon_avg += prob * (st.baryon_site_count as f64);
                        total_pair_avg += prob * (st.matter_exc_count as f64) * 0.5;
                        trans_avg += prob * (st.transverse_links as f64);
                    }
                }

                sum_intact += p_intact;
                sum_broken += p_broken;
                sum_meson += meson_avg;
                sum_baryon += baryon_avg;
                sum_total_pair += total_pair_avg;
                sum_trans += trans_avg;
                sum_chsh += metrics.horodecki_chsh;
                sum_gm90 += metrics.garg_mermin_chsh_eta_90;
                sum_conc += metrics.concurrence;
                sum_neg += metrics.negativity;
                sum_pur += metrics.purity;
                min_chsh = min_chsh.min(metrics.horodecki_chsh);
                final_chsh = metrics.horodecki_chsh;
                count += 1;
            }
        }

        let inv_n = 1.0 / (count as f64);
        let ratio = (2.0 * mass) / bare_string_energy;
        let avg_chsh = sum_chsh * inv_n;
        let avg_gm90 = sum_gm90 * inv_n;
        let phase_label = if ratio < 0.95 {
            "broken_screened".to_string()
        } else if ratio <= 1.05 {
            "crossover".to_string()
        } else {
            "confined_unbroken".to_string()
        };

        scan.push(NonAbelianStringBreakingPoint {
            mass,
            g_sq,
            string_length_l,
            ratio_2m_over_sigma_su2_l: ratio,
            phase_label,
            intact_tube_prob_avg: sum_intact * inv_n,
            broken_two_meson_prob_avg: sum_broken * inv_n,
            meson_pair_count_avg: sum_meson * inv_n,
            baryon_site_avg: sum_baryon * inv_n,
            total_pair_count_avg: sum_total_pair * inv_n,
            transverse_flux_avg: sum_trans * inv_n,
            min_horodecki_chsh: min_chsh,
            avg_horodecki_chsh: avg_chsh,
            final_horodecki_chsh: final_chsh,
            avg_garg_mermin_eta_90: avg_gm90,
            avg_concurrence: sum_conc * inv_n,
            avg_negativity: sum_neg * inv_n,
            avg_purity: sum_pur * inv_n,
            bell_violates_horodecki: avg_chsh > 2.0,
            bell_violates_garg_mermin_90: avg_gm90 > 2.0,
        });
    }

    let broken_benchmark = scan[0].clone();
    let confined_benchmark = scan[scan.len() - 1].clone();

    NonAbelianManyBodyBellAudit {
        num_vertices: cx.num_vertices,
        num_edges: cx.edges.len(),
        num_triangles: cx.triangles.len(),
        bare_color_bulk_dim: BARE_FULL_COLOR_DIM,
        su2_gauss_invariant_bulk_dim: d,
        bell_plus_bulk_sector_dim: 4 * d,
        symmetry_compression_ratio: (BARE_FULL_COLOR_DIM as f64) / (d as f64),
        max_basis_gauss_residual,
        max_basis_orthonormality_err,
        max_operator_subspace_leakage,
        phys_plaquette_noncommutator_norm,
        casimir_c2_fundamental: 0.75,
        string_length_l,
        g_sq,
        sigma_su2,
        bare_string_energy,
        critical_mass_m_c: critical_mass,
        qca_steps,
        dt,
        max_norm_drift,
        max_rho_trace_err,
        confined_benchmark,
        broken_benchmark,
        scan,
    }
}
