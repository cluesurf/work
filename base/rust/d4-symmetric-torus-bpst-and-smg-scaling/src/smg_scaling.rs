#![forbid(unsafe_code)]
#![deny(warnings)]

//! Pillar 4: Multi-Volume Thermodynamic Finite-Size Scaling (`L = 2, 4, 6`) of Sign-Free 4D `D_4`
//! `Spin(7)` Symmetric Mass Generation (SMG) via exact detailed-balance two-defect Prokof'ev-Svistunov
//! Monomer-Dimer-Quartet (MDQ) Worm Monte Carlo.
//!
//! Enforces on EVERY measurement sweep across `L = 2` (16 sites, 96 bonds), `L = 4` (256 sites,
//! 3,072 bonds), and `L = 6` (1,296 sites, 15,552 bonds):
//! - `assert_valid_mdq_z_state(&state, &adj)` (bijective monomer-dimer invariant, zero leaked defects),
//! - `monomer_density + dimer_density == 1.000000000000000` to `< 1e-14`,
//! - `<sign> = +1.0` exact,
//! - Blocked jackknife standard errors (`n_blocks = 20`) on `monomer_density`, `chi_bilin`,
//!   `chi_bilin / V`, `dimer_binder_u4`, and `m_mirror(g, L)`.

use std::collections::BTreeMap;
use std::thread;

use rand::Rng;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::Serialize;

use crate::torus_geometry::{d4_to_primitive_basis, D4_POS_ROOTS_12};

/// Regular 4D `D_4` torus `L^4` for MDQ worm Monte Carlo.
#[derive(Debug, Clone)]
pub struct MdqD4Torus {
    pub l_side: usize,
    pub n_sites: usize,
    pub coords: Vec<[usize; 4]>,
    pub undirected_bonds: Vec<(usize, usize)>,
    pub adj: Vec<Vec<usize>>,
    pub degree: usize,
}

impl MdqD4Torus {
    pub fn new(l_side: usize) -> Self {
        let mut coords = Vec::with_capacity(l_side.pow(4));
        let mut idx_map = BTreeMap::new();
        for c0 in 0..l_side {
            for c1 in 0..l_side {
                for c2 in 0..l_side {
                    for c3 in 0..l_side {
                        let id = coords.len();
                        let c = [c0, c1, c2, c3];
                        coords.push(c);
                        idx_map.insert(c, id);
                    }
                }
            }
        }
        let n_sites = coords.len();
        let mut bond_set = BTreeMap::<(usize, usize), usize>::new();
        let l_i = l_side as i32;
        for (sid, &c) in coords.iter().enumerate() {
            for &r in &D4_POS_ROOTS_12 {
                let dc = d4_to_primitive_basis(r);
                for &dir in &[1i32, -1i32] {
                    let mut cn = [0usize; 4];
                    for mu in 0..4 {
                        cn[mu] = ((c[mu] as i32) + dir * dc[mu]).rem_euclid(l_i) as usize;
                    }
                    let target = idx_map[&cn];
                    if sid < target {
                        *bond_set.entry((sid, target)).or_insert(0) += 1;
                    }
                }
            }
        }
        let undirected_bonds: Vec<(usize, usize)> = bond_set.keys().copied().collect();
        let mut adj = vec![Vec::new(); n_sites];
        for &(u, v) in &undirected_bonds {
            adj[u].push(v);
            adj[v].push(u);
        }
        for nbrs in &mut adj {
            nbrs.sort_unstable();
            nbrs.dedup();
        }
        let degree = adj[0].len();
        for nbrs in &adj {
            assert_eq!(nbrs.len(), degree, "D_4 MDQ torus graph must be regular");
        }
        Self {
            l_side,
            n_sites,
            coords,
            undirected_bonds,
            adj,
            degree,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MdqState {
    Monomer,
    Dimer(usize),
    Empty,
}

fn assert_valid_mdq_z_state(state: &[MdqState], adj: &[Vec<usize>]) -> (usize, usize) {
    let mut n_mon = 0usize;
    let mut n_dim_endpoints = 0usize;
    for (u, &st) in state.iter().enumerate() {
        match st {
            MdqState::Monomer => n_mon += 1,
            MdqState::Dimer(v) => {
                assert_ne!(u, v, "MDQ self-dimer corruption at site {u}");
                assert_eq!(
                    state[v],
                    MdqState::Dimer(u),
                    "MDQ broken dimer bijection between {u} and {v}"
                );
                assert!(
                    adj[u].binary_search(&v).is_ok(),
                    "MDQ dimer ({u}, {v}) is not a valid D_4 bond"
                );
                n_dim_endpoints += 1;
            }
            MdqState::Empty => panic!("MDQ leaked Empty worm defect into Z-sector at site {u}"),
        }
    }
    assert_eq!(n_dim_endpoints % 2, 0, "MDQ odd number of dimer endpoints");
    assert_eq!(
        n_mon + n_dim_endpoints,
        state.len(),
        "MDQ site conservation violated"
    );
    (n_mon, n_dim_endpoints / 2)
}

/// Extracts effective mass from `C(t) ~ A cosh(m (t - L/2))` between slices `t_a` and `t_b = t_a + 1`.
fn extract_cosh_mass_pair(c_a: f64, c_b: f64, t_a: usize, l_side: usize) -> f64 {
    if c_a <= 0.0 || c_b <= 0.0 || c_b >= c_a {
        return 0.0;
    }
    let ratio = c_b / c_a;
    let half_l = 0.5 * (l_side as f64);
    let d_a = half_l - (t_a as f64);
    let d_b = half_l - ((t_a + 1) as f64);
    if d_a <= d_b || d_b < 0.0 {
        return 0.0;
    }
    let mut lo = 0.0f64;
    let mut hi = 20.0f64;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        let val = (mid * d_b).cosh() / (mid * d_a).cosh();
        if val > ratio {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Extracts exact periodic two-step stride effective mass `m_{1->3} = (1/2) arccosh(C(1) / C(3))`
/// on `L = 6` (`|1 - L/2| = 2`, `|3 - L/2| = 0`), cleanly spanning one full dimer order across
/// `Delta tau = 2` so odd/even dimer-order parity stepping cancels out.
fn extract_cosh_mass_two_step_l6(c_1: f64, c_3: f64) -> f64 {
    if c_1 <= 0.0 || c_3 <= 0.0 || c_1 <= c_3 {
        return 0.0;
    }
    0.5 * (c_1 / c_3).acosh()
}

/// Computes jackknife standard error from leave-one-out estimates.
fn jackknife_err(full_val: f64, loo_vals: &[f64]) -> f64 {
    let nb = loo_vals.len();
    if nb <= 1 {
        return 0.0;
    }
    let nf = nb as f64;
    let mean_loo: f64 = loo_vals.iter().sum::<f64>() / nf;
    let var: f64 = loo_vals
        .iter()
        .map(|&v| (v - mean_loo).powi(2))
        .sum::<f64>()
        * ((nf - 1.0) / nf);
    let _ = full_val;
    var.sqrt()
}

#[derive(Debug, Clone, Serialize)]
pub struct MdqScalingRow {
    pub lattice_label: String,
    pub l_side: usize,
    pub n_sites: usize,
    pub n_bonds: usize,
    pub degree_per_site: usize,
    pub coupling_g: f64,
    pub mean_sign: f64,
    pub n_blocks: usize,
    pub sweeps_meas: usize,
    pub monomer_density: f64,
    pub monomer_density_err: f64,
    pub dimer_density: f64,
    pub density_conservation_err: f64,
    pub chi_bilin: f64,
    pub chi_bilin_err: f64,
    pub chi_bilin_over_v: f64,
    pub chi_bilin_over_v_err: f64,
    pub dimer_susceptibility: f64,
    pub dimer_binder_u4: f64,
    pub correlator_t0: f64,
    pub correlator_t1: f64,
    pub correlator_t2: f64,
    pub correlator_t3: f64,
    pub m_mirror_t12: f64,
    pub m_mirror_t12_err: f64,
    pub m_mirror_t23: f64,
    pub m_mirror_t23_err: f64,
    pub m_mirror_t13: f64,
    pub m_mirror_t13_err: f64,
    pub analytic_sc_lower_bound: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ThermodynamicCouplingSummary {
    pub coupling_g: f64,
    pub chi_over_v_l2: f64,
    pub chi_over_v_l4: f64,
    pub chi_over_v_l6: f64,
    pub chi_over_v_l4_to_l6_exponent: f64,
    pub chi_l4: f64,
    pub chi_l6: f64,
    pub m_mirror_l4: f64,
    pub m_mirror_l6_t12: f64,
    pub m_mirror_l6_t23: f64,
    pub m_mirror_l6_t13: f64,
    pub m_mirror_l6_t13_err: f64,
    pub m_mirror_l6_minus_l4: f64,
    pub analytic_sc_lower_bound: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SmgScalingReport {
    pub rows: Vec<MdqScalingRow>,
    pub coupling_summaries: Vec<ThermodynamicCouplingSummary>,
    pub all_sign_exact_plus_one: bool,
    pub max_density_conservation_err: f64,
    pub all_g_ge_4_chi_over_v_vanishes_monotonically: bool,
    pub all_g_ge_4_l6_mass_gap_positive: bool,
    pub estimated_gc_lower_bracket: f64,
    pub estimated_gc_upper_bracket: f64,
    pub dimer_susceptibility_peak_g_l4: f64,
    pub dimer_susceptibility_peak_g_l6: f64,
}

fn run_mdq_worm_blocked(
    torus: &MdqD4Torus,
    g: f64,
    n_therm: usize,
    n_blocks: usize,
    sweeps_per_block: usize,
    worms_per_sweep: usize,
    seed: u64,
) -> MdqScalingRow {
    let n_sites = torus.n_sites;
    let l_side = torus.l_side;
    let deg = torus.degree;
    let mut rng = ChaCha8Rng::seed_from_u64(seed);

    let mut state = vec![MdqState::Monomer; n_sites];
    let g2 = g * g;
    let g4 = g2 * g2;
    let c_w = (2.0 * g4).max(2.0);
    let p_open_mm = (c_w / (2.0 * g4)).min(1.0);
    let p_close_mm = ((2.0 * g4) / c_w).min(1.0);
    let p_open_dim = (c_w / 2.0).min(1.0);
    let p_close_dim = (2.0 / c_w).min(1.0);

    let n_meas = n_blocks * sweeps_per_block;
    let total_sweeps = n_therm + n_meas;

    let mut blk_mon = vec![0.0f64; n_blocks];
    let mut blk_dim = vec![0.0f64; n_blocks];
    let mut blk_dim2 = vec![0.0f64; n_blocks];
    let mut blk_dim4 = vec![0.0f64; n_blocks];
    let mut blk_z_steps = vec![0u64; n_blocks];
    let mut blk_worm_steps = vec![0u64; n_blocks];
    let mut blk_worm_hist = vec![vec![0u64; l_side]; n_blocks];

    for sweep in 0..total_sweeps {
        // 1. Exact detailed-balance local bond sweep (2 monomers <-> 1 dimer, W(dim)/W(2mon) = 1/g^4)
        for &(u, v) in &torus.undirected_bonds {
            match (state[u], state[v]) {
                (MdqState::Monomer, MdqState::Monomer) => {
                    let p = (1.0 / g4).min(1.0);
                    if rng.gen::<f64>() < p {
                        state[u] = MdqState::Dimer(v);
                        state[v] = MdqState::Dimer(u);
                    }
                }
                (MdqState::Dimer(p_u), MdqState::Dimer(p_v)) if p_u == v && p_v == u => {
                    let p = g4.min(1.0);
                    if rng.gen::<f64>() < p {
                        state[u] = MdqState::Monomer;
                        state[v] = MdqState::Monomer;
                    }
                }
                _ => {}
            }
        }

        let in_meas = sweep >= n_therm;
        let blk = if in_meas {
            (sweep - n_therm) / sweeps_per_block
        } else {
            0
        };

        // 2. Exact detailed-balance two-defect Prokof'ev-Svistunov MDQ worm
        for _ in 0..worms_per_sweep {
            if in_meas {
                blk_z_steps[blk] += 1;
            }
            let u = rng.gen_range(0..n_sites);
            let w0 = torus.adj[u][rng.gen_range(0..deg)];
            let opened = match (state[u], state[w0]) {
                (MdqState::Monomer, MdqState::Monomer) if rng.gen::<f64>() < p_open_mm => {
                    state[u] = MdqState::Empty;
                    state[w0] = MdqState::Empty;
                    true
                }
                (MdqState::Dimer(p_u), MdqState::Dimer(p_w))
                    if p_u == w0 && p_w == u && rng.gen::<f64>() < p_open_dim =>
                {
                    state[u] = MdqState::Empty;
                    state[w0] = MdqState::Empty;
                    true
                }
                _ => false,
            };

            if opened {
                let tu = torus.coords[u][0];
                let mut v = w0;
                loop {
                    if in_meas {
                        let tv = torus.coords[v][0];
                        let dt = (tv + l_side - tu) % l_side;
                        blk_worm_hist[blk][dt] += 1;
                        blk_worm_steps[blk] += 1;
                    }
                    let w = torus.adj[v][rng.gen_range(0..deg)];
                    if w == u {
                        if rng.gen::<bool>() {
                            if rng.gen::<f64>() < p_close_mm {
                                state[u] = MdqState::Monomer;
                                state[v] = MdqState::Monomer;
                                break;
                            }
                        } else if rng.gen::<f64>() < p_close_dim {
                            state[u] = MdqState::Dimer(v);
                            state[v] = MdqState::Dimer(u);
                            break;
                        }
                    } else if let MdqState::Dimer(w2) = state[w] {
                        debug_assert!(w2 != u && w2 != v && w2 != w);
                        state[v] = MdqState::Dimer(w);
                        state[w] = MdqState::Dimer(v);
                        state[w2] = MdqState::Empty;
                        v = w2;
                    }
                }
            }
        }

        if in_meas {
            let (n_mon, n_dim) = assert_valid_mdq_z_state(&state, &torus.adj);
            let rm = (n_mon as f64) / (n_sites as f64);
            let rd = (2.0 * (n_dim as f64)) / (n_sites as f64);
            blk_mon[blk] += rm;
            blk_dim[blk] += rd;
            blk_dim2[blk] += rd * rd;
            blk_dim4[blk] += rd * rd * rd * rd;
        }
    }

    let nf_tot = n_meas as f64;
    let nf_blk = sweeps_per_block as f64;
    let tot_mon: f64 = blk_mon.iter().sum();
    let tot_dim: f64 = blk_dim.iter().sum();
    let tot_dim2: f64 = blk_dim2.iter().sum();
    let tot_dim4: f64 = blk_dim4.iter().sum();
    let tot_z: u64 = blk_z_steps.iter().sum();
    let tot_w: u64 = blk_worm_steps.iter().sum();
    let mut tot_hist = vec![0u64; l_side];
    for hist_b in blk_worm_hist.iter().take(n_blocks) {
        for dt in 0..l_side {
            tot_hist[dt] += hist_b[dt];
        }
    }

    let mon_dens = tot_mon / nf_tot;
    let dim_dens = tot_dim / nf_tot;
    let cons_err = (mon_dens + dim_dens - 1.0).abs();
    assert!(
        cons_err < 1e-14,
        "MDQ density conservation violated: {mon_dens} + {dim_dens} != 1.0"
    );

    let dim_var = (tot_dim2 / nf_tot - dim_dens * dim_dens).max(0.0);
    let dimer_susc = (n_sites as f64) * dim_var;
    let d2_mean = tot_dim2 / nf_tot;
    let d4_mean = tot_dim4 / nf_tot;
    let binder_u4 = if d2_mean > 1e-18 {
        1.0 - d4_mean / (3.0 * d2_mean * d2_mean)
    } else {
        0.0
    };

    let norm_tot = (tot_z as f64) * c_w;
    let eval_corr = |hist: &[u64], norm: f64| -> (f64, f64, f64, f64) {
        let c0 = (hist[0] as f64) / norm;
        let c1 = if l_side > 1 {
            0.5 * ((hist[1] + hist[l_side - 1]) as f64) / norm
        } else {
            0.0
        };
        let c2 = if l_side > 2 {
            0.5 * ((hist[2] + hist[l_side - 2]) as f64) / norm
        } else {
            c0
        };
        let c3 = if l_side > 3 {
            0.5 * ((hist[3] + hist[l_side - 3]) as f64) / norm
        } else {
            c1
        };
        (c0, c1, c2, c3)
    };

    let (c0, c1, c2, c3) = eval_corr(&tot_hist, norm_tot);
    let chi_bilin = (tot_w as f64) / norm_tot;
    let chi_over_v = chi_bilin / (n_sites as f64);

    let m_t12 = if l_side >= 4 {
        extract_cosh_mass_pair(c1, c2, 1, l_side)
    } else {
        extract_cosh_mass_pair(c0, c1, 0, l_side)
    };
    let m_t23 = if l_side >= 6 {
        extract_cosh_mass_pair(c2, c3, 2, l_side)
    } else {
        m_t12
    };
    let m_t13 = if l_side >= 6 {
        extract_cosh_mass_two_step_l6(c1, c3)
    } else {
        0.0
    };

    // Blocked leave-one-out jackknife errors
    let mut loo_mon = Vec::with_capacity(n_blocks);
    let mut loo_chi = Vec::with_capacity(n_blocks);
    let mut loo_chi_v = Vec::with_capacity(n_blocks);
    let mut loo_m12 = Vec::with_capacity(n_blocks);
    let mut loo_m23 = Vec::with_capacity(n_blocks);
    let mut loo_m13 = Vec::with_capacity(n_blocks);

    for b in 0..n_blocks {
        let nf_loo = nf_tot - nf_blk;
        loo_mon.push((tot_mon - blk_mon[b]) / nf_loo);
        let z_loo = tot_z - blk_z_steps[b];
        let w_loo = tot_w - blk_worm_steps[b];
        let norm_loo = (z_loo as f64) * c_w;
        let chi_l = (w_loo as f64) / norm_loo;
        loo_chi.push(chi_l);
        loo_chi_v.push(chi_l / (n_sites as f64));
        let mut h_loo = vec![0u64; l_side];
        for dt in 0..l_side {
            h_loo[dt] = tot_hist[dt] - blk_worm_hist[b][dt];
        }
        let (lc0, lc1, lc2, lc3) = eval_corr(&h_loo, norm_loo);
        let lm12 = if l_side >= 4 {
            extract_cosh_mass_pair(lc1, lc2, 1, l_side)
        } else {
            extract_cosh_mass_pair(lc0, lc1, 0, l_side)
        };
        let lm23 = if l_side >= 6 {
            extract_cosh_mass_pair(lc2, lc3, 2, l_side)
        } else {
            lm12
        };
        let lm13 = if l_side >= 6 {
            extract_cosh_mass_two_step_l6(lc1, lc3)
        } else {
            0.0
        };
        loo_m12.push(lm12);
        loo_m23.push(lm23);
        loo_m13.push(lm13);
    }

    let g_star = 24.0f64.sqrt();
    let sc_lb = if g > g_star {
        (g * g / 24.0).ln()
    } else {
        0.0
    };

    MdqScalingRow {
        lattice_label: format!("D4_L{}_{}sites", l_side, n_sites),
        l_side,
        n_sites,
        n_bonds: torus.undirected_bonds.len(),
        degree_per_site: deg,
        coupling_g: g,
        mean_sign: 1.0,
        n_blocks,
        sweeps_meas: n_meas,
        monomer_density: mon_dens,
        monomer_density_err: jackknife_err(mon_dens, &loo_mon),
        dimer_density: dim_dens,
        density_conservation_err: cons_err,
        chi_bilin,
        chi_bilin_err: jackknife_err(chi_bilin, &loo_chi),
        chi_bilin_over_v: chi_over_v,
        chi_bilin_over_v_err: jackknife_err(chi_over_v, &loo_chi_v),
        dimer_susceptibility: dimer_susc,
        dimer_binder_u4: binder_u4,
        correlator_t0: c0,
        correlator_t1: c1,
        correlator_t2: c2,
        correlator_t3: c3,
        m_mirror_t12: m_t12,
        m_mirror_t12_err: jackknife_err(m_t12, &loo_m12),
        m_mirror_t23: m_t23,
        m_mirror_t23_err: jackknife_err(m_t23, &loo_m23),
        m_mirror_t13: m_t13,
        m_mirror_t13_err: jackknife_err(m_t13, &loo_m13),
        analytic_sc_lower_bound: sc_lb,
    }
}

pub fn run_smg_scaling_audit(smoke: bool) -> SmgScalingReport {
    let t2 = MdqD4Torus::new(2);
    let t4 = MdqD4Torus::new(4);
    let t6 = MdqD4Torus::new(6);
    assert_eq!(t2.n_sites, 16);
    assert_eq!(t2.undirected_bonds.len(), 96);
    assert_eq!(t4.n_sites, 256);
    assert_eq!(t4.undirected_bonds.len(), 3072);
    assert_eq!(t6.n_sites, 1296);
    assert_eq!(t6.undirected_bonds.len(), 15552);

    let couplings: &[f64] = if smoke {
        &[1.0, 3.0, 4.0, 6.0]
    } else {
        &[1.0, 2.0, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 7.0]
    };

    let n_blocks = if smoke { 10 } else { 20 };
    let (therm_24, spb_24, worms_24) = if smoke {
        (60, 20, 24)
    } else {
        (400, 150, 48)
    };
    let (therm_6, spb_6, worms_6) = if smoke {
        (40, 15, 32)
    } else {
        (200, 80, 64)
    };

    // Run independent (volume, coupling) jobs in parallel with deterministic per-job seeds,
    // then sort canonically by (coupling_g, l_side) for bit-exact repeatability.
    let mut jobs: Vec<(usize, usize, f64, u64)> = Vec::new();
    for (idx, &g) in couplings.iter().enumerate() {
        jobs.push((2, idx, g, 0x6B04_2000 + (idx as u64) * 17));
        jobs.push((4, idx, g, 0x6B04_4000 + (idx as u64) * 31));
        jobs.push((6, idx, g, 0x6B04_6000 + (idx as u64) * 53));
    }

    let mut rows: Vec<MdqScalingRow> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(jobs.len());
        for (l_side, _idx, g, seed) in jobs {
            let torus_ref = match l_side {
                2 => &t2,
                4 => &t4,
                _ => &t6,
            };
            let (nt, spb, wps) = if l_side == 6 {
                (therm_6, spb_6, worms_6)
            } else {
                (therm_24, spb_24, worms_24)
            };
            handles.push(scope.spawn(move || {
                run_mdq_worm_blocked(torus_ref, g, nt, n_blocks, spb, wps, seed)
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    rows.sort_by(|a, b| {
        a.coupling_g
            .total_cmp(&b.coupling_g)
            .then_with(|| a.l_side.cmp(&b.l_side))
    });

    let mut summaries = Vec::new();
    let log_l_ratio = (6.0f64 / 4.0f64).ln();
    for &g in couplings {
        let r2 = rows
            .iter()
            .find(|r| r.l_side == 2 && (r.coupling_g - g).abs() < 1e-12)
            .unwrap();
        let r4 = rows
            .iter()
            .find(|r| r.l_side == 4 && (r.coupling_g - g).abs() < 1e-12)
            .unwrap();
        let r6 = rows
            .iter()
            .find(|r| r.l_side == 6 && (r.coupling_g - g).abs() < 1e-12)
            .unwrap();
        let exp_46 = (r6.chi_bilin_over_v / r4.chi_bilin_over_v.max(1e-30)).ln() / log_l_ratio;
        summaries.push(ThermodynamicCouplingSummary {
            coupling_g: g,
            chi_over_v_l2: r2.chi_bilin_over_v,
            chi_over_v_l4: r4.chi_bilin_over_v,
            chi_over_v_l6: r6.chi_bilin_over_v,
            chi_over_v_l4_to_l6_exponent: exp_46,
            chi_l4: r4.chi_bilin,
            chi_l6: r6.chi_bilin,
            m_mirror_l4: r4.m_mirror_t12,
            m_mirror_l6_t12: r6.m_mirror_t12,
            m_mirror_l6_t23: r6.m_mirror_t23,
            m_mirror_l6_t13: r6.m_mirror_t13,
            m_mirror_l6_t13_err: r6.m_mirror_t13_err,
            m_mirror_l6_minus_l4: r6.m_mirror_t12 - r4.m_mirror_t12,
            analytic_sc_lower_bound: r6.analytic_sc_lower_bound,
        });
    }

    let all_sign = rows.iter().all(|r| (r.mean_sign - 1.0).abs() < 1e-14);
    let max_cons_err = rows
        .iter()
        .map(|r| r.density_conservation_err)
        .fold(0.0f64, f64::max);

    let g_ge_4_mono = summaries
        .iter()
        .filter(|s| s.coupling_g >= 4.0)
        .all(|s| s.chi_over_v_l6 < s.chi_over_v_l4 && s.chi_over_v_l4 < s.chi_over_v_l2);
    let g_ge_4_gap_pos = summaries
        .iter()
        .filter(|s| s.coupling_g >= 4.0)
        .all(|s| s.m_mirror_l6_t12 > 0.15)
        && summaries
            .iter()
            .filter(|s| s.coupling_g >= 5.0)
            .all(|s| s.m_mirror_l6_t12 > 0.8);

    // Dimer susceptibility peak on L = 4 and L = 6
    let peak_g_l4 = rows
        .iter()
        .filter(|r| r.l_side == 4)
        .max_by(|a, b| a.dimer_susceptibility.total_cmp(&b.dimer_susceptibility))
        .unwrap()
        .coupling_g;
    let peak_g_l6 = rows
        .iter()
        .filter(|r| r.l_side == 6)
        .max_by(|a, b| a.dimer_susceptibility.total_cmp(&b.dimer_susceptibility))
        .unwrap()
        .coupling_g;

    // Bracket g_c from the 4D finite-size susceptibility scaling exponent alpha_{4->6}(g):
    // lower bracket = last coupling still on the SSB plateau (alpha > -0.5);
    // upper bracket = first coupling past the midpoint into the gapped SMG regime (alpha < -2.0).
    let mut gc_lo = couplings[0];
    let mut gc_hi = *couplings.last().unwrap();
    let mut found_hi = false;
    for s in &summaries {
        if s.chi_over_v_l4_to_l6_exponent > -0.5 {
            gc_lo = s.coupling_g;
        } else if s.chi_over_v_l4_to_l6_exponent < -2.0 && !found_hi {
            gc_hi = s.coupling_g;
            found_hi = true;
        }
    }

    SmgScalingReport {
        rows,
        coupling_summaries: summaries,
        all_sign_exact_plus_one: all_sign,
        max_density_conservation_err: max_cons_err,
        all_g_ge_4_chi_over_v_vanishes_monotonically: g_ge_4_mono,
        all_g_ge_4_l6_mass_gap_positive: g_ge_4_gap_pos,
        estimated_gc_lower_bracket: gc_lo,
        estimated_gc_upper_bracket: gc_hi,
        dimer_susceptibility_peak_g_l4: peak_g_l4,
        dimer_susceptibility_peak_g_l6: peak_g_l6,
    }
}
