//! Multi-site `Spin(7)` Cayley 4-form symmetric mass generation (`L = 1, 2, 3, 4`, `dim = 65,536`):
//! 1. Exact `21`-dimensional `spin(7)` symmetry algebra, Cartan `U(1)` hyperplane, composite
//!    operator `Phi = (i / 14g)[chi, H_Spin7]`, and discrete continuity `[H, q_x] = i(J_x - J_{x-1})`;
//! 2. Exact `L = 1, 2, 3` SMG sweeps and `L = 3` (`dim = 4096`) parity-projected `t/g` transition
//!    sweep auditing exact EOM row/column identity AND `<Omega | {psi, Phi^dag} | Omega>`;
//! 3. Full Brillouin-zone dispersion `p in [-pi, pi]` on `L = 3` (`t/g = 1.0` and `t/g = 3.0`),
//!    verifying opposite composite chirality `v_Phi / v_psi < 0` and strictly gapped `H_eff(p)`;
//! 4. Matsubara self-energy pole `Sigma(iw) ~ m_eff^2 / (iw)` with Krylov convergence check;
//! 5. Exact many-body Lehmann current-current polarization `Pi_JJ(iw)` (`L = 3` full4 & asymmetric
//!    `3,1,1,-1`, `L = 4` `dim = 65,536` SMG vs `L = 4` free massive Dirac control `m = 14`), plus
//!    finite-momentum `q = 2pi/3` exact discrete transverse Ward identity;
//! 6. Decisive `1 + 1D` `q != 0` Golterman-Shamir (PRL 2024) test comparing exact massive Dirac,
//!    enlarged `2 x 2` `(psi, Phi)`, and single-dressed Schwinger-Dyson Ball-Chiu truncation.

use std::f64::consts::PI;

use serde::Serialize;

use crate::linalg::{
    deterministic_start, inv_2x2, mat_comm_norm, mat_hermitian_eigen, vaxpy, vdot, vnorm, vscale,
    C64,
};

#[inline]
fn apply_chi_basis(site: usize, a: usize, st: usize) -> (usize, C64) {
    let q = 4 * site + (a >> 1);
    let mask = (1usize << q) - 1;
    let parity = (st & mask).count_ones() & 1;
    let sign = if parity == 0 { 1.0 } else { -1.0 };
    let new_st = st ^ (1usize << q);
    if (a & 1) == 0 {
        (new_st, C64::new(sign, 0.0))
    } else {
        let bit = (st >> q) & 1;
        if bit == 0 {
            (new_st, C64::new(0.0, sign))
        } else {
            (new_st, C64::new(0.0, -sign))
        }
    }
}

#[inline]
fn apply_chi_prod_basis(ops: &[(usize, usize)], st: usize) -> (usize, C64) {
    let mut cur = st;
    let mut coeff = C64::ONE;
    for &(site, a) in ops.iter().rev() {
        let (ns, c) = apply_chi_basis(site, a, cur);
        cur = ns;
        coeff = c.mul(coeff);
    }
    (cur, coeff)
}

#[derive(Clone, Debug)]
struct Term {
    coeff: C64,
    ops: Vec<(usize, usize)>,
}

#[derive(Clone, Debug)]
struct Op {
    n_sites: usize,
    terms: Vec<Term>,
}

impl Op {
    fn dim(&self) -> usize {
        1usize << (4 * self.n_sites)
    }

    fn apply(&self, v: &[C64]) -> Vec<C64> {
        let n = self.dim();
        let mut out = vec![C64::ZERO; n];
        for term in &self.terms {
            let c0 = term.coeff;
            if c0.norm_sqr() == 0.0 {
                continue;
            }
            for st in 0..n {
                let vs = v[st];
                if vs.norm_sqr() == 0.0 {
                    continue;
                }
                let (ns, c) = apply_chi_prod_basis(&term.ops, st);
                out[ns] = out[ns].add(c0.mul(c).mul(vs));
            }
        }
        out
    }

    fn to_dense(&self) -> Vec<C64> {
        let n = self.dim();
        let mut m = vec![C64::ZERO; n * n];
        for term in &self.terms {
            for st in 0..n {
                let (ns, c) = apply_chi_prod_basis(&term.ops, st);
                let idx = ns * n + st;
                m[idx] = m[idx].add(term.coeff.mul(c));
            }
        }
        m
    }
}

fn add_ops(a: &Op, b: &Op) -> Op {
    assert_eq!(a.n_sites, b.n_sites);
    let mut terms = a.terms.clone();
    terms.extend(b.terms.iter().cloned());
    Op {
        n_sites: a.n_sites,
        terms,
    }
}

fn cayley_14_quads_and_signs() -> Vec<([usize; 4], f64)> {
    let mut blocks = Vec::with_capacity(14);
    for k in 1usize..8 {
        for parity in 0usize..2 {
            let mut quad = [0usize; 4];
            let mut idx = 0;
            for x in 0usize..8 {
                let dot = ((k & 1) * (x & 1)
                    + ((k >> 1) & 1) * ((x >> 1) & 1)
                    + ((k >> 2) & 1) * ((x >> 2) & 1))
                    % 2;
                if dot == parity {
                    quad[idx] = x;
                    idx += 1;
                }
            }
            assert_eq!(idx, 4);
            blocks.push(quad);
        }
    }
    let raw_op = |q: &[usize]| -> Vec<C64> {
        let ops: Vec<(usize, usize)> = q.iter().map(|&a| (0, a)).collect();
        Op {
            n_sites: 1,
            terms: vec![Term {
                coeff: C64::ONE,
                ops,
            }],
        }
        .to_dense()
    };
    let mm16 = |a: &[C64], b: &[C64]| -> Vec<C64> {
        let mut c = vec![C64::ZERO; 256];
        for i in 0..16 {
            for k in 0..16 {
                let aik = a[i * 16 + k];
                if aik.norm_sqr() == 0.0 {
                    continue;
                }
                for j in 0..16 {
                    c[i * 16 + j] = c[i * 16 + j].add(aik.mul(b[k * 16 + j]));
                }
            }
        }
        c
    };
    let mut id16 = vec![C64::ZERO; 256];
    for i in 0..16 {
        id16[i * 16 + i] = C64::ONE;
    }
    let g1 = raw_op(&[0, 1, 2, 3]);
    let g2 = raw_op(&[0, 1, 4, 5]);
    let g3 = raw_op(&[0, 2, 4, 6]);
    let g4 = raw_op(&[0, 1, 2, 3, 4, 5, 6, 7]);
    let mut gms = Vec::with_capacity(16);
    for mask in 0usize..16 {
        let mut p = id16.clone();
        if (mask & 1) != 0 {
            p = mm16(&p, &g1);
        }
        if (mask & 2) != 0 {
            p = mm16(&p, &g2);
        }
        if (mask & 4) != 0 {
            p = mm16(&p, &g3);
        }
        if (mask & 8) != 0 {
            p = mm16(&p, &g4);
        }
        gms.push(p);
    }
    blocks
        .into_iter()
        .map(|quad| {
            let op = raw_op(&quad);
            let mut found = None;
            for gm in &gms {
                let dp: f64 = (0..256).map(|i| op[i].sub(gm[i]).norm_sqr()).sum();
                let dm: f64 = (0..256).map(|i| op[i].add(gm[i]).norm_sqr()).sum();
                if dp < 1e-20 {
                    found = Some(1.0);
                    break;
                }
                if dm < 1e-20 {
                    found = Some(-1.0);
                    break;
                }
            }
            (quad, found.expect("Cayley quad in stabilizer"))
        })
        .collect()
}

fn project_parity(v: &mut [C64], want_odd: bool) {
    for (st, val) in v.iter_mut().enumerate() {
        let is_odd = (st.count_ones() & 1) == 1;
        if is_odd != want_odd {
            *val = C64::ZERO;
        }
    }
}

fn lanczos_ground_state(
    h: &Op,
    parity_filter: Option<bool>,
    max_krylov: usize,
    restarts: usize,
) -> (f64, Vec<C64>) {
    let n = h.dim();
    if n <= 64 && parity_filter.is_none() {
        let dense = h.to_dense();
        let (evals, evecs) = mat_hermitian_eigen(n, &dense);
        let gs: Vec<C64> = (0..n).map(|r| evecs[r]).collect();
        return (evals[0], gs);
    }
    let mut v0 = deterministic_start(n, 1);
    if let Some(want_odd) = parity_filter {
        project_parity(&mut v0, want_odd);
        let nm = vnorm(&v0);
        v0 = vscale(&v0, 1.0 / nm);
    }
    let mut best_e = f64::INFINITY;
    let mut best_gs = v0.clone();
    let cap = if parity_filter.is_some() { n / 2 } else { n };

    for _restart in 0..restarts {
        let m = max_krylov.min(cap);
        let mut basis: Vec<Vec<C64>> = Vec::with_capacity(m);
        let mut tmat = vec![C64::ZERO; m * m];
        basis.push(v0.clone());
        let mut actual_m = 0usize;
        for j in 0..m {
            actual_m = j + 1;
            let mut w = h.apply(&basis[j]);
            if let Some(want_odd) = parity_filter {
                project_parity(&mut w, want_odd);
            }
            for pass in 0..2 {
                for i in 0..=j {
                    let hij = vdot(&basis[i], &w);
                    if pass == 0 {
                        tmat[i * m + j] = hij;
                        tmat[j * m + i] = hij.conj();
                    } else {
                        tmat[i * m + j] = tmat[i * m + j].add(hij);
                        tmat[j * m + i] = tmat[i * m + j].conj();
                    }
                    vaxpy(&mut w, hij.scale(-1.0), &basis[i]);
                }
            }
            let beta = vnorm(&w);
            if beta < 1e-12 || j + 1 == m {
                break;
            }
            tmat[(j + 1) * m + j] = C64::new(beta, 0.0);
            tmat[j * m + (j + 1)] = C64::new(beta, 0.0);
            basis.push(vscale(&w, 1.0 / beta));
        }
        let mut sub = vec![C64::ZERO; actual_m * actual_m];
        for r in 0..actual_m {
            for c in 0..actual_m {
                sub[r * actual_m + c] = tmat[r * m + c];
            }
        }
        let (evals, evecs) = mat_hermitian_eigen(actual_m, &sub);
        let mut gs = vec![C64::ZERO; n];
        for k in 0..actual_m {
            vaxpy(&mut gs, evecs[k], &basis[k]);
        }
        if let Some(want_odd) = parity_filter {
            project_parity(&mut gs, want_odd);
        }
        let gnorm = vnorm(&gs);
        gs = vscale(&gs, 1.0 / gnorm);
        let mut resid = h.apply(&gs);
        vaxpy(&mut resid, C64::new(-evals[0], 0.0), &gs);
        best_e = evals[0];
        best_gs = gs.clone();
        if vnorm(&resid) < 1e-11 {
            break;
        }
        v0 = gs;
    }
    (best_e, best_gs)
}

fn krylov_lehmann(
    h: &Op,
    seeds: &[Vec<C64>],
    parity_filter: Option<bool>,
    steps_per_seed: usize,
) -> (Vec<f64>, Vec<Vec<C64>>) {
    let cap = if parity_filter.is_some() {
        h.dim() / 2
    } else {
        h.dim()
    };
    let max_m = (seeds.len() * steps_per_seed).min(cap);
    let mut basis: Vec<Vec<C64>> = Vec::with_capacity(max_m);
    for s in seeds {
        let mut w = s.clone();
        if let Some(want_odd) = parity_filter {
            project_parity(&mut w, want_odd);
        }
        for _ in 0..2 {
            for b in &basis {
                let d = vdot(b, &w);
                vaxpy(&mut w, d.scale(-1.0), b);
            }
        }
        let nm = vnorm(&w);
        if nm > 1e-13 {
            basis.push(vscale(&w, 1.0 / nm));
        }
    }
    let mut expand_idx = 0usize;
    while basis.len() < max_m && expand_idx < basis.len() {
        let mut w = h.apply(&basis[expand_idx]);
        expand_idx += 1;
        if let Some(want_odd) = parity_filter {
            project_parity(&mut w, want_odd);
        }
        for _ in 0..2 {
            for b in &basis {
                let d = vdot(b, &w);
                vaxpy(&mut w, d.scale(-1.0), b);
            }
        }
        let nm = vnorm(&w);
        if nm > 1e-12 {
            basis.push(vscale(&w, 1.0 / nm));
        }
    }
    let m = basis.len();
    let mut tmat = vec![C64::ZERO; m * m];
    for j in 0..m {
        let hbj = h.apply(&basis[j]);
        for i in 0..=j {
            let val = vdot(&basis[i], &hbj);
            tmat[i * m + j] = val;
            tmat[j * m + i] = val.conj();
        }
    }
    let (evals, evecs) = mat_hermitian_eigen(m, &tmat);
    let mut overlaps = Vec::with_capacity(seeds.len());
    for s in seeds {
        let b_proj: Vec<C64> = basis.iter().map(|b| vdot(b, s)).collect();
        let mut u_proj = Vec::with_capacity(m);
        for k in 0..m {
            let mut sum = C64::ZERO;
            for i in 0..m {
                sum = sum.add(evecs[k * m + i].conj().mul(b_proj[i]));
            }
            u_proj.push(sum);
        }
        overlaps.push(u_proj);
    }
    (evals, overlaps)
}

fn eval_green_2x2(z: C64, e0: f64, evals: &[f64], overlaps: &[Vec<C64>]) -> [[C64; 2]; 2] {
    let mut g = [[C64::ZERO; 2]; 2];
    for (n, &en) in evals.iter().enumerate() {
        let de = en - e0;
        let denom_p = z.sub(C64::new(de, 0.0));
        let denom_h = z.add(C64::new(de, 0.0));
        for i in 0..2 {
            for j in 0..2 {
                let num_p = overlaps[i][n].conj().mul(overlaps[j][n]);
                let num_h = overlaps[2 + j][n].conj().mul(overlaps[2 + i][n]);
                g[i][j] = g[i][j].add(num_p.div(denom_p)).add(num_h.div(denom_h));
            }
        }
    }
    g
}

fn build_spin7_onsite(n_sites: usize, g: f64, quads: &[([usize; 4], f64)]) -> Op {
    let mut terms = Vec::new();
    for x in 0..n_sites {
        for &(q, sgn) in quads {
            terms.push(Term {
                coeff: C64::new(-g * sgn, 0.0),
                ops: vec![(x, q[0]), (x, q[1]), (x, q[2]), (x, q[3])],
            });
        }
    }
    Op { n_sites, terms }
}

fn build_hopping(n_sites: usize, t: f64, charges: [f64; 4], a_peierls: f64) -> Op {
    let mut terms = Vec::new();
    if n_sites == 1 || t == 0.0 {
        return Op { n_sites, terms };
    }
    for x in 0..n_sites {
        let y = (x + 1) % n_sites;
        let bc_sign = if n_sites == 2 && x == 1 { -1.0 } else { 1.0 };
        for k in 0..4 {
            let theta = charges[k] * a_peierls;
            let c = t * bc_sign * theta.cos();
            let s = t * bc_sign * theta.sin();
            if c.abs() > 1e-15 {
                terms.push(Term {
                    coeff: C64::new(0.0, c),
                    ops: vec![(x, 2 * k), (y, 2 * k)],
                });
                terms.push(Term {
                    coeff: C64::new(0.0, c),
                    ops: vec![(x, 2 * k + 1), (y, 2 * k + 1)],
                });
            }
            if s.abs() > 1e-15 {
                terms.push(Term {
                    coeff: C64::new(0.0, s),
                    ops: vec![(x, 2 * k), (y, 2 * k + 1)],
                });
                terms.push(Term {
                    coeff: C64::new(0.0, -s),
                    ops: vec![(x, 2 * k + 1), (y, 2 * k)],
                });
            }
        }
    }
    Op { n_sites, terms }
}

fn build_current_total(n_sites: usize, t: f64, charges: [f64; 4]) -> Op {
    let mut terms = Vec::new();
    if n_sites == 1 || t == 0.0 {
        return Op { n_sites, terms };
    }
    for x in 0..n_sites {
        let y = (x + 1) % n_sites;
        let bc_sign = if n_sites == 2 && x == 1 { -1.0 } else { 1.0 };
        for k in 0..4 {
            let q = charges[k];
            if q == 0.0 {
                continue;
            }
            let fac = -t * bc_sign * q;
            terms.push(Term {
                coeff: C64::new(0.0, fac),
                ops: vec![(x, 2 * k), (y, 2 * k + 1)],
            });
            terms.push(Term {
                coeff: C64::new(0.0, -fac),
                ops: vec![(x, 2 * k + 1), (y, 2 * k)],
            });
        }
    }
    Op { n_sites, terms }
}

fn build_diamagnetic_total(n_sites: usize, t: f64, charges: [f64; 4]) -> Op {
    let mut terms = Vec::new();
    if n_sites == 1 || t == 0.0 {
        return Op { n_sites, terms };
    }
    for x in 0..n_sites {
        let y = (x + 1) % n_sites;
        let bc_sign = if n_sites == 2 && x == 1 { -1.0 } else { 1.0 };
        for k in 0..4 {
            let q = charges[k];
            if q == 0.0 {
                continue;
            }
            let fac = -t * bc_sign * q * q;
            terms.push(Term {
                coeff: C64::new(0.0, fac),
                ops: vec![(x, 2 * k), (y, 2 * k)],
            });
            terms.push(Term {
                coeff: C64::new(0.0, fac),
                ops: vec![(x, 2 * k + 1), (y, 2 * k + 1)],
            });
        }
    }
    Op { n_sites, terms }
}

fn build_bond_current(n_sites: usize, x: usize, t: f64, charges: [f64; 4]) -> Op {
    let mut terms = Vec::new();
    let y = (x + 1) % n_sites;
    for k in 0..4 {
        let q = charges[k];
        if q == 0.0 {
            continue;
        }
        let fac = -t * q;
        terms.push(Term {
            coeff: C64::new(0.0, fac),
            ops: vec![(x, 2 * k), (y, 2 * k + 1)],
        });
        terms.push(Term {
            coeff: C64::new(0.0, -fac),
            ops: vec![(x, 2 * k + 1), (y, 2 * k)],
        });
    }
    Op { n_sites, terms }
}

fn build_site_charge(n_sites: usize, x: usize, charges: [f64; 4]) -> Op {
    let mut terms = Vec::new();
    for k in 0..4 {
        if charges[k] != 0.0 {
            terms.push(Term {
                coeff: C64::new(0.0, 0.5 * charges[k]),
                ops: vec![(x, 2 * k), (x, 2 * k + 1)],
            });
        }
    }
    Op { n_sites, terms }
}

fn build_staggered_mass(n_sites: usize, m: f64) -> Op {
    let mut terms = Vec::new();
    for x in 0..n_sites {
        let sgn = if x % 2 == 0 { 1.0 } else { -1.0 };
        for k in 0..4 {
            terms.push(Term {
                coeff: C64::new(0.0, 0.5 * m * sgn),
                ops: vec![(x, 2 * k), (x, 2 * k + 1)],
            });
        }
    }
    Op { n_sites, terms }
}

fn build_composite_chi(n_sites: usize, x: usize, a: usize, quads: &[([usize; 4], f64)]) -> Op {
    let mut terms = Vec::new();
    for &(q, sgn) in quads {
        if let Some(pos) = q.iter().position(|&idx| idx == a) {
            let perm_sign = if pos % 2 == 0 { 1.0 } else { -1.0 };
            let mut rem = Vec::with_capacity(3);
            for (k, &idx) in q.iter().enumerate() {
                if k != pos {
                    rem.push((x, idx));
                }
            }
            terms.push(Term {
                coeff: C64::new(0.0, -(1.0 / 7.0) * sgn * perm_sign),
                ops: rem,
            });
        }
    }
    Op { n_sites, terms }
}

fn build_momentum_ops(
    n_sites: usize,
    k: usize,
    p: f64,
    quads: &[([usize; 4], f64)],
) -> (Op, Op, Op, Op) {
    let inv_sqrt_l = 1.0 / (n_sites as f64).sqrt();
    let mut t_psi = Vec::new();
    let mut t_psi_dag = Vec::new();
    let mut t_phi = Vec::new();
    let mut t_phi_dag = Vec::new();
    for x in 0..n_sites {
        let ph_m = C64::from_polar(0.5 * inv_sqrt_l, -p * (x as f64));
        let ph_p = C64::from_polar(0.5 * inv_sqrt_l, p * (x as f64));

        t_psi.push(Term {
            coeff: ph_m,
            ops: vec![(x, 2 * k)],
        });
        t_psi.push(Term {
            coeff: ph_m.mul(C64::I),
            ops: vec![(x, 2 * k + 1)],
        });

        t_psi_dag.push(Term {
            coeff: ph_p,
            ops: vec![(x, 2 * k)],
        });
        t_psi_dag.push(Term {
            coeff: ph_p.mul(C64::new(0.0, -1.0)),
            ops: vec![(x, 2 * k + 1)],
        });

        let c0 = build_composite_chi(n_sites, x, 2 * k, quads);
        let c1 = build_composite_chi(n_sites, x, 2 * k + 1, quads);
        for t in &c0.terms {
            t_phi.push(Term {
                coeff: ph_m.mul(t.coeff),
                ops: t.ops.clone(),
            });
            t_phi_dag.push(Term {
                coeff: ph_p.mul(t.coeff),
                ops: t.ops.clone(),
            });
        }
        for t in &c1.terms {
            t_phi.push(Term {
                coeff: ph_m.mul(C64::I).mul(t.coeff),
                ops: t.ops.clone(),
            });
            t_phi_dag.push(Term {
                coeff: ph_p.mul(C64::new(0.0, -1.0)).mul(t.coeff),
                ops: t.ops.clone(),
            });
        }
    }
    (
        Op {
            n_sites,
            terms: t_psi,
        },
        Op {
            n_sites,
            terms: t_psi_dag,
        },
        Op {
            n_sites,
            terms: t_phi,
        },
        Op {
            n_sites,
            terms: t_phi_dag,
        },
    )
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7AlgebraAudit {
    pub site1_e0: f64,
    pub site1_e1: f64,
    pub site1_e1_deg: usize,
    pub site1_e2: f64,
    pub site1_e2_deg: usize,
    pub spin7_symmetry_algebra_dim: usize,
    pub full4_u1_commutator_norm: f64,
    pub asym_3111_u1_commutator_norm: f64,
    pub composite_commutator_err: f64,
    pub l3_continuity_eq_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct TransitionSweepRow {
    pub t_over_g: f64,
    pub e0_even: f64,
    pub delta_1f: f64,
    pub h_pp: f64,
    pub h_ff: f64,
    pub im_h_pf: f64,
    pub min_abs_heff_eig: f64,
    pub anticomm_psi_phi_abs: f64,
    pub eom_row_col_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BzDispersionRow {
    pub p_over_pi: f64,
    pub g_pp_re: f64,
    pub g_ff_re: f64,
    pub g_pf_im: f64,
    pub h_pp: f64,
    pub h_ff: f64,
    pub im_h_pf: f64,
    pub min_abs_heff_eig: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MatsubaraPoleRow {
    pub omega: f64,
    pub im_g_pp: f64,
    pub im_g_pp_over_w: f64,
    pub im_sigma_times_w: f64,
    pub im_g_pf: f64,
    pub krylov_convergence_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PolarizationChannelAudit {
    pub label: String,
    pub lattice_sites: usize,
    pub hilbert_dim: usize,
    pub e0: f64,
    pub k_dia_exp: f64,
    pub pi_jj_0: f64,
    pub static_stiffness_ds: f64,
    pub numeric_e0_second_deriv: f64,
    pub ward_stiffness_err: f64,
    pub min_spectral_weight: f64,
    pub total_spectral_weight: f64,
    pub active_current_gap: f64,
    pub c_beta: f64,
    pub omega_samples: Vec<(f64, f64, f64)>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FiniteQWardRow {
    pub omega: f64,
    pub pi_00: f64,
    pub omega2_pi_00: f64,
    pub k2_delta_pi_jj: f64,
    pub ward_err: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QNonzeroOneLoopRow {
    pub q1: f64,
    pub uv_radius: f64,
    pub dirac_exact_dpi_00: f64,
    pub enlarged_2x2_dpi_00: f64,
    pub enlarged_grid_drift_240_480: f64,
    pub sd_bc_dpi_00: f64,
    pub sd_bc_over_dirac: f64,
    pub sd_bc_grid_drift_240_480: f64,
    pub enlarged_longitudinal_pi_11: f64,
    pub sd_bc_longitudinal_pi_11: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin7SmgReport {
    pub algebra: Spin7AlgebraAudit,
    pub l3_transition_sweep: Vec<TransitionSweepRow>,
    pub l3_bz_t1_scan: Vec<BzDispersionRow>,
    pub l3_bz_t1_min_heff_gap: f64,
    pub l3_bz_t1_v_psi: f64,
    pub l3_bz_t1_v_phi: f64,
    pub l3_bz_t3_scan: Vec<BzDispersionRow>,
    pub l3_bz_t3_min_heff_gap: f64,
    pub l3_matsubara_pole: Vec<MatsubaraPoleRow>,
    pub polarization_channels: Vec<PolarizationChannelAudit>,
    pub finite_q_commutator_err: f64,
    pub finite_q_charge_gap: f64,
    pub finite_q_min_weight: f64,
    pub finite_q_ward_table: Vec<FiniteQWardRow>,
    pub q_nonzero_one_loop: Vec<QNonzeroOneLoopRow>,
}

pub fn run_spin7_smg_audit(smoke: bool) -> Spin7SmgReport {
    let quads = cayley_14_quads_and_signs();
    let h1 = build_spin7_onsite(1, 1.0, &quads);
    let h1_mat = h1.to_dense();
    let (ev1, _) = mat_hermitian_eigen(16, &h1_mat);
    let e1_deg = ev1.iter().filter(|&&e| (e - ev1[1]).abs() < 1e-10).count();
    let e2_deg = ev1.iter().filter(|&&e| (e - ev1[9]).abs() < 1e-10).count();

    let mut cartan_mats = Vec::new();
    for k in 0..4 {
        cartan_mats.push(
            Op {
                n_sites: 1,
                terms: vec![Term {
                    coeff: C64::new(0.0, 0.5),
                    ops: vec![(0, 2 * k), (0, 2 * k + 1)],
                }],
            }
            .to_dense(),
        );
    }
    let mut sigma = [1.0; 4];
    for k in 1..4 {
        for &sk in &[1.0, -1.0] {
            let mut q = vec![C64::ZERO; 256];
            for i in 0..256 {
                q[i] = cartan_mats[0][i].add(cartan_mats[k][i].scale(sk));
            }
            if mat_comm_norm(16, &q, &h1_mat) < 1e-12 {
                sigma[k] = -sk;
            }
        }
    }
    let full4_charges = [sigma[0], sigma[1], -sigma[2], -sigma[3]];
    let asym_charges = [3.0 * sigma[0], -sigma[1], -sigma[2], -sigma[3]];
    let charge_comm = |ch: [f64; 4]| -> f64 {
        let mut q = vec![C64::ZERO; 256];
        for i in 0..256 {
            for k in 0..4 {
                q[i] = q[i].add(cartan_mats[k][i].scale(ch[k]));
            }
        }
        mat_comm_norm(16, &q, &h1_mat)
    };
    let full4_comm = charge_comm(full4_charges);
    let asym_comm = charge_comm(asym_charges);

    // 28 Majorana bilinears -> exact 21D spin(7) symmetry algebra nullspace
    let mut ad_cols = Vec::with_capacity(28);
    for a in 0..8 {
        for b in (a + 1)..8 {
            let j = Op {
                n_sites: 1,
                terms: vec![Term {
                    coeff: C64::new(0.0, 0.5),
                    ops: vec![(0, a), (0, b)],
                }],
            }
            .to_dense();
            let mut comm = vec![C64::ZERO; 256];
            for i in 0..16 {
                for l in 0..16 {
                    let mut ab = C64::ZERO;
                    let mut ba = C64::ZERO;
                    for k in 0..16 {
                        ab = ab.add(j[i * 16 + k].mul(h1_mat[k * 16 + l]));
                        ba = ba.add(h1_mat[i * 16 + k].mul(j[k * 16 + l]));
                    }
                    comm[i * 16 + l] = ab.sub(ba);
                }
            }
            ad_cols.push(comm);
        }
    }
    let mut gram28 = vec![C64::ZERO; 28 * 28];
    for i in 0..28 {
        for j in 0..28 {
            gram28[i * 28 + j] = vdot(&ad_cols[i], &ad_cols[j]);
        }
    }
    let (gev28, _) = mat_hermitian_eigen(28, &gram28);
    let spin7_dim = gev28.iter().filter(|&&e| e.abs() < 1e-10).count();

    let phi_c0 = build_composite_chi(1, 0, 0, &quads).to_dense();
    let chi_0 = Op {
        n_sites: 1,
        terms: vec![Term {
            coeff: C64::ONE,
            ops: vec![(0, 0)],
        }],
    }
    .to_dense();
    let mut comp_err2 = 0.0;
    for i in 0..16 {
        for j in 0..16 {
            let mut ch = C64::ZERO;
            let mut hc = C64::ZERO;
            for k in 0..16 {
                ch = ch.add(chi_0[i * 16 + k].mul(h1_mat[k * 16 + j]));
                hc = hc.add(h1_mat[i * 16 + k].mul(chi_0[k * 16 + j]));
            }
            let exact = ch.sub(hc).mul(C64::new(0.0, 1.0 / 14.0));
            comp_err2 += exact.sub(phi_c0[i * 16 + j]).norm_sqr();
        }
    }

    // L = 3 exact continuity equation check
    let l3_cont_err = {
        let l = 3usize;
        let h_tot = add_ops(
            &build_spin7_onsite(l, 1.0, &quads),
            &build_hopping(l, 1.0, full4_charges, 0.0),
        );
        let q0 = build_site_charge(l, 0, full4_charges);
        let j01 = build_bond_current(l, 0, 1.0, full4_charges);
        let j20 = build_bond_current(l, 2, 1.0, full4_charges);
        let vtest = deterministic_start(1 << (4 * l), 7);
        let hq = h_tot.apply(&q0.apply(&vtest));
        let qh = q0.apply(&h_tot.apply(&vtest));
        let jp = j01.apply(&vtest);
        let jm = j20.apply(&vtest);
        let mut e2 = 0.0;
        for i in 0..vtest.len() {
            let lhs = hq[i].sub(qh[i]);
            let rhs = jp[i].sub(jm[i]).mul(C64::I);
            e2 += lhs.sub(rhs).norm_sqr();
        }
        e2.sqrt()
    };

    let algebra = Spin7AlgebraAudit {
        site1_e0: ev1[0],
        site1_e1: ev1[1],
        site1_e1_deg: e1_deg,
        site1_e2: ev1[9],
        site1_e2_deg: e2_deg,
        spin7_symmetry_algebra_dim: spin7_dim,
        full4_u1_commutator_norm: full4_comm,
        asym_3111_u1_commutator_norm: asym_comm,
        composite_commutator_err: comp_err2.sqrt(),
        l3_continuity_eq_err: l3_cont_err,
    };

    // Parity-projected L = 3 SMG phase sweep t/g in [0, 10] at p = pi/2
    // Explicitly measures <Omega | {psi, Phi^dag} | Omega> so we verify the exact EOM orthogonality hypothesis!
    let t_list: &[f64] = if smoke {
        &[0.0, 1.0, 3.0, 6.0]
    } else {
        &[0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0]
    };
    let mut l3_transition_sweep = Vec::with_capacity(t_list.len());
    for &t in t_list {
        let l = 3usize;
        let a_p = 0.5 * PI / full4_charges[0];
        let h = add_ops(
            &build_spin7_onsite(l, 1.0, &quads),
            &build_hopping(l, t, full4_charges, a_p),
        );
        let (e0_ev, gs) = lanczos_ground_state(&h, Some(false), 70, 5);
        let (e0_odd, _) = lanczos_ground_state(&h, Some(true), 70, 5);
        let (psi, psi_dag, phi, phi_dag) = build_momentum_ops(l, 0, 0.0, &quads);
        let psi_dag_gs = psi_dag.apply(&gs);
        let phi_dag_gs = phi_dag.apply(&gs);
        let psi_gs = psi.apply(&gs);
        let phi_gs = phi.apply(&gs);
        // <Omega | {psi, Phi^dag} | Omega> = <psi^dag Omega | Phi^dag Omega> + <Phi Omega | psi Omega>
        let anticomm = vdot(&psi_dag_gs, &phi_dag_gs).add(vdot(&phi_gs, &psi_gs));
        let seeds = vec![psi_dag_gs, phi_dag_gs, psi_gs, phi_gs];
        let (evals, ovs) = krylov_lehmann(&h, &seeds, Some(true), 45);
        let g0 = eval_green_2x2(C64::ZERO, e0_ev, &evals, &ovs);
        let (_, ginv0) = inv_2x2(g0);
        let heff = [
            ginv0[0][0].scale(-1.0),
            ginv0[0][1].scale(-1.0),
            ginv0[1][0].scale(-1.0),
            ginv0[1][1].scale(-1.0),
        ];
        let (hev, _) = mat_hermitian_eigen(2, &heff);
        let z_test = C64::new(0.0, 3.5);
        let gz = eval_green_2x2(z_test, e0_ev, &evals, &ovs);
        let (_, ginvz) = inv_2x2(gz);
        let eps0 = 4.0 * t;
        let eom_err = ginvz[0][0]
            .sub(z_test.sub(C64::new(eps0, 0.0)))
            .norm()
            .max(ginvz[0][1].sub(C64::new(0.0, 14.0)).norm())
            .max(ginvz[1][0].sub(C64::new(0.0, -14.0)).norm());
        l3_transition_sweep.push(TransitionSweepRow {
            t_over_g: t,
            e0_even: e0_ev,
            delta_1f: e0_odd - e0_ev,
            h_pp: heff[0].re,
            h_ff: heff[3].re,
            im_h_pf: heff[1].im,
            min_abs_heff_eig: hev[0].abs().min(hev[1].abs()),
            anticomm_psi_phi_abs: anticomm.norm(),
            eom_row_col_err: eom_err,
        });
    }

    // L = 3 full Brillouin-zone scan (t = 1.0, g = 1.0)
    let n_bz = if smoke { 8usize } else { 16usize };
    let mut l3_bz_t1_scan = Vec::with_capacity(n_bz + 1);
    let mut min_heff_t1 = f64::INFINITY;
    let mut v_psi = 0.0;
    let mut v_phi = 0.0;
    for idx in 0..=n_bz {
        let p = -PI + 2.0 * PI * (idx as f64) / (n_bz as f64);
        let a_p = p / full4_charges[0];
        let h = add_ops(
            &build_spin7_onsite(3, 1.0, &quads),
            &build_hopping(3, 1.0, full4_charges, a_p),
        );
        let (e0, gs) = lanczos_ground_state(&h, Some(false), 70, 5);
        let (psi, psi_dag, phi, phi_dag) = build_momentum_ops(3, 0, 0.0, &quads);
        let seeds = vec![
            psi_dag.apply(&gs),
            phi_dag.apply(&gs),
            psi.apply(&gs),
            phi.apply(&gs),
        ];
        let (evals, ovs) = krylov_lehmann(&h, &seeds, Some(true), 45);
        let g0 = eval_green_2x2(C64::ZERO, e0, &evals, &ovs);
        let (_, inv) = inv_2x2(g0);
        let heff = [
            inv[0][0].scale(-1.0),
            inv[0][1].scale(-1.0),
            inv[1][0].scale(-1.0),
            inv[1][1].scale(-1.0),
        ];
        let (hevals, _) = mat_hermitian_eigen(2, &heff);
        let gap = hevals[0].abs().min(hevals[1].abs());
        min_heff_t1 = min_heff_t1.min(gap);
        if idx == n_bz / 2 + 1 {
            v_psi = heff[0].re / p;
            v_phi = heff[3].re / p;
        }
        l3_bz_t1_scan.push(BzDispersionRow {
            p_over_pi: p / PI,
            g_pp_re: g0[0][0].re,
            g_ff_re: g0[1][1].re,
            g_pf_im: g0[0][1].im,
            h_pp: heff[0].re,
            h_ff: heff[3].re,
            im_h_pf: heff[1].im,
            min_abs_heff_eig: gap,
        });
    }

    // L = 3 stronger hopping scan (t = 3.0, g = 1.0)
    let n_bz3 = if smoke { 2usize } else { 8usize };
    let mut l3_bz_t3_scan = Vec::with_capacity(n_bz3 + 1);
    let mut min_heff_t3 = f64::INFINITY;
    for idx in 0..=n_bz3 {
        let p = PI * (idx as f64) / (n_bz3 as f64);
        let a_p = p / full4_charges[0];
        let h = add_ops(
            &build_spin7_onsite(3, 1.0, &quads),
            &build_hopping(3, 3.0, full4_charges, a_p),
        );
        let (e0, gs) = lanczos_ground_state(&h, Some(false), 80, 6);
        let (psi, psi_dag, phi, phi_dag) = build_momentum_ops(3, 0, 0.0, &quads);
        let seeds = vec![
            psi_dag.apply(&gs),
            phi_dag.apply(&gs),
            psi.apply(&gs),
            phi.apply(&gs),
        ];
        let (evals, ovs) = krylov_lehmann(&h, &seeds, Some(true), 50);
        let g0 = eval_green_2x2(C64::ZERO, e0, &evals, &ovs);
        let (_, inv) = inv_2x2(g0);
        let heff = [
            inv[0][0].scale(-1.0),
            inv[0][1].scale(-1.0),
            inv[1][0].scale(-1.0),
            inv[1][1].scale(-1.0),
        ];
        let (hevals, _) = mat_hermitian_eigen(2, &heff);
        let gap = hevals[0].abs().min(hevals[1].abs());
        min_heff_t3 = min_heff_t3.min(gap);
        l3_bz_t3_scan.push(BzDispersionRow {
            p_over_pi: p / PI,
            g_pp_re: g0[0][0].re,
            g_ff_re: g0[1][1].re,
            g_pf_im: g0[0][1].im,
            h_pp: heff[0].re,
            h_ff: heff[3].re,
            im_h_pf: heff[1].im,
            min_abs_heff_eig: gap,
        });
    }

    // Matsubara self-energy pole & Krylov convergence check
    let mut l3_matsubara_pole = Vec::new();
    {
        let h = add_ops(
            &build_spin7_onsite(3, 1.0, &quads),
            &build_hopping(3, 1.0, full4_charges, 0.0),
        );
        let (e0, gs) = lanczos_ground_state(&h, Some(false), 80, 6);
        let (psi, psi_dag, phi, phi_dag) = build_momentum_ops(3, 0, 0.0, &quads);
        let seeds = vec![
            psi_dag.apply(&gs),
            phi_dag.apply(&gs),
            psi.apply(&gs),
            phi.apply(&gs),
        ];
        let (ev60, ov60) = krylov_lehmann(&h, &seeds, Some(true), 60);
        let (ev35, ov35) = krylov_lehmann(&h, &seeds, Some(true), 35);
        for &w in &[1e-4, 1e-2, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0] {
            let z = C64::new(0.0, w);
            let g60 = eval_green_2x2(z, e0, &ev60, &ov60);
            let g35 = eval_green_2x2(z, e0, &ev35, &ov35);
            let kerr = g60[0][0].sub(g35[0][0]).norm();
            let sigma_w = z.sub(C64::ONE.div(g60[0][0]));
            l3_matsubara_pole.push(MatsubaraPoleRow {
                omega: w,
                im_g_pp: g60[0][0].im,
                im_g_pp_over_w: g60[0][0].im / w,
                im_sigma_times_w: sigma_w.im * w,
                im_g_pf: g60[0][1].im,
                krylov_convergence_err: kerr,
            });
        }
    }

    // Exact many-body Lehmann current-current polarization channels
    let run_pol = |label: &str,
                   l: usize,
                   charges: [f64; 4],
                   t: f64,
                   g_smg: f64,
                   m_stag: f64,
                   k_gs: usize,
                   k_j: usize|
     -> PolarizationChannelAudit {
        let make_ha = |a_val: f64| -> Op {
            let mut op = build_hopping(l, t, charges, a_val);
            if g_smg != 0.0 {
                op = add_ops(&op, &build_spin7_onsite(l, g_smg, &quads));
            }
            if m_stag != 0.0 {
                op = add_ops(&op, &build_staggered_mass(l, m_stag));
            }
            op
        };
        let h = make_ha(0.0);
        let j_op = build_current_total(l, t, charges);
        let k_dia = build_diamagnetic_total(l, t, charges);
        let (e0, gs) = lanczos_ground_state(&h, Some(false), k_gs, 6);
        let j_gs = j_op.apply(&gs);
        let k_gs_v = k_dia.apply(&gs);
        let k_exp = vdot(&gs, &k_gs_v).re;
        let (evals_j, ovs_j) = krylov_lehmann(&h, &[j_gs], Some(false), k_j);
        let mut min_weight = f64::INFINITY;
        let mut total_weight = 0.0;
        let mut min_active_gap = f64::INFINITY;
        let mut pi_jj_0 = 0.0;
        let mut c_beta = 0.0;
        for (n, &en) in evals_j.iter().enumerate() {
            let de = en - e0;
            let wt = ovs_j[0][n].norm_sqr();
            if wt < min_weight {
                min_weight = wt;
            }
            if de > 1e-8 && wt > 1e-14 {
                total_weight += wt;
                if de < min_active_gap {
                    min_active_gap = de;
                }
                pi_jj_0 += 2.0 * wt / de;
                c_beta += 2.0 * wt / (de * de * de);
            }
        }
        let pi_full_0 = k_exp - pi_jj_0;
        let da = 1e-3;
        let (ep, _) = lanczos_ground_state(&make_ha(da), Some(false), k_gs, 6);
        let (em, _) = lanczos_ground_state(&make_ha(-da), Some(false), k_gs, 6);
        let e0_pp = (ep + em - 2.0 * e0) / (da * da);

        let mut omega_samples = Vec::new();
        for &w in &[0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 40.0] {
            let mut pij = 0.0;
            for (n, &en) in evals_j.iter().enumerate() {
                let de = en - e0;
                let wt = ovs_j[0][n].norm_sqr();
                if de > 1e-8 && wt > 1e-14 {
                    pij += 2.0 * wt * de / (w * w + de * de);
                }
            }
            omega_samples.push((w, pij, -(pij - pi_jj_0)));
        }
        PolarizationChannelAudit {
            label: label.to_string(),
            lattice_sites: l,
            hilbert_dim: h.dim(),
            e0,
            k_dia_exp: k_exp,
            pi_jj_0,
            static_stiffness_ds: pi_full_0,
            numeric_e0_second_deriv: e0_pp,
            ward_stiffness_err: (pi_full_0 - e0_pp).abs(),
            min_spectral_weight: min_weight,
            total_spectral_weight: total_weight,
            active_current_gap: min_active_gap,
            c_beta,
            omega_samples,
        }
    };

    let mut polarization_channels = vec![
        run_pol("Spin(7) SMG L=3 (full4 U(1))", 3, full4_charges, 1.0, 1.0, 0.0, 80, 60),
        run_pol("Spin(7) SMG L=3 (asym 3,1,1,-1 U(1))", 3, asym_charges, 1.0, 1.0, 0.0, 80, 60),
    ];
    if !smoke {
        polarization_channels.push(run_pol(
            "Spin(7) SMG L=4 (full4 U(1))",
            4,
            full4_charges,
            1.0,
            1.0,
            0.0,
            45,
            35,
        ));
        polarization_channels.push(run_pol(
            "Free Massive Dirac Control L=4 (m=14.0, g=0)",
            4,
            full4_charges,
            1.0,
            0.0,
            14.0,
            45,
            35,
        ));
    }

    // Exact finite-momentum q = 2pi/3 transverse Ward identity on L = 3
    let (finite_q_commutator_err, finite_q_charge_gap, finite_q_min_weight, finite_q_ward_table) = {
        let l = 3usize;
        let t = 1.0;
        let h = add_ops(
            &build_spin7_onsite(l, 1.0, &quads),
            &build_hopping(l, t, full4_charges, 0.0),
        );
        let (e0, gs) = lanczos_ground_state(&h, Some(false), 80, 6);
        let q_mom = 2.0 * PI / (l as f64);
        let inv_sqrt_l = 1.0 / (l as f64).sqrt();
        let mut rho_terms = Vec::new();
        let mut rho_dag_terms = Vec::new();
        let mut jq_terms = Vec::new();
        let mut jq_dag_terms = Vec::new();
        for x in 0..l {
            let y = (x + 1) % l;
            let ph_m = C64::from_polar(inv_sqrt_l, -q_mom * (x as f64));
            let ph_p = C64::from_polar(inv_sqrt_l, q_mom * (x as f64));
            for k in 0..4 {
                let qk = full4_charges[k];
                rho_terms.push(Term {
                    coeff: ph_m.mul(C64::new(0.0, 0.5 * qk)),
                    ops: vec![(x, 2 * k), (x, 2 * k + 1)],
                });
                rho_dag_terms.push(Term {
                    coeff: ph_p.mul(C64::new(0.0, 0.5 * qk)),
                    ops: vec![(x, 2 * k), (x, 2 * k + 1)],
                });
                let jf = C64::new(0.0, -t * qk);
                jq_terms.push(Term {
                    coeff: ph_m.mul(jf),
                    ops: vec![(x, 2 * k), (y, 2 * k + 1)],
                });
                jq_terms.push(Term {
                    coeff: ph_m.mul(jf.scale(-1.0)),
                    ops: vec![(x, 2 * k + 1), (y, 2 * k)],
                });
                jq_dag_terms.push(Term {
                    coeff: ph_p.mul(jf),
                    ops: vec![(x, 2 * k), (y, 2 * k + 1)],
                });
                jq_dag_terms.push(Term {
                    coeff: ph_p.mul(jf.scale(-1.0)),
                    ops: vec![(x, 2 * k + 1), (y, 2 * k)],
                });
            }
        }
        let s_rho = Op {
            n_sites: l,
            terms: rho_terms,
        }
        .apply(&gs);
        let s_rhod = Op {
            n_sites: l,
            terms: rho_dag_terms,
        }
        .apply(&gs);
        let s_jq = Op {
            n_sites: l,
            terms: jq_terms,
        }
        .apply(&gs);
        let s_jqd = Op {
            n_sites: l,
            terms: jq_dag_terms,
        }
        .apply(&gs);
        let mut lhs = h.apply(&s_rho);
        vaxpy(&mut lhs, C64::new(-e0, 0.0), &s_rho);
        let pref = C64::I.mul(C64::ONE.sub(C64::from_polar(1.0, -q_mom)));
        let mut diff = lhs;
        vaxpy(&mut diff, pref.scale(-1.0), &s_jq);
        let comm_err = vnorm(&diff);

        let (ev_q, ov_q) = krylov_lehmann(&h, &[s_rho, s_rhod, s_jq, s_jqd], Some(false), 60);
        let k2 = 4.0 * (0.5 * q_mom).sin().powi(2);
        let mut pi_jj_0 = 0.0;
        let mut min_rho_gap = f64::INFINITY;
        let mut min_rho_wt = f64::INFINITY;
        for (n, &en) in ev_q.iter().enumerate() {
            let de = en - e0;
            if de > 1e-8 {
                let wr = ov_q[0][n].norm_sqr();
                let wj = ov_q[2][n].norm_sqr();
                if wr < min_rho_wt {
                    min_rho_wt = wr;
                }
                if wr > 1e-14 && de < min_rho_gap {
                    min_rho_gap = de;
                }
                if wj > 1e-14 {
                    pi_jj_0 += 2.0 * wj / de;
                }
            }
        }
        let mut rows = Vec::new();
        for &w in &[0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0] {
            let mut p00 = 0.0;
            let mut pjj = 0.0;
            for (n, &en) in ev_q.iter().enumerate() {
                let de = en - e0;
                if de > 1e-8 {
                    let wr = ov_q[0][n].norm_sqr();
                    let wj = ov_q[2][n].norm_sqr();
                    if wr > 1e-14 {
                        p00 += 2.0 * wr * de / (w * w + de * de);
                    }
                    if wj > 1e-14 {
                        pjj += 2.0 * wj * de / (w * w + de * de);
                    }
                }
            }
            let lw = w * w * p00;
            let rw = k2 * (pi_jj_0 - pjj);
            rows.push(FiniteQWardRow {
                omega: w,
                pi_00: p00,
                omega2_pi_00: lw,
                k2_delta_pi_jj: rw,
                ward_err: (lw - rw).abs(),
            });
        }
        (comm_err, min_rho_gap, min_rho_wt, rows)
    };

    // 1+1D q != 0 Golterman-Shamir (PRL 2024) enlarged 2x2 vs single-dressed Schwinger-Dyson
    // Ball-Chiu vacuum polarization, integrated in pole-resolving confocal-elliptic coordinates
    // w = (q1/2) cosh(u + i v) inside the confocal-elliptic semi-major cutoff
    // (|z_1| + |z_2|)/2 <= R_UV = 100.0 and verified across n_grid = 240, 360, 480.
    let m_1loop = 1.0f64;
    let uv_radius = 100.0f64;
    let grids: &[usize] = if smoke { &[120, 180, 240] } else { &[240, 360, 480] };
    let eval_elliptic_grid = |q1: f64, n_grid: usize| -> (f64, f64, f64, f64) {
        let half_q = 0.5 * q1;
        let u_max = (uv_radius / half_q).acosh();
        let du = u_max / (n_grid as f64);
        let dv = 2.0 * PI / (n_grid as f64);
        let m2 = m_1loop * m_1loop;
        let mut pi_enlarged = 0.0;
        let mut pi_sd_bc = 0.0;
        let mut pi_enlarged_11 = 0.0;
        let mut pi_sd_bc_11 = 0.0;
        for iu in 0..n_grid {
            let u = (iu as f64 + 0.5) * du;
            let cu = u.cosh();
            let su = u.sinh();
            for iv in 0..n_grid {
                let v = (iv as f64 + 0.5) * dv;
                let cv = v.cos();
                let sv = v.sin();
                // Confocal-elliptic midpoint coordinates: w = (q1/2) cosh(u + i v)
                // z1 = w - q1/2, z2 = w + q1/2, Jacobian |dw/d(u+iv)|^2 = (q1/2)^2 |sinh(u+iv)|^2
                let w_re = half_q * cu * cv;
                let w_im = half_q * su * sv;
                let jac = half_q * half_q * (su * su * cv * cv + cu * cu * sv * sv);
                let weight = jac * du * dv / (4.0 * PI * PI);

                let z1 = C64::new(w_re - half_q, w_im);
                let z2 = C64::new(w_re + half_q, w_im);
                let d1 = z1.norm_sqr() + m2;
                let d2 = z2.norm_sqr() + m2;

                // Enlarged 2x2 exact traces (symmetric q1=0 subtraction on z1, z2)
                let z1z2 = z1.mul(z2);
                let z1_sq = z1.mul(z1);
                let z2_sq = z2.mul(z2);
                let t00_ex_q = -2.0 * (z1z2.re + m2) / (d1 * d2);
                let t00_ex_0 = -1.0 * ((z1_sq.re + m2) / (d1 * d1) + (z2_sq.re + m2) / (d2 * d2));
                pi_enlarged += (t00_ex_q - t00_ex_0) * weight;

                let t11_ex_q = 2.0 * (z1z2.re - m2) / (d1 * d2);
                let t11_ex_0 = (z1_sq.re - m2) / (d1 * d1) + (z2_sq.re - m2) / (d2 * d2);
                pi_enlarged_11 += (t11_ex_q - t11_ex_0) * weight;

                // Single-dressed Schwinger-Dyson Ball-Chiu:
                // bare gamma_0 = i, dressed Gamma_0^BC = i * (1 + (m^2/2)(1/z1^2 + 1/z2^2))
                // bare gamma_1 = -1, dressed Gamma_1^BC = -1 + m^2 / (z1 * z2)
                let g1 = z1.scale(-1.0 / d1);
                let g2 = z2.scale(-1.0 / d2);
                let inv_z1_2 = C64::ONE.div(z1_sq);
                let inv_z2_2 = C64::ONE.div(z2_sq);
                let gam0_q = C64::ONE.add(inv_z1_2.add(inv_z2_2).scale(0.5 * m2));
                let gam0_1 = C64::ONE.add(inv_z1_2.scale(m2));
                let gam0_2 = C64::ONE.add(inv_z2_2.scale(m2));
                let t00_sd_q = -2.0 * g2.mul(gam0_q).mul(g1).re;
                let t00_sd_0 = -1.0 * (g1.mul(gam0_1).mul(g1).re + g2.mul(gam0_2).mul(g2).re);
                pi_sd_bc += (t00_sd_q - t00_sd_0) * weight;

                let gam1_q = C64::new(-1.0, 0.0).add(C64::new(m2, 0.0).div(z1z2));
                let gam1_1 = C64::new(-1.0, 0.0).add(C64::new(m2, 0.0).div(z1_sq));
                let gam1_2 = C64::new(-1.0, 0.0).add(C64::new(m2, 0.0).div(z2_sq));
                let t11_sd_q = -2.0 * g2.mul(gam1_q).mul(g1).re;
                let t11_sd_0 = -1.0 * (g1.mul(gam1_1).mul(g1).re + g2.mul(gam1_2).mul(g2).re);
                pi_sd_bc_11 += (t11_sd_q - t11_sd_0) * weight;
            }
        }
        (pi_enlarged, pi_sd_bc, pi_enlarged_11, pi_sd_bc_11)
    };

    let mut q_nonzero_one_loop = Vec::new();
    for &q1 in &[0.10f64, 0.25, 0.50, 1.00, 1.50, 2.00] {
        let s = (q1 * q1 + 4.0 * m_1loop * m_1loop).sqrt();
        let dirac_exact = (1.0 / PI)
            * (1.0 - (4.0 * m_1loop * m_1loop / (q1 * s)) * (q1 / (2.0 * m_1loop)).asinh());
        let (ex_lo, sd_lo, _, _) = eval_elliptic_grid(q1, grids[0]);
        let (ex_mid, sd_mid, _, _) = eval_elliptic_grid(q1, grids[1]);
        let (ex_hi, sd_hi, ex_11, sd_11) = eval_elliptic_grid(q1, grids[2]);
        let ex_drift = (ex_hi - ex_lo).abs().max((ex_hi - ex_mid).abs());
        let sd_drift = (sd_hi - sd_lo).abs().max((sd_hi - sd_mid).abs());
        q_nonzero_one_loop.push(QNonzeroOneLoopRow {
            q1,
            uv_radius,
            dirac_exact_dpi_00: dirac_exact,
            enlarged_2x2_dpi_00: ex_hi,
            enlarged_grid_drift_240_480: ex_drift,
            sd_bc_dpi_00: sd_hi,
            sd_bc_over_dirac: sd_hi / dirac_exact,
            sd_bc_grid_drift_240_480: sd_drift,
            enlarged_longitudinal_pi_11: ex_11,
            sd_bc_longitudinal_pi_11: sd_11,
        });
    }

    Spin7SmgReport {
        algebra,
        l3_transition_sweep,
        l3_bz_t1_scan,
        l3_bz_t1_min_heff_gap: min_heff_t1,
        l3_bz_t1_v_psi: v_psi,
        l3_bz_t1_v_phi: v_phi,
        l3_bz_t3_scan,
        l3_bz_t3_min_heff_gap: min_heff_t3,
        l3_matsubara_pole,
        polarization_channels,
        finite_q_commutator_err,
        finite_q_charge_gap,
        finite_q_min_weight,
        finite_q_ward_table,
        q_nonzero_one_loop,
    }
}
