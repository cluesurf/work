#![forbid(unsafe_code)]
#![deny(warnings)]

use num_rational::Ratio;
use num_traits::ToPrimitive;
use serde::Serialize;

pub const M_Z: f64 = 91.1876;
pub const ALPHA_EM_INV_MZ: f64 = 127.951;
pub const SIN2_THETA_W_MZ: f64 = 0.23122;
pub const ALPHA_S_MZ: f64 = 0.1180;
pub const M_PROTON: f64 = 0.938272088;
pub const M_PI0: f64 = 0.1349768;
pub const V_UD: f64 = 0.97373;
pub const W0_LATTICE: f64 = 0.131;
pub const A_L_QCD: f64 = 1.247;
pub const HBAR_GEV_YR: f64 = 6.582119569e-25 / 3.15576e7;
pub const TAU_P_SUPER_K: f64 = 2.4e34;
pub const TAU_P_HYPER_K: f64 = 1.0e35;

pub type Rat = Ratio<i64>;

fn r(n: i64, d: i64) -> Rat {
    Rat::new(n, d)
}

fn r_f64(x: Rat) -> f64 {
    x.to_f64().expect("rational converts to f64")
}

fn r_str(x: Rat) -> String {
    if *x.denom() == 1 {
        format!("{}", x.numer())
    } else {
        format!("{}/{}", x.numer(), x.denom())
    }
}

pub fn alpha_inv_mz_with_alpha_s(alpha_s: f64) -> [f64; 3] {
    [
        (3.0 / 5.0) * ALPHA_EM_INV_MZ * (1.0 - SIN2_THETA_W_MZ),
        ALPHA_EM_INV_MZ * SIN2_THETA_W_MZ,
        1.0 / alpha_s,
    ]
}

pub fn alpha_inv_mz() -> [f64; 3] {
    alpha_inv_mz_with_alpha_s(ALPHA_S_MZ)
}

#[derive(Debug, Clone, Copy)]
pub enum GaugeFactor {
    Su(i64),
    U1(Rat),
}

#[derive(Debug, Clone, Copy)]
pub enum SuRep {
    Singlet,
    Fund,
    Afund,
    Adj,
    Sym2,
    Asym2,
}

#[derive(Debug, Clone, Copy)]
pub enum FactorRep {
    Su(SuRep),
    U1(Rat),
}

fn su_n_invariants(n: i64, rep: SuRep) -> (Rat, Rat, Rat) {
    match rep {
        SuRep::Singlet => (r(1, 1), r(0, 1), r(0, 1)),
        SuRep::Fund | SuRep::Afund => (r(n, 1), r(1, 2), r(n * n - 1, 2 * n)),
        SuRep::Adj => (r(n * n - 1, 1), r(n, 1), r(n, 1)),
        SuRep::Sym2 => (r(n * (n + 1), 2), r(n + 2, 2), r((n - 1) * (n + 2), n)),
        SuRep::Asym2 => (r(n * (n - 1), 2), r(n - 2, 2), r((n + 1) * (n - 2), n)),
    }
}

pub fn machacek_vaughn_betas(
    groups: &[GaugeFactor],
    weyl_fermions: &[(i64, Vec<FactorRep>)],
    complex_scalars: &[(i64, Vec<FactorRep>)],
    real_scalars: &[(i64, Vec<FactorRep>)],
) -> (Vec<Rat>, Vec<Vec<Rat>>) {
    let ng = groups.len();
    let c2_g: Vec<Rat> = groups
        .iter()
        .map(|g| match *g {
            GaugeFactor::Su(n) => r(n, 1),
            GaugeFactor::U1(_) => r(0, 1),
        })
        .collect();

    let mut b: Vec<Rat> = c2_g.iter().map(|&c| r(-11, 3) * c).collect();
    let mut b2: Vec<Vec<Rat>> = vec![vec![r(0, 1); ng]; ng];
    for a in 0..ng {
        b2[a][a] = r(-34, 3) * c2_g[a] * c2_g[a];
    }

    let rep_data = |reps: &[FactorRep]| -> (Vec<Rat>, Vec<Rat>, Vec<Rat>) {
        let mut dims = Vec::with_capacity(ng);
        let mut ts = Vec::with_capacity(ng);
        let mut c2s = Vec::with_capacity(ng);
        for (g, rep) in groups.iter().zip(reps.iter()) {
            match (*g, *rep) {
                (GaugeFactor::Su(n), FactorRep::Su(sr)) => {
                    let (d, t, c2) = su_n_invariants(n, sr);
                    dims.push(d);
                    ts.push(t);
                    c2s.push(c2);
                }
                (GaugeFactor::U1(scale_sq), FactorRep::U1(q)) => {
                    let q_sq = scale_sq * q * q;
                    dims.push(r(1, 1));
                    ts.push(q_sq);
                    c2s.push(q_sq);
                }
                _ => panic!("mismatched gauge factor and representation"),
            }
        }
        (dims, ts, c2s)
    };

    let prod_other = |dims: &[Rat], skip: usize| -> Rat {
        let mut p = r(1, 1);
        for (idx, &d) in dims.iter().enumerate() {
            if idx != skip {
                p *= d;
            }
        }
        p
    };

    for (mult, reps) in weyl_fermions {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2_a = m * ts[a] * prod_other(&dims, a);
            b[a] += r(2, 3) * s2_a;
            b2[a][a] += r(10, 3) * c2_g[a] * s2_a;
            for bb in 0..ng {
                b2[a][bb] += r(2, 1) * c2s[bb] * s2_a;
            }
        }
    }

    for (mult, reps) in complex_scalars {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2_a = m * ts[a] * prod_other(&dims, a);
            b[a] += r(1, 3) * s2_a;
            b2[a][a] += r(2, 3) * c2_g[a] * s2_a;
            for bb in 0..ng {
                b2[a][bb] += r(4, 1) * c2s[bb] * s2_a;
            }
        }
    }

    for (mult, reps) in real_scalars {
        let (dims, ts, c2s) = rep_data(reps);
        let m = r(*mult, 1);
        for a in 0..ng {
            let s2_a = m * ts[a] * prod_other(&dims, a);
            b[a] += r(1, 6) * s2_a;
            b2[a][a] += r(1, 3) * c2_g[a] * s2_a;
            for bb in 0..ng {
                b2[a][bb] += r(2, 1) * c2s[bb] * s2_a;
            }
        }
    }

    (b, b2)
}

pub fn sm_betas() -> (Vec<Rat>, Vec<Vec<Rat>>) {
    let groups = [GaugeFactor::U1(r(3, 5)), GaugeFactor::Su(2), GaugeFactor::Su(3)];
    let fermions = vec![
        (3, vec![FactorRep::U1(r(1, 6)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)]),
        (3, vec![FactorRep::U1(r(-2, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(1, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 2)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
    ];
    let scalars = vec![(
        1,
        vec![FactorRep::U1(r(1, 2)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)],
    )];
    machacek_vaughn_betas(&groups, &fermions, &scalars, &[])
}

#[derive(Debug, Clone)]
pub struct ChainSpec {
    pub key: String,
    pub label: String,
    pub groups: Vec<GaugeFactor>,
    pub b: Vec<Rat>,
    pub b2: Vec<Vec<Rat>>,
    pub c_match: [Vec<Rat>; 3],
    pub c2_diff_matching: [Rat; 3],
    pub has_intermediate_monopole: bool,
    pub d_parity: bool,
    pub pdecay_factor: f64,
}

pub fn build_chains() -> Vec<ChainSpec> {
    let mut chains = Vec::new();

    // Pati-Salam G_422
    let g422_groups = vec![GaugeFactor::Su(4), GaugeFactor::Su(2), GaugeFactor::Su(2)];
    let g422_fermions = vec![
        (3, vec![FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::Su(SuRep::Afund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund)]),
    ];
    let c422 = [
        vec![r(2, 5), r(0, 1), r(3, 5)],
        vec![r(0, 1), r(1, 1), r(0, 1)],
        vec![r(1, 1), r(0, 1), r(0, 1)],
    ];
    let c2_422 = [r(14, 5), r(0, 1), r(1, 1)];

    let (b, b2) = machacek_vaughn_betas(
        &g422_groups,
        &g422_fermions,
        &[(1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj)])],
        &[(1, vec![FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)])],
    );
    chains.push(ChainSpec {
        key: "G_422_126_real10".to_string(),
        label: "Pati-Salam G_422 (no D, real 10_H + Delta_R)".to_string(),
        groups: g422_groups.clone(),
        b,
        b2,
        c_match: c422.clone(),
        c2_diff_matching: c2_422,
        has_intermediate_monopole: true,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g422_groups,
        &g422_fermions,
        &[
            (1, vec![FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)]),
            (1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj)]),
        ],
        &[],
    );
    chains.push(ChainSpec {
        key: "G_422_126_cplx10".to_string(),
        label: "Pati-Salam G_422 (no D, cplx 10_H + Delta_R)".to_string(),
        groups: g422_groups.clone(),
        b,
        b2,
        c_match: c422.clone(),
        c2_diff_matching: c2_422,
        has_intermediate_monopole: true,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g422_groups,
        &g422_fermions,
        &[(1, vec![FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund)])],
        &[(1, vec![FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)])],
    );
    chains.push(ChainSpec {
        key: "G_422_16_real10".to_string(),
        label: "Pati-Salam G_422 (no D, real 10_H + chi_R(16_H))".to_string(),
        groups: g422_groups.clone(),
        b,
        b2,
        c_match: c422.clone(),
        c2_diff_matching: c2_422,
        has_intermediate_monopole: true,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g422_groups,
        &g422_fermions,
        &[
            (1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
            (1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj)]),
        ],
        &[(1, vec![FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)])],
    );
    chains.push(ChainSpec {
        key: "G_422D_126_real10".to_string(),
        label: "Pati-Salam G_422D (with D, real 10_H + Delta_L + Delta_R)".to_string(),
        groups: g422_groups.clone(),
        b,
        b2,
        c_match: c422.clone(),
        c2_diff_matching: c2_422,
        has_intermediate_monopole: true,
        d_parity: true,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g422_groups,
        &g422_fermions,
        &[
            (1, vec![FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)]),
            (1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
            (1, vec![FactorRep::Su(SuRep::Sym2), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj)]),
        ],
        &[],
    );
    chains.push(ChainSpec {
        key: "G_422D_126_cplx10".to_string(),
        label: "Pati-Salam G_422D (with D, cplx 10_H + Delta_L + Delta_R)".to_string(),
        groups: g422_groups,
        b,
        b2,
        c_match: c422,
        c2_diff_matching: c2_422,
        has_intermediate_monopole: true,
        d_parity: true,
        pdecay_factor: 8.0,
    });

    // Left-Right G_3221
    let g3221_groups = vec![
        GaugeFactor::U1(r(3, 8)),
        GaugeFactor::Su(2),
        GaugeFactor::Su(2),
        GaugeFactor::Su(3),
    ];
    let g3221_fermions = vec![
        (3, vec![FactorRep::U1(r(1, 3)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund)]),
        (3, vec![FactorRep::U1(r(-1, 3)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
    ];
    let c3221 = [
        vec![r(2, 5), r(0, 1), r(3, 5), r(0, 1)],
        vec![r(0, 1), r(1, 1), r(0, 1), r(0, 1)],
        vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)],
    ];
    let c2_3221 = [r(6, 5), r(0, 1), r(0, 1)];

    let (b, b2) = machacek_vaughn_betas(
        &g3221_groups,
        &g3221_fermions,
        &[(1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)])],
        &[(1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)])],
    );
    chains.push(ChainSpec {
        key: "G_3221_126_real10".to_string(),
        label: "Left-Right G_3221 (no D, real 10_H + Delta_R)".to_string(),
        groups: g3221_groups.clone(),
        b,
        b2,
        c_match: c3221.clone(),
        c2_diff_matching: c2_3221,
        has_intermediate_monopole: true,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g3221_groups,
        &g3221_fermions,
        &[
            (1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
            (1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
        ],
        &[],
    );
    chains.push(ChainSpec {
        key: "G_3221_126_cplx10".to_string(),
        label: "Left-Right G_3221 (no D, cplx 10_H + Delta_R)".to_string(),
        groups: g3221_groups.clone(),
        b,
        b2,
        c_match: c3221.clone(),
        c2_diff_matching: c2_3221,
        has_intermediate_monopole: true,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    let (b, b2) = machacek_vaughn_betas(
        &g3221_groups,
        &g3221_fermions,
        &[
            (1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
            (1, vec![FactorRep::U1(r(2, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Adj), FactorRep::Su(SuRep::Singlet)]),
        ],
        &[(1, vec![FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)])],
    );
    chains.push(ChainSpec {
        key: "G_3221D_126_real10".to_string(),
        label: "Left-Right G_3221D (with D, real 10_H + Delta_L + Delta_R)".to_string(),
        groups: g3221_groups,
        b,
        b2,
        c_match: c3221,
        c2_diff_matching: c2_3221,
        has_intermediate_monopole: true,
        d_parity: true,
        pdecay_factor: 8.0,
    });

    // Abelian G_3211
    let g3211_groups = vec![
        GaugeFactor::U1(r(3, 8)),
        GaugeFactor::U1(r(1, 1)),
        GaugeFactor::Su(2),
        GaugeFactor::Su(3),
    ];
    let g3211_fermions = vec![
        (3, vec![FactorRep::U1(r(1, 3)), FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Fund)]),
        (3, vec![FactorRep::U1(r(-1, 3)), FactorRep::U1(r(1, 2)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 3)), FactorRep::U1(r(-1, 2)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(-1, 1)), FactorRep::U1(r(0, 1)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::U1(r(1, 2)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::U1(r(-1, 2)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
    ];
    let (b, b2) = machacek_vaughn_betas(
        &g3211_groups,
        &g3211_fermions,
        &[
            (1, vec![FactorRep::U1(r(0, 1)), FactorRep::U1(r(1, 2)), FactorRep::Su(SuRep::Fund), FactorRep::Su(SuRep::Singlet)]),
            (1, vec![FactorRep::U1(r(-2, 1)), FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Singlet), FactorRep::Su(SuRep::Singlet)]),
        ],
        &[],
    );
    chains.push(ChainSpec {
        key: "G_3211_126".to_string(),
        label: "Abelian G_3211 (H + Delta_R^0)".to_string(),
        groups: g3211_groups,
        b,
        b2,
        c_match: [
            vec![r(2, 5), r(3, 5), r(0, 1), r(0, 1)],
            vec![r(0, 1), r(0, 1), r(1, 1), r(0, 1)],
            vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)],
        ],
        c2_diff_matching: [r(0, 1), r(0, 1), r(0, 1)],
        has_intermediate_monopole: false,
        d_parity: false,
        pdecay_factor: 8.0,
    });

    // Flipped SU(5) x U(1)_X
    let fsu5_groups = vec![GaugeFactor::U1(r(1, 40)), GaugeFactor::Su(5)];
    let fsu5_fermions = vec![
        (3, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Asym2)]),
        (3, vec![FactorRep::U1(r(-3, 1)), FactorRep::Su(SuRep::Afund)]),
        (3, vec![FactorRep::U1(r(5, 1)), FactorRep::Su(SuRep::Singlet)]),
    ];
    let (b, b2) = machacek_vaughn_betas(
        &fsu5_groups,
        &fsu5_fermions,
        &[
            (1, vec![FactorRep::U1(r(-2, 1)), FactorRep::Su(SuRep::Fund)]),
            (1, vec![FactorRep::U1(r(1, 1)), FactorRep::Su(SuRep::Asym2)]),
        ],
        &[],
    );
    chains.push(ChainSpec {
        key: "Flipped_SU5".to_string(),
        label: "Flipped SU(5) x U(1)_X (5_H + 10_H)".to_string(),
        groups: fsu5_groups,
        b,
        b2,
        c_match: [
            vec![r(24, 25), r(1, 25)],
            vec![r(0, 1), r(1, 1)],
            vec![r(0, 1), r(1, 1)],
        ],
        c2_diff_matching: [r(1, 5), r(3, 1), r(2, 1)],
        has_intermediate_monopole: false,
        d_parity: false,
        pdecay_factor: 2.0,
    });

    chains
}

pub fn projected_1loop_b(chain: &ChainSpec) -> [Rat; 3] {
    let mut out = [r(0, 1); 3];
    for (i, slot) in out.iter_mut().enumerate() {
        let mut s = r(0, 1);
        for (a, &ba) in chain.b.iter().enumerate() {
            s += chain.c_match[i][a] * ba;
        }
        *slot = s;
    }
    out
}

fn rk4_integrate<F>(deriv: F, y0: &[f64], t0: f64, t1: f64, steps: usize) -> Vec<f64>
where
    F: Fn(f64, &[f64]) -> Vec<f64>,
{
    let n = y0.len();
    let h = (t1 - t0) / (steps as f64);
    let mut y = y0.to_vec();
    let mut t = t0;
    let mut tmp = vec![0.0; n];
    for _ in 0..steps {
        let k1 = deriv(t, &y);
        for i in 0..n {
            tmp[i] = y[i] + 0.5 * h * k1[i];
        }
        let k2 = deriv(t + 0.5 * h, &tmp);
        for i in 0..n {
            tmp[i] = y[i] + 0.5 * h * k2[i];
        }
        let k3 = deriv(t + 0.5 * h, &tmp);
        for i in 0..n {
            tmp[i] = y[i] + h * k3[i];
        }
        let k4 = deriv(t + h, &tmp);
        for i in 0..n {
            y[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        t += h;
    }
    y
}

fn sm_2loop_deriv(b_sm_f: &[f64; 3], big_b_sm_f: &[[f64; 3]; 3], _t: f64, y: &[f64]) -> Vec<f64> {
    let alphas = [1.0 / y[0], 1.0 / y[1], 1.0 / y[2]];
    let yt = y[3];
    let c_yt = [17.0 / 10.0, 3.0 / 2.0, 2.0];
    let pi = std::f64::consts::PI;
    let mut out = vec![0.0; 4];
    for i in 0..3 {
        let mut val = -b_sm_f[i] / (2.0 * pi);
        for j in 0..3 {
            val -= big_b_sm_f[i][j] / (8.0 * pi * pi) * alphas[j];
        }
        val += c_yt[i] * (yt * yt) / (32.0 * pi * pi * pi);
        out[i] = val;
    }
    let g1_sq = 4.0 * pi * alphas[0];
    let g2_sq = 4.0 * pi * alphas[1];
    let g3_sq = 4.0 * pi * alphas[2];
    out[3] = (yt / (16.0 * pi * pi))
        * (4.5 * yt * yt - (17.0 / 20.0) * g1_sq - (9.0 / 4.0) * g2_sq - 8.0 * g3_sq);
    out
}

fn solve_3x3(a: &[[f64; 3]; 3], b: &[f64; 3]) -> [f64; 3] {
    let mut m = [[0.0; 4]; 3];
    for r_idx in 0..3 {
        for c_idx in 0..3 {
            m[r_idx][c_idx] = a[r_idx][c_idx];
        }
        m[r_idx][3] = b[r_idx];
    }
    for col in 0..3 {
        let mut piv = col;
        for row in (col + 1)..3 {
            if m[row][col].abs() > m[piv][col].abs() {
                piv = row;
            }
        }
        m.swap(col, piv);
        for row in (col + 1)..3 {
            let fac = m[row][col] / m[col][col];
            let piv_row = m[col];
            for (cell, &p_val) in m[row].iter_mut().zip(piv_row.iter()).skip(col) {
                *cell -= fac * p_val;
            }
        }
    }
    let mut x = [0.0; 3];
    for row in (0..3).rev() {
        let mut s = m[row][3];
        for c_idx in (row + 1)..3 {
            s -= m[row][c_idx] * x[c_idx];
        }
        x[row] = s / m[row][row];
    }
    x
}

#[derive(Debug, Clone, Serialize)]
pub struct SingleStepAudit {
    pub b_sm_exact: String,
    pub b_sm_float: f64,
    pub r_exp_mz: f64,
    pub r_minus_b: f64,
    pub log10_m12: f64,
    pub log10_m13: f64,
    pub log10_m23: f64,
    pub alpha12_inv: f64,
    pub delta3_at_m12: f64,
    pub minimal_su5_tau_p_yr: f64,
    pub super_k_exclusion_ratio: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PureSmUvSpreadRow {
    pub log10_mu_gev: f64,
    pub alpha1_inv: f64,
    pub alpha2_inv: f64,
    pub alpha3_inv: f64,
    pub spread: f64,
    pub relative_spread_percent: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChainAuditRow {
    pub key: String,
    pub label: String,
    pub det_exact: String,
    pub det_positive: bool,
    pub b_tilde_exact: [String; 3],
    pub one_loop_log10_mi: f64,
    pub one_loop_log10_mu: f64,
    pub one_loop_alpha_u_inv: f64,
    pub two_loop_ms_log10_mi: Option<f64>,
    pub two_loop_ms_log10_mu: Option<f64>,
    pub two_loop_ms_alpha_u_inv: Option<f64>,
    pub two_loop_dr_log10_mu: Option<f64>,
    pub two_loop_dr_tau_p_yr: Option<f64>,
    pub a_sl: Option<f64>,
    pub a_sr: Option<f64>,
    pub tau_p_yr: Option<f64>,
    pub max_residual: Option<f64>,
    pub physical_hierarchy: bool,
    pub survives_super_k: bool,
    pub has_intermediate_monopole: bool,
    pub d_parity: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct AlphaSSensitivityRow {
    pub key: String,
    pub alpha_s_mz: f64,
    pub log10_mi: f64,
    pub log10_mu: f64,
    pub tau_p_yr: f64,
    pub survives_super_k: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Spin10RgeAudit {
    pub sm_b_exact: [String; 3],
    pub sm_big_b_verified: bool,
    pub single_step: SingleStepAudit,
    pub pure_sm_uv_spread: Vec<PureSmUvSpreadRow>,
    pub chains: Vec<ChainAuditRow>,
    pub alpha_s_sensitivity: Vec<AlphaSSensitivityRow>,
}

fn solve_two_loop_for_alpha_s(
    chain: &ChainSpec,
    b_sm: &[Rat],
    big_b_sm: &[Vec<Rat>],
    alpha_inv_mz_val: [f64; 3],
    include_matching: bool,
) -> Option<(f64, f64, f64, f64, f64, f64, f64)> {
    let bt = projected_1loop_b(chain);
    let a11 = b_sm[0] - b_sm[1];
    let a12 = bt[0] - bt[1];
    let a21 = b_sm[1] - b_sm[2];
    let a22 = bt[1] - bt[2];
    let det = a11 * a22 - a12 * a21;
    if det == r(0, 1) {
        return None;
    }
    let pi = std::f64::consts::PI;
    let rhs1 = 2.0 * pi * (alpha_inv_mz_val[0] - alpha_inv_mz_val[1]);
    let rhs2 = 2.0 * pi * (alpha_inv_mz_val[1] - alpha_inv_mz_val[2]);
    let t_i_1l = (r_f64(a22) * rhs1 - r_f64(a12) * rhs2) / r_f64(det);
    let dt_1l = (-r_f64(a21) * rhs1 + r_f64(a11) * rhs2) / r_f64(det);
    let t_u_1l = t_i_1l + dt_1l;
    let a_u_1l = alpha_inv_mz_val[0]
        - r_f64(b_sm[0]) / (2.0 * pi) * t_i_1l
        - r_f64(bt[0]) / (2.0 * pi) * dt_1l;

    // For G_3211 where 1-loop t_I ~ 200 (unphysical M_I ~ 10^89 GeV > M_U), 2-loop diverges cleanly.
    if t_i_1l > 60.0 || t_u_1l < 5.0 {
        return None;
    }

    let b_sm_f = [r_f64(b_sm[0]), r_f64(b_sm[1]), r_f64(b_sm[2])];
    let mut big_b_sm_f = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            big_b_sm_f[i][j] = r_f64(big_b_sm[i][j]);
        }
    }
    let ng = chain.groups.len();
    let b_int: Vec<f64> = chain.b.iter().map(|&x| r_f64(x)).collect();
    let big_b_int: Vec<Vec<f64>> = chain
        .b2
        .iter()
        .map(|row| row.iter().map(|&x| r_f64(x)).collect())
        .collect();
    let c2_int: Vec<f64> = chain
        .groups
        .iter()
        .map(|g| match *g {
            GaugeFactor::Su(n) => n as f64,
            GaugeFactor::U1(_) => 0.0,
        })
        .collect();

    let shoot_down = |t_i: f64, t_u: f64, a_u_inv: f64| -> ([f64; 3], [f64; 3]) {
        let a_int_mu: Vec<f64> = (0..ng)
            .map(|a| {
                if include_matching {
                    a_u_inv - (8.0 - c2_int[a]) / (12.0 * pi)
                } else {
                    a_u_inv
                }
            })
            .collect();
        let a_int_mi = rk4_integrate(
            |_t, y| {
                let alphas: Vec<f64> = y.iter().map(|&v| 1.0 / v).collect();
                let mut out = vec![0.0; ng];
                for a in 0..ng {
                    let mut val = -b_int[a] / (2.0 * pi);
                    for bb in 0..ng {
                        val -= big_b_int[a][bb] / (8.0 * pi * pi) * alphas[bb];
                    }
                    out[a] = val;
                }
                out
            },
            &a_int_mu,
            t_u,
            t_i,
            300,
        );
        let mut a_sm_mi = [0.0; 3];
        for (i, slot) in a_sm_mi.iter_mut().enumerate() {
            let mut val = 0.0;
            for (a, &a_val) in a_int_mi.iter().enumerate() {
                val += r_f64(chain.c_match[i][a]) * a_val;
            }
            if include_matching {
                val -= r_f64(chain.c2_diff_matching[i]) / (12.0 * pi);
            }
            *slot = val;
        }
        let fwd_init = [
            alpha_inv_mz_val[0],
            alpha_inv_mz_val[1],
            alpha_inv_mz_val[2],
            0.995,
        ];
        let y_fwd = rk4_integrate(
            |t, y| sm_2loop_deriv(&b_sm_f, &big_b_sm_f, t, y),
            &fwd_init,
            0.0,
            t_i,
            200,
        );
        let yt_mi = y_fwd[3];
        let bwd_init = [a_sm_mi[0], a_sm_mi[1], a_sm_mi[2], yt_mi];
        let y_mz = rk4_integrate(
            |t, y| sm_2loop_deriv(&b_sm_f, &big_b_sm_f, t, y),
            &bwd_init,
            t_i,
            0.0,
            300,
        );
        let res = [
            y_mz[0] - alpha_inv_mz_val[0],
            y_mz[1] - alpha_inv_mz_val[1],
            y_mz[2] - alpha_inv_mz_val[2],
        ];
        (res, a_sm_mi)
    };

    let mut x = [t_i_1l, t_u_1l, a_u_1l];
    for _ in 0..25 {
        let (f0, _) = shoot_down(x[0], x[1], x[2]);
        let err = f0[0].abs().max(f0[1].abs()).max(f0[2].abs());
        if !err.is_finite() {
            return None;
        }
        if err < 1e-11 {
            break;
        }
        let mut jac = [[0.0; 3]; 3];
        let eps = 1e-5;
        for k in 0..3 {
            let mut xp = x;
            xp[k] += eps;
            let (fp, _) = shoot_down(xp[0], xp[1], xp[2]);
            for i in 0..3 {
                jac[i][k] = (fp[i] - f0[i]) / eps;
            }
        }
        let rhs = [-f0[0], -f0[1], -f0[2]];
        let dx = solve_3x3(&jac, &rhs);
        let max_d = dx[0].abs().max(dx[1].abs()).max(dx[2].abs());
        let scale = if max_d > 5.0 { 5.0 / max_d } else { 1.0 };
        for k in 0..3 {
            x[k] += scale * dx[k];
        }
    }

    let (f_final, a_sm_mi) = shoot_down(x[0], x[1], x[2]);
    let max_res = f_final[0].abs().max(f_final[1].abs()).max(f_final[2].abs());
    if !max_res.is_finite() {
        return None;
    }

    let t_i = x[0];
    let t_u = x[1];
    let a_u_inv = x[2];
    let log10_mi = M_Z.log10() + t_i / 10.0_f64.ln();
    let log10_mu = M_Z.log10() + t_u / 10.0_f64.ln();
    let m_u = M_Z * t_u.exp();

    let gamma_l = [23.0 / 20.0, 9.0 / 4.0, 2.0];
    let gamma_r = [11.0 / 20.0, 9.0 / 4.0, 2.0];
    let mut a_sl = 1.0;
    let mut a_sr = 1.0;
    for i in 0..3 {
        let ratio = a_sm_mi[i] / alpha_inv_mz_val[i];
        a_sl *= ratio.powf(-gamma_l[i] / b_sm_f[i]);
        a_sr *= ratio.powf(-gamma_r[i] / b_sm_f[i]);
    }
    for i in 0..3 {
        let bti = r_f64(bt[i]);
        if bti.abs() > 1e-6 {
            let ratio2 = a_u_inv / a_sm_mi[i];
            if ratio2 > 0.0 {
                a_sl *= ratio2.powf(-gamma_l[i] / bti);
                a_sr *= ratio2.powf(-gamma_r[i] / bti);
            }
        }
    }

    let alpha_u = 1.0 / a_u_inv;
    let kin = (M_PROTON / (32.0 * pi)) * (1.0 - (M_PI0 / M_PROTON).powi(2)).powi(2);
    let amp_sq = ((2.0 * pi * alpha_u) / (m_u * m_u)).powi(2);
    let had = (A_L_QCD * W0_LATTICE).powi(2);
    let ang = if (chain.pdecay_factor - 8.0).abs() < 1e-9 {
        (a_sr * a_sr + a_sl * a_sl) * (1.0 + V_UD * V_UD).powi(2)
    } else if (chain.pdecay_factor - 2.0).abs() < 1e-9 {
        (a_sl * a_sl) * V_UD.powi(4)
    } else {
        (a_sr * a_sr) * (1.0 + V_UD * V_UD).powi(2) + (a_sl * a_sl)
    };
    let gamma_p = kin * amp_sq * had * ang;
    let tau_p_yr = HBAR_GEV_YR / gamma_p;

    Some((log10_mi, log10_mu, a_u_inv, a_sl, a_sr, tau_p_yr, max_res))
}

pub fn run_spin10_rge_audit() -> Spin10RgeAudit {
    let (b_sm, big_b_sm) = sm_betas();
    assert_eq!(b_sm, vec![r(41, 10), r(-19, 6), r(-7, 1)]);
    let expected_big_b = vec![
        vec![r(199, 50), r(27, 10), r(44, 5)],
        vec![r(9, 10), r(35, 6), r(12, 1)],
        vec![r(11, 10), r(9, 2), r(-26, 1)],
    ];
    let sm_big_b_verified = big_b_sm == expected_big_b;
    assert!(sm_big_b_verified);

    let pi = std::f64::consts::PI;
    let a_mz = alpha_inv_mz();
    let b_sm_ratio = (b_sm[1] - b_sm[2]) / (b_sm[0] - b_sm[1]);
    let b_sm_float = r_f64(b_sm_ratio);
    let r_exp = (a_mz[1] - a_mz[2]) / (a_mz[0] - a_mz[1]);
    let t12 = 2.0 * pi * (a_mz[0] - a_mz[1]) / r_f64(b_sm[0] - b_sm[1]);
    let m12 = M_Z * t12.exp();
    let a12 = a_mz[0] - r_f64(b_sm[0]) / (2.0 * pi) * t12;
    let a3_at_12 = a_mz[2] - r_f64(b_sm[2]) / (2.0 * pi) * t12;
    let delta3 = a3_at_12 - a12;
    let t13 = 2.0 * pi * (a_mz[0] - a_mz[2]) / r_f64(b_sm[0] - b_sm[2]);
    let t23 = 2.0 * pi * (a_mz[1] - a_mz[2]) / r_f64(b_sm[1] - b_sm[2]);
    let m13 = M_Z * t13.exp();
    let m23 = M_Z * t23.exp();

    let alpha_12 = 1.0 / a12;
    let kin = (M_PROTON / (32.0 * pi)) * (1.0 - (M_PI0 / M_PROTON).powi(2)).powi(2);
    let amp_sq = ((2.0 * pi * alpha_12) / (m12 * m12)).powi(2);
    let had = (A_L_QCD * W0_LATTICE).powi(2);
    let gamma_su5 = kin * amp_sq * had * (4.0 * ((1.0 + V_UD * V_UD).powi(2) + 1.0));
    let tau_su5 = HBAR_GEV_YR / gamma_su5;

    let single_step = SingleStepAudit {
        b_sm_exact: r_str(b_sm_ratio),
        b_sm_float,
        r_exp_mz: r_exp,
        r_minus_b: r_exp - b_sm_float,
        log10_m12: m12.log10(),
        log10_m13: m13.log10(),
        log10_m23: m23.log10(),
        alpha12_inv: a12,
        delta3_at_m12: delta3,
        minimal_su5_tau_p_yr: tau_su5,
        super_k_exclusion_ratio: TAU_P_SUPER_K / tau_su5,
    };

    // Pure 2-loop SM UV spread check
    let b_sm_f = [r_f64(b_sm[0]), r_f64(b_sm[1]), r_f64(b_sm[2])];
    let mut big_b_sm_f = [[0.0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            big_b_sm_f[i][j] = r_f64(big_b_sm[i][j]);
        }
    }
    let mut pure_sm_uv_spread = Vec::new();
    for log_mu in [13.0, 14.0, 15.0, 16.0, 17.0] {
        let t = (log_mu - M_Z.log10()) * 10.0_f64.ln();
        let y = rk4_integrate(
            |tt, yy| sm_2loop_deriv(&b_sm_f, &big_b_sm_f, tt, yy),
            &[a_mz[0], a_mz[1], a_mz[2], 0.995],
            0.0,
            t,
            500,
        );
        let a1 = y[0];
        let a2 = y[1];
        let a3 = y[2];
        let spread = a1.max(a2).max(a3) - a1.min(a2).min(a3);
        let avg = (a1 + a2 + a3) / 3.0;
        pure_sm_uv_spread.push(PureSmUvSpreadRow {
            log10_mu_gev: log_mu,
            alpha1_inv: a1,
            alpha2_inv: a2,
            alpha3_inv: a3,
            spread,
            relative_spread_percent: 100.0 * spread / avg,
        });
    }

    let specs = build_chains();
    let mut chains = Vec::new();
    for ch in &specs {
        let bt = projected_1loop_b(ch);
        let a11 = b_sm[0] - b_sm[1];
        let a12 = bt[0] - bt[1];
        let a21 = b_sm[1] - b_sm[2];
        let a22 = bt[1] - bt[2];
        let det = a11 * a22 - a12 * a21;
        let rhs1 = 2.0 * pi * (a_mz[0] - a_mz[1]);
        let rhs2 = 2.0 * pi * (a_mz[1] - a_mz[2]);
        let t_i = (r_f64(a22) * rhs1 - r_f64(a12) * rhs2) / r_f64(det);
        let dt = (-r_f64(a21) * rhs1 + r_f64(a11) * rhs2) / r_f64(det);
        let t_u = t_i + dt;
        let a_u_1l = a_mz[0]
            - r_f64(b_sm[0]) / (2.0 * pi) * t_i
            - r_f64(bt[0]) / (2.0 * pi) * dt;
        let log10_mi_1l = M_Z.log10() + t_i / 10.0_f64.ln();
        let log10_mu_1l = M_Z.log10() + t_u / 10.0_f64.ln();

        let ms = solve_two_loop_for_alpha_s(ch, &b_sm, &big_b_sm, a_mz, true);
        let dr = solve_two_loop_for_alpha_s(ch, &b_sm, &big_b_sm, a_mz, false);

        let (ms_mi, ms_mu, ms_au, a_sl, a_sr, tau_p, max_res, phys, sk) = match ms {
            Some((mi, mu, au, asl, asr, tp, res)) => {
                let p = mi > 2.0 && mu > mi && mu < 19.08;
                (
                    Some(mi),
                    Some(mu),
                    Some(au),
                    Some(asl),
                    Some(asr),
                    Some(tp),
                    Some(res),
                    p,
                    p && tp > TAU_P_SUPER_K,
                )
            }
            None => (None, None, None, None, None, None, None, false, false),
        };
        let (dr_mu, dr_tp) = match dr {
            Some((_, mu, _, _, _, tp, _)) => (Some(mu), Some(tp)),
            None => (None, None),
        };

        chains.push(ChainAuditRow {
            key: ch.key.clone(),
            label: ch.label.clone(),
            det_exact: r_str(det),
            det_positive: det > r(0, 1),
            b_tilde_exact: [r_str(bt[0]), r_str(bt[1]), r_str(bt[2])],
            one_loop_log10_mi: log10_mi_1l,
            one_loop_log10_mu: log10_mu_1l,
            one_loop_alpha_u_inv: a_u_1l,
            two_loop_ms_log10_mi: ms_mi,
            two_loop_ms_log10_mu: ms_mu,
            two_loop_ms_alpha_u_inv: ms_au,
            two_loop_dr_log10_mu: dr_mu,
            two_loop_dr_tau_p_yr: dr_tp,
            a_sl,
            a_sr,
            tau_p_yr: tau_p,
            max_residual: max_res,
            physical_hierarchy: phys,
            survives_super_k: sk,
            has_intermediate_monopole: ch.has_intermediate_monopole,
            d_parity: ch.d_parity,
        });
    }

    // PDG alpha_s +/- 0.0009 sensitivity on surviving chains and borderline G_3221D
    let mut alpha_s_sensitivity = Vec::new();
    for key in [
        "G_422_126_real10",
        "G_422_126_cplx10",
        "G_3221_126_real10",
        "G_3221_126_cplx10",
        "G_3221D_126_real10",
    ] {
        let ch = specs.iter().find(|c| c.key == key).expect("chain exists");
        for als in [0.1171, 0.1180, 0.1189] {
            let a_in = alpha_inv_mz_with_alpha_s(als);
            let (mi, mu, _, _, _, tp, _) =
                solve_two_loop_for_alpha_s(ch, &b_sm, &big_b_sm, a_in, true)
                    .expect("converged sensitivity solution");
            alpha_s_sensitivity.push(AlphaSSensitivityRow {
                key: key.to_string(),
                alpha_s_mz: als,
                log10_mi: mi,
                log10_mu: mu,
                tau_p_yr: tp,
                survives_super_k: tp > TAU_P_SUPER_K,
            });
        }
    }

    Spin10RgeAudit {
        sm_b_exact: [r_str(b_sm[0]), r_str(b_sm[1]), r_str(b_sm[2])],
        sm_big_b_verified,
        single_step,
        pure_sm_uv_spread,
        chains,
        alpha_s_sensitivity,
    }
}
