//! Exact multi-site 3D mirror-wall cluster diagonalization (bond norm `||T_e|| = 8`, 2nd-order
//! Schrieffer-Wolff `-2/7` and `-17/112`, `dim = 65,536` `2x2` plaquette and `K_4` tetrahedron
//! Lanczos), exact quartic cross-wall tunneling (`3/28 eps^4/g^3`) versus gap-matched bilinear
//! mirror control (`2/7 eps^2`), and 4-slice 5D interacting SSH domain-wall verification.

use serde::Serialize;

use crate::linalg::{hermitian_eig_fast, lanczos_lowest, C64};
use crate::spin7_cayley::{
    apply_majorana_product, build_majorana_operator_dense, cayley_hamming_quads,
};

struct MultiSiteSpin7 {
    n_sites: usize,
    quads: Vec<([usize; 4], f64)>,
    bonds: Vec<(usize, usize, f64)>,
    g: f64,
    t: f64,
}

impl MultiSiteSpin7 {
    fn dim(&self) -> usize {
        1usize << (4 * self.n_sites)
    }

    fn apply(&self, v: &[C64], out: &mut [C64]) {
        let dim = self.dim();
        for st in 0..dim {
            let vs = v[st];
            if vs.norm_sqr() == 0.0 {
                continue;
            }
            for x in 0..self.n_sites {
                let off = 8 * x;
                for &(quad, sgn) in &self.quads {
                    let ops = [off + quad[0], off + quad[1], off + quad[2], off + quad[3]];
                    let (ns, c) = apply_majorana_product(&ops, st);
                    out[ns] = out[ns].add(vs.mul(c).scale(-self.g * sgn));
                }
            }
            if self.t != 0.0 {
                for &(x, y, eta) in &self.bonds {
                    let ox = 8 * x;
                    let oy = 8 * y;
                    let fac = C64::new(0.0, self.t * eta);
                    for a in 0..8 {
                        let (ns, c) = apply_majorana_product(&[ox + a, oy + a], st);
                        out[ns] = out[ns].add(vs.mul(c).mul(fac));
                    }
                }
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct TwoSiteSchriefferWolffRow {
    pub hopping_ratio_t_over_g: f64,
    pub ground_energy: f64,
    pub ground_shift_over_t_sq: f64,
    pub gap_delta1: f64,
    pub gap_shift_over_t_sq: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ClusterSweepRow {
    pub cluster_name: String,
    pub coordination_z: usize,
    pub hilbert_dimension: usize,
    pub hopping_ratio_t_over_g: f64,
    pub ground_energy: f64,
    pub sw2_ground_energy: f64,
    pub gap_delta1: f64,
    pub gap_delta2: f64,
    pub max_onsite_bilinear: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct QuarticTunnelingRow {
    pub coupling_epsilon: f64,
    pub spin7_ground_residual_e4: f64,
    pub spin7_residual_over_eps4: f64,
    pub spin7_delta1: f64,
    pub spin7_delta1_over_eps4: f64,
    pub spin7_delta2: f64,
    pub spin7_delta2_over_eps4: f64,
    pub spin7_degeneracies: [usize; 3],
    pub spin7_mirror_gap: f64,
    pub bilinear_delta1: f64,
    pub bilinear_delta1_over_eps2: f64,
    pub bilinear_mirror_gap: f64,
    pub protection_ratio_bilinear_over_spin7: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SshFiveDimRow {
    pub weak_bond_w: f64,
    pub ground_energy: f64,
    pub physical_gap_delta1: f64,
    pub physical_manifold_width: f64,
    pub bulk_or_mirror_gap: f64,
    pub delta1_over_w2: f64,
    pub delta1_over_w8: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct MirrorClusterTunnelingReport {
    pub bond_hopping_min_eig: f64,
    pub bond_hopping_max_eig: f64,
    pub exact_sw2_ground_coeff: f64,
    pub exact_sw2_gap_coeff: f64,
    /// First-order 3D cubic band-closing scale `14 / (2 z) = 7/3`.
    pub cubic_3d_first_order_closing_t_over_g: f64,
    /// Single-site local-star Weyl norm-dominance scale `2 z t ||T_e|| < 14 g` (`7/48` for `z = 6`).
    /// Does not prove a uniform `L = infinity` gap at `7/48` (polymer expansions tighten the bound).
    pub cubic_3d_single_site_weyl_norm_dominance_t_over_g: f64,
    /// Reciprocal single-site local-star Weyl norm-dominance scale `g/t > 48/7` for `z = 6`.
    pub cubic_3d_single_site_weyl_norm_dominance_g_over_t: f64,
    pub exact_quartic_delta1_coeff: f64,
    pub exact_quartic_delta2_coeff: f64,
    pub exact_quartic_e0_coeff: f64,
    pub exact_bilinear_delta1_coeff: f64,
    pub two_site_sw_rows: Vec<TwoSiteSchriefferWolffRow>,
    pub cluster_sweep_rows: Vec<ClusterSweepRow>,
    pub quartic_tunneling_rows: Vec<QuarticTunnelingRow>,
    pub ssh_5d_rows: Vec<SshFiveDimRow>,
}

pub fn run_mirror_cluster_tunneling_audit(smoke: bool) -> MirrorClusterTunnelingReport {
    let quads = cayley_hamming_quads();

    // 1. Exact bond-hopping norm ||T_e|| = 8 on 2 sites (dim = 256).
    let hop_only = MultiSiteSpin7 {
        n_sites: 2,
        quads: quads.clone(),
        bonds: vec![(0, 1, 1.0)],
        g: 0.0,
        t: 1.0,
    };
    let mut h_te = vec![C64::ZERO; 256 * 256];
    let mut ej = vec![C64::ZERO; 256];
    let mut col = vec![C64::ZERO; 256];
    for j in 0..256 {
        ej[j] = C64::ONE;
        for z in &mut col {
            *z = C64::ZERO;
        }
        hop_only.apply(&ej, &mut col);
        for i in 0..256 {
            h_te[i * 256 + j] = col[i];
        }
        ej[j] = C64::ZERO;
    }
    let (ev_te, _) = hermitian_eig_fast(256, &h_te);

    // 2. Exact 2-site Schrieffer-Wolff O(t^2/g) expansion.
    let sw_ts: &[f64] = if smoke {
        &[0.001, 0.01, 0.1]
    } else {
        &[0.001, 0.01, 0.05, 0.1, 0.25]
    };
    let mut two_site_sw_rows = Vec::with_capacity(sw_ts.len());
    for &t in sw_ts {
        let mut terms: Vec<(C64, Vec<usize>)> = Vec::new();
        for site in 0..2 {
            for &(q, s) in &quads {
                terms.push((
                    C64::new(-s, 0.0),
                    vec![
                        8 * site + q[0],
                        8 * site + q[1],
                        8 * site + q[2],
                        8 * site + q[3],
                    ],
                ));
            }
        }
        for a in 0..8 {
            terms.push((C64::new(0.0, t), vec![a, 8 + a]));
        }
        let h = build_majorana_operator_dense(8, &terms);
        let (evs, _) = hermitian_eig_fast(256, &h);
        let d1 = evs[1] - evs[0];
        two_site_sw_rows.push(TwoSiteSchriefferWolffRow {
            hopping_ratio_t_over_g: t,
            ground_energy: evs[0],
            ground_shift_over_t_sq: (evs[0] + 28.0) / (t * t),
            gap_delta1: d1,
            gap_shift_over_t_sq: (d1 - (14.0 - t)) / (t * t),
        });
    }

    // 3. Exact dim = 65,536 Lanczos on 2x2 plaquette (z = 2) and K4 tetrahedron (z = 3).
    let cluster_ts: &[f64] = if smoke {
        &[0.0, 1.0, 2.5]
    } else {
        &[0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0]
    };
    let cluster_configs = vec![
        (
            "2x2_plaquette_z2",
            vec![(0, 1, 1.0), (1, 2, 1.0), (2, 3, 1.0), (3, 0, -1.0)],
            2usize,
        ),
        (
            "K4_tetrahedron_z3",
            vec![
                (0, 1, 1.0),
                (1, 2, 1.0),
                (2, 3, 1.0),
                (3, 0, -1.0),
                (0, 2, 1.0),
                (1, 3, -1.0),
            ],
            3usize,
        ),
    ];
    let mut cluster_sweep_rows = Vec::new();
    for (name, bonds_cfg, z_deg) in cluster_configs {
        for &t_val in cluster_ts {
            let model = MultiSiteSpin7 {
                n_sites: 4,
                quads: quads.clone(),
                bonds: bonds_cfg.clone(),
                g: 1.0,
                t: t_val,
            };
            let (evs, vecs) = lanczos_lowest(65536, 42, 4, 3, |v, out| model.apply(v, out));
            let e0_sw2 = -56.0 - (bonds_cfg.len() as f64) * (2.0 / 7.0) * t_val * t_val;
            let psi0 = &vecs[0];
            let mut max_b = 0.0f64;
            for &(a, b) in &[(0, 1), (0, 2), (2, 3), (4, 5)] {
                let mut acc = C64::ZERO;
                for st in 0..65536 {
                    if psi0[st].norm_sqr() == 0.0 {
                        continue;
                    }
                    let (ns, c) = apply_majorana_product(&[a, b], st);
                    acc = acc.add(psi0[ns].conj().mul(psi0[st]).mul(c).mul(C64::I));
                }
                if acc.norm() > max_b {
                    max_b = acc.norm();
                }
            }
            cluster_sweep_rows.push(ClusterSweepRow {
                cluster_name: name.to_string(),
                coordination_z: z_deg,
                hilbert_dimension: 65536,
                hopping_ratio_t_over_g: t_val,
                ground_energy: evs[0],
                sw2_ground_energy: e0_sw2,
                gap_delta1: evs[1] - evs[0],
                gap_delta2: evs[2] - evs[0],
                max_onsite_bilinear: max_b,
            });
        }
    }

    // 4. Exact dim = 256 Quartic Cross-Wall Tunneling vs Bilinear Negative Control (m = 7, gap = 14).
    let eps_list: &[f64] = if smoke {
        &[0.02, 0.05, 0.10]
    } else {
        &[0.02, 0.05, 0.10, 0.20, 0.50]
    };
    let mut quartic_tunneling_rows = Vec::with_capacity(eps_list.len());
    for &eps in eps_list {
        let mut terms_s7: Vec<(C64, Vec<usize>)> = Vec::new();
        for &(q, s) in &quads {
            terms_s7.push((
                C64::new(-s, 0.0),
                vec![8 + q[0], 8 + q[1], 8 + q[2], 8 + q[3]],
            ));
        }
        for a in 0..8 {
            terms_s7.push((C64::new(0.0, eps), vec![a, 8 + a]));
        }
        let h_s7 = build_majorana_operator_dense(8, &terms_s7);
        let (evs_s7, _) = hermitian_eig_fast(256, &h_s7);
        let d1_s7 = evs_s7[1] - evs_s7[0];
        let d2_s7 = evs_s7[9] - evs_s7[0];
        let mir_gap_s7 = evs_s7[16] - evs_s7[0];
        let e4_res = evs_s7[0] + 14.0 + (4.0 / 7.0) * eps * eps;
        let deg0 = evs_s7
            .iter()
            .filter(|&&e| (e - evs_s7[0]).abs() < 1e-11)
            .count();
        let deg1 = evs_s7
            .iter()
            .filter(|&&e| (e - evs_s7[1]).abs() < 1e-11)
            .count();
        let deg2 = evs_s7
            .iter()
            .filter(|&&e| (e - evs_s7[9]).abs() < 1e-11)
            .count();

        let mut terms_bil: Vec<(C64, Vec<usize>)> = Vec::new();
        let m_bilin = 7.0;
        for j in 0..4 {
            terms_bil.push((C64::new(0.0, -m_bilin), vec![8 + 2 * j, 8 + 2 * j + 1]));
        }
        for a in 0..8 {
            terms_bil.push((C64::new(0.0, eps), vec![a, 8 + a]));
        }
        let h_bil = build_majorana_operator_dense(8, &terms_bil);
        let (evs_bil, _) = hermitian_eig_fast(256, &h_bil);
        let d1_bil = evs_bil[1] - evs_bil[0];
        let mir_gap_bil = evs_bil[16] - evs_bil[0];

        quartic_tunneling_rows.push(QuarticTunnelingRow {
            coupling_epsilon: eps,
            spin7_ground_residual_e4: e4_res,
            spin7_residual_over_eps4: e4_res / eps.powi(4),
            spin7_delta1: d1_s7,
            spin7_delta1_over_eps4: d1_s7 / eps.powi(4),
            spin7_delta2: d2_s7,
            spin7_delta2_over_eps4: d2_s7 / eps.powi(4),
            spin7_degeneracies: [deg0, deg1, deg2],
            spin7_mirror_gap: mir_gap_s7,
            bilinear_delta1: d1_bil,
            bilinear_delta1_over_eps2: d1_bil / (eps * eps),
            bilinear_mirror_gap: mir_gap_bil,
            protection_ratio_bilinear_over_spin7: d1_bil / d1_s7,
        });
    }

    // 5. 4-slice 5D interacting SSH domain-wall model (dim = 65,536).
    let ssh_ws: &[f64] = if smoke {
        &[0.05, 0.15]
    } else {
        &[0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30]
    };
    let mut ssh_5d_rows = Vec::with_capacity(ssh_ws.len());
    for &w in ssh_ws {
        let bonds_5d = vec![(0usize, 1usize, w), (1, 2, 1.0), (2, 3, w)];
        let apply_5d = |v: &[C64], out: &mut [C64]| {
            let dim = 65536usize;
            for st in 0..dim {
                let vs = v[st];
                if vs.norm_sqr() == 0.0 {
                    continue;
                }
                let off = 8 * 3;
                for &(quad, sgn) in &quads {
                    let ops = [off + quad[0], off + quad[1], off + quad[2], off + quad[3]];
                    let (ns, c) = apply_majorana_product(&ops, st);
                    out[ns] = out[ns].add(vs.mul(c).scale(-sgn));
                }
                for &(x, y, amp) in &bonds_5d {
                    if amp == 0.0 {
                        continue;
                    }
                    let ox = 8 * x;
                    let oy = 8 * y;
                    let fac = C64::new(0.0, amp);
                    for a in 0..8 {
                        let (ns, c) = apply_majorana_product(&[ox + a, oy + a], st);
                        out[ns] = out[ns].add(vs.mul(c).mul(fac));
                    }
                }
            }
        };
        let (evs, _) = lanczos_lowest(65536, 75, 18, 5, apply_5d);
        let phys_gap1 = evs[1] - evs[0];
        let phys_width = evs[15] - evs[0];
        let bulk_gap = evs[16] - evs[0];
        let r2 = if w > 0.0 { phys_gap1 / (w * w) } else { 0.0 };
        let r8 = if w > 0.0 {
            phys_gap1 / w.powi(8)
        } else {
            0.0
        };
        ssh_5d_rows.push(SshFiveDimRow {
            weak_bond_w: w,
            ground_energy: evs[0],
            physical_gap_delta1: phys_gap1,
            physical_manifold_width: phys_width,
            bulk_or_mirror_gap: bulk_gap,
            delta1_over_w2: r2,
            delta1_over_w8: r8,
        });
    }

    MirrorClusterTunnelingReport {
        bond_hopping_min_eig: ev_te[0],
        bond_hopping_max_eig: ev_te[255],
        exact_sw2_ground_coeff: -2.0 / 7.0,
        exact_sw2_gap_coeff: -17.0 / 112.0,
        cubic_3d_first_order_closing_t_over_g: 7.0 / 3.0,
        cubic_3d_single_site_weyl_norm_dominance_t_over_g: 7.0 / 48.0,
        cubic_3d_single_site_weyl_norm_dominance_g_over_t: 48.0 / 7.0,
        exact_quartic_delta1_coeff: 3.0 / 28.0,
        exact_quartic_delta2_coeff: 6.0 / 49.0,
        exact_quartic_e0_coeff: -41.0 / 343.0,
        exact_bilinear_delta1_coeff: 2.0 / 7.0,
        two_site_sw_rows,
        cluster_sweep_rows,
        quartic_tunneling_rows,
        ssh_5d_rows,
    }
}
