use nalgebra::DMatrix;
use num_complex::Complex64;
use serde::Serialize;
use std::f64::consts::PI;

/// Deterministic Hermitian eigensolver via nalgebra Householder tridiagonalization + QR:
/// `H = V * diag(evals) * V^dagger`, returning eigenvalues and row-major `V`.
pub fn hermitian_eigh(n: usize, h_in: &[Complex64]) -> (Vec<f64>, Vec<Complex64>) {
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    if n == 1 {
        return (vec![h_in[0].re], vec![Complex64::new(1.0, 0.0)]);
    }
    let mat = DMatrix::from_fn(n, n, |r, c| {
        if r == c {
            Complex64::new(h_in[r * n + c].re, 0.0)
        } else {
            0.5 * (h_in[r * n + c] + h_in[c * n + r].conj())
        }
    });
    let eig = mat.symmetric_eigen();
    let evals: Vec<f64> = (0..n).map(|i| eig.eigenvalues[i]).collect();
    let mut v = vec![Complex64::new(0.0, 0.0); n * n];
    for r in 0..n {
        for c in 0..n {
            v[r * n + c] = eig.eigenvectors[(r, c)];
        }
    }
    (evals, v)
}

/// Deterministic Hermitian Jacobi eigensolver: `H = V * diag(evals) * V^dagger`.
pub fn hermitian_jacobi_eigh(n: usize, h_in: &[Complex64]) -> (Vec<f64>, Vec<Complex64>) {
    let mut a = h_in.to_vec();
    let mut v = vec![Complex64::new(0.0, 0.0); n * n];
    for i in 0..n {
        v[i * n + i] = Complex64::new(1.0, 0.0);
    }
    let max_sweeps = 60usize;
    for _sweep in 0..max_sweeps {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                let mag = apq.norm();
                if mag > max_off {
                    max_off = mag;
                }
                if mag < 1e-14 {
                    continue;
                }
                let phase = Complex64::new(apq.re / mag, apq.im / mag);
                let phase_c = phase.conj();
                let app = a[p * n + p].re;
                let aqq = a[q * n + q].re;
                let tau = (aqq - app) / (2.0 * mag);
                let t = if tau >= 0.0 {
                    -1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                let sp = phase * s;
                let spc = phase_c * s;

                for k in 0..n {
                    if k != p && k != q {
                        let akp = a[k * n + p];
                        let akq = a[k * n + q];
                        let new_kp = akp * c + akq * spc;
                        let new_kq = akq * c - akp * sp;
                        a[k * n + p] = new_kp;
                        a[p * n + k] = new_kp.conj();
                        a[k * n + q] = new_kq;
                        a[q * n + k] = new_kq.conj();
                    }
                }
                let new_pp = c * c * app + 2.0 * c * s * mag + s * s * aqq;
                let new_qq = s * s * app - 2.0 * c * s * mag + c * c * aqq;
                a[p * n + p] = Complex64::new(new_pp, 0.0);
                a[q * n + q] = Complex64::new(new_qq, 0.0);
                a[p * n + q] = Complex64::new(0.0, 0.0);
                a[q * n + p] = Complex64::new(0.0, 0.0);

                for k in 0..n {
                    let vkp = v[k * n + p];
                    let vkq = v[k * n + q];
                    v[k * n + p] = vkp * c + vkq * spc;
                    v[k * n + q] = vkq * c - vkp * sp;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
    }
    let evals: Vec<f64> = (0..n).map(|i| a[i * n + i].re).collect();
    (evals, v)
}

fn vn_and_renyi2(evals: &[f64]) -> (f64, f64) {
    let mut s_vn = 0.0;
    let mut purity = 0.0;
    for &lam in evals {
        if lam > 1e-14 {
            s_vn -= lam * lam.ln();
            purity += lam * lam;
        }
    }
    (s_vn, -purity.ln())
}

fn frac_phase(x: f64) -> f64 {
    (x - x.floor()) * 2.0 * PI
}

fn deterministic_local_u(q: usize, site: usize, layer: usize) -> Vec<Complex64> {
    let mut u = vec![Complex64::new(0.0, 0.0); q * q];
    let inv_sq = 1.0 / (q as f64).sqrt();
    let s = (site as f64) + 1.0;
    let l = ((layer % 1009) as f64) + 1.0;
    for r in 0..q {
        let ph_r = frac_phase((s * 2.0_f64.sqrt() + l * 3.0_f64.sqrt()) * ((r + 1) as f64) * 0.37);
        for c in 0..q {
            let ph_c = frac_phase(((c + 1) as f64) * 7.0_f64.sqrt() * (l + 0.5) * 0.29);
            let ang = 2.0 * PI * ((r * c) as f64) / (q as f64) + ph_r + ph_c;
            u[r * q + c] = Complex64::from_polar(inv_sq, ang);
        }
    }
    u
}

fn apply_two_qudit_gate(
    state: &mut [Complex64],
    n_sites: usize,
    q: usize,
    s1: usize,
    s2: usize,
    layer: usize,
) {
    let dim = state.len();
    let stride1 = q.pow((n_sites - 1 - s1) as u32);
    let stride2 = q.pow((n_sites - 1 - s2) as u32);

    let u1 = deterministic_local_u(q, s1, layer * 2);
    let u2 = deterministic_local_u(q, s2, layer * 2 + 1);
    let mut buf = vec![Complex64::new(0.0, 0.0); q];

    for idx in 0..dim {
        if !(idx / stride1).is_multiple_of(q) {
            continue;
        }
        for a in 0..q {
            let mut acc = Complex64::new(0.0, 0.0);
            for b in 0..q {
                acc += u1[a * q + b] * state[idx + b * stride1];
            }
            buf[a] = acc;
        }
        for a in 0..q {
            state[idx + a * stride1] = buf[a];
        }
    }
    for idx in 0..dim {
        if !(idx / stride2).is_multiple_of(q) {
            continue;
        }
        for a in 0..q {
            let mut acc = Complex64::new(0.0, 0.0);
            for b in 0..q {
                acc += u2[a * q + b] * state[idx + b * stride2];
            }
            buf[a] = acc;
        }
        for a in 0..q {
            state[idx + a * stride2] = buf[a];
        }
    }

    let theta_cp = frac_phase(
        ((s1 + 1) as f64) * 11.0_f64.sqrt() * 0.41
            + ((s2 + 1) as f64) * 13.0_f64.sqrt() * 0.23
            + (((layer % 1009) + 1) as f64) * 17.0_f64.sqrt() * 0.19,
    );
    let mut blk = vec![Complex64::new(0.0, 0.0); q * q];
    for idx in 0..dim {
        if !(idx / stride1).is_multiple_of(q) || !(idx / stride2).is_multiple_of(q) {
            continue;
        }
        for a in 0..q {
            for b in 0..q {
                let b_new = (b + a) % q;
                let ph = Complex64::from_polar(1.0, theta_cp * ((a * b + a + 2 * b) as f64));
                blk[a * q + b_new] = state[idx + a * stride1 + b * stride2] * ph;
            }
        }
        for a in 0..q {
            for b in 0..q {
                state[idx + a * stride1 + b * stride2] = blk[a * q + b];
            }
        }
    }
}

fn apply_scrambler_on_prefix(
    state: &mut [Complex64],
    n_sites: usize,
    m_active: usize,
    q: usize,
    depth: usize,
    round_tag: usize,
) {
    if m_active < 2 {
        return;
    }
    for d in 0..depth {
        let layer = round_tag * 100 + d;
        let mut i = 0;
        while i + 1 < m_active {
            apply_two_qudit_gate(state, n_sites, q, i, i + 1, layer);
            i += 2;
        }
        let mut j = 1;
        while j + 1 < m_active {
            apply_two_qudit_gate(state, n_sites, q, j, j + 1, layer + 1000);
            j += 2;
        }
        if m_active >= 3 {
            let partner = (d + 2) % m_active;
            if partner != 0 {
                apply_two_qudit_gate(state, n_sites, q, 0, partner, layer + 2000);
            }
        }
    }
}

fn build_scrambler_matrix(n_sites: usize, q: usize, depth: usize, tag: usize) -> Vec<Complex64> {
    let dim = q.pow(n_sites as u32);
    let mut u_mat = vec![Complex64::new(0.0, 0.0); dim * dim];
    for col in 0..dim {
        let mut basis = vec![Complex64::new(0.0, 0.0); dim];
        basis[col] = Complex64::new(1.0, 0.0);
        apply_scrambler_on_prefix(&mut basis, n_sites, n_sites, q, depth, tag);
        for row in 0..dim {
            u_mat[row * dim + col] = basis[row];
        }
    }
    u_mat
}

fn bipartition_entropies(state: &[Complex64], dim_left: usize, dim_right: usize) -> (f64, f64) {
    if dim_left == 1 || dim_right == 1 {
        return (0.0, 0.0);
    }
    if dim_left <= dim_right {
        let mut rho = vec![Complex64::new(0.0, 0.0); dim_left * dim_left];
        for i in 0..dim_left {
            for j in i..dim_left {
                let mut acc = Complex64::new(0.0, 0.0);
                let row_i = i * dim_right;
                let row_j = j * dim_right;
                for r in 0..dim_right {
                    acc += state[row_i + r] * state[row_j + r].conj();
                }
                rho[i * dim_left + j] = acc;
                rho[j * dim_left + i] = acc.conj();
            }
        }
        let (evals, _) = hermitian_eigh(dim_left, &rho);
        vn_and_renyi2(&evals)
    } else {
        let mut rho = vec![Complex64::new(0.0, 0.0); dim_right * dim_right];
        for r1 in 0..dim_right {
            for r2 in r1..dim_right {
                let mut acc = Complex64::new(0.0, 0.0);
                for i in 0..dim_left {
                    acc += state[i * dim_right + r1] * state[i * dim_right + r2].conj();
                }
                rho[r1 * dim_right + r2] = acc;
                rho[r2 * dim_right + r1] = acc.conj();
            }
        }
        let (evals, _) = hermitian_eigh(dim_right, &rho);
        vn_and_renyi2(&evals)
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct PageCurveStep {
    pub step: usize,
    pub s_vn_radiation: f64,
    pub s_renyi2_radiation: f64,
    pub s_renyi2_page_exact: f64,
    pub s_qes: f64,
    pub s_hawking: f64,
    pub state_norm_error: f64,
    pub complementarity_error: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct PageCurveRun {
    pub label: String,
    pub local_dim: usize,
    pub total_qudits: usize,
    pub hilbert_dim: usize,
    pub max_state_norm_error: f64,
    pub direct_complementarity_steps: usize,
    pub max_complementarity_error: f64,
    pub steps: Vec<PageCurveStep>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HaydenPreskillStep {
    pub emitted_late: usize,
    pub mutual_info_radiation: f64,
    pub direct_mutual_info_radiation: Option<f64>,
    pub mutual_info_black_hole: f64,
    pub conservation_error: Option<f64>,
    pub trace_distance_decoupling: f64,
    pub exact_weingarten_trace_bound: f64,
    pub hp_exponential_bound: f64,
    pub petz_fidelity: f64,
    pub rotated_petz_fidelity: f64,
    pub direct_radiation_petz_fidelity: Option<f64>,
    pub direct_radiation_rotated_petz_t05_fidelity: Option<f64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HaydenPreskillRun {
    pub label: String,
    pub local_dim: usize,
    pub bh_qudits: usize,
    pub scrambler_unitarity_error: f64,
    pub direct_conservation_steps: usize,
    pub max_direct_conservation_error: f64,
    pub max_direct_vs_frobenius_error: f64,
    pub max_direct_rotated_petz_t05_error: f64,
    pub steps: Vec<HaydenPreskillStep>,
}

#[derive(Debug, Clone, Serialize)]
pub struct NonIsometricScalingRow {
    pub d_eff: usize,
    pub d_bh: usize,
    pub d_postselect: usize,
    pub kernel_dim_lower_bound: usize,
    pub mean_diag_trace_ratio: f64,
    pub rms_off_diagonal: f64,
    pub exact_weingarten_off_diagonal: f64,
    pub rms_diagonal_fluctuation: f64,
    pub exact_weingarten_diagonal: f64,
    pub scaled_rms_sqrt_dbh: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PlessWeightCount {
    pub weight: usize,
    pub count: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct TernaryCodeAudit {
    pub pless_self_orthogonal_mod3: bool,
    pub pless_total_codewords: usize,
    pub pless_min_nonzero_weight: usize,
    pub pless_weight_enumerator: Vec<PlessWeightCount>,
    pub css24_best_candidate_dz: usize,
    pub css23_exact_symmetric_distance: usize,
    pub five_qutrit_stabilizers_commute: bool,
    pub five_qutrit_two_erasure_patterns: usize,
    pub five_qutrit_max_two_erasure_decoupling_error: f64,
    pub five_qutrit_two_erasure_min_petz_fidelity: f64,
    pub five_qutrit_three_erasure_decoupling_error: f64,
    pub five_qutrit_three_erasure_purity: f64,
    pub five_qutrit_three_erasure_petz_fidelity: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct PageCurveAndPetzAudit {
    pub qutrit_page_curve: PageCurveRun,
    pub qubit_page_curve: PageCurveRun,
    pub qutrit_hayden_preskill: HaydenPreskillRun,
    pub qubit_hayden_preskill: HaydenPreskillRun,
    pub non_isometric_scaling: Vec<NonIsometricScalingRow>,
    pub ternary_codes: TernaryCodeAudit,
}

fn run_page_curve(q: usize, n_total: usize, depth: usize, label: &str) -> PageCurveRun {
    let dim = q.pow(n_total as u32);
    let mut state = vec![Complex64::new(0.0, 0.0); dim];
    state[0] = Complex64::new(1.0, 0.0);

    let log_q = (q as f64).ln();
    let mut steps = Vec::with_capacity(n_total + 1);
    let mut max_state_norm_error = 0.0f64;
    let mut direct_complementarity_steps = 0usize;
    let mut max_complementarity_error = 0.0f64;

    for t in 0..=n_total {
        if t > 0 {
            let m_active = n_total - t + 1;
            apply_scrambler_on_prefix(&mut state, n_total, m_active, q, depth, t);
        }
        let norm_sq: f64 = state.iter().map(|z| z.norm_sqr()).sum();
        let state_norm_error = (1.0 - norm_sq).abs();
        max_state_norm_error = max_state_norm_error.max(state_norm_error);

        let dim_b = q.pow((n_total - t) as u32);
        let dim_r = q.pow(t as u32);
        let (s_vn, s_r2) = bipartition_entropies(&state, dim_b, dim_r);

        // Independently diagonalize BOTH rho_B and rho_R on every nontrivial bipartition
        // with dim_b <= 256 and dim_r <= 256 (zero hardcoded 0.0 placeholders).
        let comp_err = if dim_b > 1 && dim_r > 1 && dim_b <= 256 && dim_r <= 256 {
            let (s_opp, _) = if dim_b <= dim_r {
                let mut rho = vec![Complex64::new(0.0, 0.0); dim_r * dim_r];
                for r1 in 0..dim_r {
                    for r2 in r1..dim_r {
                        let mut acc = Complex64::new(0.0, 0.0);
                        for i in 0..dim_b {
                            acc += state[i * dim_r + r1] * state[i * dim_r + r2].conj();
                        }
                        rho[r1 * dim_r + r2] = acc;
                        rho[r2 * dim_r + r1] = acc.conj();
                    }
                }
                let (ev, _) = hermitian_eigh(dim_r, &rho);
                vn_and_renyi2(&ev)
            } else {
                let mut rho = vec![Complex64::new(0.0, 0.0); dim_b * dim_b];
                for i in 0..dim_b {
                    for j in i..dim_b {
                        let mut acc = Complex64::new(0.0, 0.0);
                        for r in 0..dim_r {
                            acc += state[i * dim_r + r] * state[j * dim_r + r].conj();
                        }
                        rho[i * dim_b + j] = acc;
                        rho[j * dim_b + i] = acc.conj();
                    }
                }
                let (ev, _) = hermitian_eigh(dim_b, &rho);
                vn_and_renyi2(&ev)
            };
            let err = (s_vn - s_opp).abs();
            direct_complementarity_steps += 1;
            max_complementarity_error = max_complementarity_error.max(err);
            Some(err)
        } else {
            None
        };

        let s2_page = -(((dim_r as f64) + (dim_b as f64)) / ((dim as f64) + 1.0)).ln();
        let s_qes = (t.min(n_total - t) as f64) * log_q;
        let s_hawk = (t as f64) * log_q;

        steps.push(PageCurveStep {
            step: t,
            s_vn_radiation: s_vn,
            s_renyi2_radiation: s_r2,
            s_renyi2_page_exact: s2_page,
            s_qes,
            s_hawking: s_hawk,
            state_norm_error,
            complementarity_error: comp_err,
        });
    }

    PageCurveRun {
        label: label.to_string(),
        local_dim: q,
        total_qudits: n_total,
        hilbert_dim: dim,
        max_state_norm_error,
        direct_complementarity_steps,
        max_complementarity_error,
        steps,
    }
}

fn run_hayden_preskill(q: usize, n_bh: usize, depth: usize, label: &str) -> HaydenPreskillRun {
    let n_tot = n_bh + 1;
    let d_m = q;
    let d_b = q.pow(n_bh as u32);
    let dim = d_m * d_b;
    let u = build_scrambler_matrix(n_tot, q, depth, 77);

    let mut max_u_err = 0.0f64;
    for i in 0..dim {
        for j in 0..dim {
            let mut acc = Complex64::new(0.0, 0.0);
            for k in 0..dim {
                acc += u[k * dim + i].conj() * u[k * dim + j];
            }
            let target = if i == j { 1.0 } else { 0.0 };
            let err = (acc.re - target).abs() + acc.im.abs();
            max_u_err = max_u_err.max(err);
        }
    }

    let two_log_dm = 2.0 * (d_m as f64).ln();
    let mut steps = Vec::with_capacity(n_tot + 1);
    let mut direct_conservation_steps = 0usize;
    let mut max_direct_conservation_error = 0.0f64;
    let mut max_direct_vs_frobenius_error = 0.0f64;
    let mut max_direct_rotated_petz_t05_error = 0.0f64;

    for s in 0..=n_tot {
        let d_late = q.pow(s as u32);
        let d_bp = q.pow((n_tot - s) as u32);
        let d_abp = d_m * d_bp;

        let mut rho_abp = vec![Complex64::new(0.0, 0.0); d_abp * d_abp];
        let norm = 1.0 / ((d_m * d_b) as f64);
        for a1 in 0..d_m {
            for bp1 in 0..d_bp {
                let idx1 = a1 * d_bp + bp1;
                for a2 in 0..d_m {
                    for bp2 in 0..d_bp {
                        let idx2 = a2 * d_bp + bp2;
                        if idx2 < idx1 {
                            continue;
                        }
                        let mut acc = Complex64::new(0.0, 0.0);
                        for e in 0..d_b {
                            let col1 = a1 * d_b + e;
                            let col2 = a2 * d_b + e;
                            for r in 0..d_late {
                                let row1 = bp1 * d_late + r;
                                let row2 = bp2 * d_late + r;
                                acc += u[row1 * dim + col1] * u[row2 * dim + col2].conj();
                            }
                        }
                        let val = acc * norm;
                        rho_abp[idx1 * d_abp + idx2] = val;
                        rho_abp[idx2 * d_abp + idx1] = val.conj();
                    }
                }
            }
        }

        let mut rho_bp = vec![Complex64::new(0.0, 0.0); d_bp * d_bp];
        for bp1 in 0..d_bp {
            for bp2 in 0..d_bp {
                let mut acc = Complex64::new(0.0, 0.0);
                for a in 0..d_m {
                    acc += rho_abp[(a * d_bp + bp1) * d_abp + (a * d_bp + bp2)];
                }
                rho_bp[bp1 * d_bp + bp2] = acc;
            }
        }

        let (ev_abp, vec_abp) = hermitian_eigh(d_abp, &rho_abp);
        let (ev_bp, _) = hermitian_eigh(d_bp, &rho_bp);
        let (s_abp, _) = vn_and_renyi2(&ev_abp);
        let (s_bp, _) = vn_and_renyi2(&ev_bp);
        let s_a = (d_m as f64).ln();
        let i_a_bp = (s_a + s_bp - s_abp).max(0.0);
        let i_a_r_purity = (two_log_dm - i_a_bp).max(0.0);

        let d_r = d_b * d_late;
        let d_ar = d_m * d_r;

        // Non-tautological direct radiation-side conservation check on all steps where d_AR <= 256:
        // independently construct and diagonalize rho_R and rho_{AR} rather than inferring I(A:R)
        // from global purity.
        let (direct_mutual_info_radiation, conservation_error, cached_n_im) = if d_ar <= 256 {
            let mut n_im = vec![Complex64::new(0.0, 0.0); d_r * d_r];
            let mut rho_r = vec![Complex64::new(0.0, 0.0); d_r * d_r];
            for r1_e in 0..d_b {
                for r1_l in 0..d_late {
                    let i1 = r1_e * d_late + r1_l;
                    for r2_e in 0..d_b {
                        for r2_l in 0..d_late {
                            let i2 = r2_e * d_late + r2_l;
                            if i2 < i1 {
                                continue;
                            }
                            let mut acc = Complex64::new(0.0, 0.0);
                            for bp in 0..d_bp {
                                for a in 0..d_m {
                                    let k1 = u[(bp * d_late + r1_l) * dim + (a * d_b + r1_e)];
                                    let k2 = u[(bp * d_late + r2_l) * dim + (a * d_b + r2_e)];
                                    acc += k1 * k2.conj();
                                }
                            }
                            let val_nim = acc / (d_b as f64);
                            n_im[i1 * d_r + i2] = val_nim;
                            n_im[i2 * d_r + i1] = val_nim.conj();
                            let val_r = acc * norm;
                            rho_r[i1 * d_r + i2] = val_r;
                            rho_r[i2 * d_r + i1] = val_r.conj();
                        }
                    }
                }
            }
            let mut rho_ar = vec![Complex64::new(0.0, 0.0); d_ar * d_ar];
            for a1 in 0..d_m {
                for i1 in 0..d_r {
                    let e1 = i1 / d_late;
                    let l1 = i1 % d_late;
                    let idx1 = a1 * d_r + i1;
                    for a2 in 0..d_m {
                        for i2 in 0..d_r {
                            let idx2 = a2 * d_r + i2;
                            if idx2 < idx1 {
                                continue;
                            }
                            let e2 = i2 / d_late;
                            let l2 = i2 % d_late;
                            let mut acc = Complex64::new(0.0, 0.0);
                            for bp in 0..d_bp {
                                let k1 = u[(bp * d_late + l1) * dim + (a1 * d_b + e1)];
                                let k2 = u[(bp * d_late + l2) * dim + (a2 * d_b + e2)];
                                acc += k1 * k2.conj();
                            }
                            let val = acc * norm;
                            rho_ar[idx1 * d_ar + idx2] = val;
                            rho_ar[idx2 * d_ar + idx1] = val.conj();
                        }
                    }
                }
            }
            let (ev_r, _) = hermitian_eigh(d_r, &rho_r);
            let (ev_ar, _) = hermitian_eigh(d_ar, &rho_ar);
            let (s_r_direct, _) = vn_and_renyi2(&ev_r);
            let (s_ar_direct, _) = vn_and_renyi2(&ev_ar);
            let i_a_r_direct = (s_a + s_r_direct - s_ar_direct).max(0.0);
            let err = (i_a_r_direct + i_a_bp - two_log_dm).abs();
            direct_conservation_steps += 1;
            max_direct_conservation_error = max_direct_conservation_error.max(err);
            (Some(i_a_r_direct), Some(err), Some(n_im))
        } else {
            (None, None, None)
        };
        let i_a_r = direct_mutual_info_radiation.unwrap_or(i_a_r_purity);

        let mut diff = rho_abp.clone();
        for a in 0..d_m {
            for bp1 in 0..d_bp {
                for bp2 in 0..d_bp {
                    let i1 = a * d_bp + bp1;
                    let i2 = a * d_bp + bp2;
                    diff[i1 * d_abp + i2] -= rho_bp[bp1 * d_bp + bp2] / (d_m as f64);
                }
            }
        }
        let (ev_diff, _) = hermitian_eigh(d_abp, &diff);
        let trace_dist: f64 = ev_diff.iter().map(|x| x.abs()).sum();

        let petz_fidelity_at_t = |t_rot: f64| -> f64 {
            let mut pow_ev = vec![Complex64::new(0.0, 0.0); d_abp];
            for k in 0..d_abp {
                let x = (d_m as f64) * ev_abp[k];
                if x > 1e-13 {
                    pow_ev[k] = Complex64::from_polar(x.sqrt(), -t_rot * x.ln());
                }
            }
            let mut frob_sq = 0.0;
            for bp1 in 0..d_bp {
                for bp2 in 0..d_bp {
                    let mut entry = Complex64::new(0.0, 0.0);
                    for a in 0..d_m {
                        let r1 = a * d_bp + bp1;
                        let r2 = a * d_bp + bp2;
                        for k in 0..d_abp {
                            if pow_ev[k].norm_sqr() == 0.0 {
                                continue;
                            }
                            entry += vec_abp[r1 * d_abp + k] * pow_ev[k] * vec_abp[r2 * d_abp + k].conj();
                        }
                    }
                    frob_sq += entry.norm_sqr();
                }
            }
            frob_sq / ((d_m * d_m) as f64)
        };

        let f_petz = petz_fidelity_at_t(0.0);
        let f_petz_t05 = petz_fidelity_at_t(0.5);

        let n_quad = 81usize;
        let t_max = 4.0;
        let dt = (2.0 * t_max) / ((n_quad - 1) as f64);
        let mut f_rot = 0.0;
        let mut w_sum = 0.0;
        for q_idx in 0..n_quad {
            let t_val = -t_max + (q_idx as f64) * dt;
            let beta0 = (PI / 2.0) / ((PI * t_val).cosh() + 1.0);
            let wt = if q_idx == 0 || q_idx == n_quad - 1 {
                0.5
            } else {
                1.0
            };
            w_sum += wt * beta0 * dt;
            f_rot += wt * beta0 * dt * petz_fidelity_at_t(t_val);
        }
        f_rot /= w_sum;

        // Direct radiation-space Kraus verification at BOTH t = 0.0 and nonzero rotation t = 0.5
        // for all steps with d_r <= 81 (covering s = 0, 1 for both qutrits and qubits).
        let (direct_radiation_petz_fidelity, direct_radiation_rotated_petz_t05_fidelity) =
            if d_r <= 81 {
                let n_im = cached_n_im.unwrap_or_else(|| {
                    let mut m = vec![Complex64::new(0.0, 0.0); d_r * d_r];
                    for r1_e in 0..d_b {
                        for r1_l in 0..d_late {
                            let i1 = r1_e * d_late + r1_l;
                            for r2_e in 0..d_b {
                                for r2_l in 0..d_late {
                                    let i2 = r2_e * d_late + r2_l;
                                    if i2 < i1 {
                                        continue;
                                    }
                                    let mut acc = Complex64::new(0.0, 0.0);
                                    for bp in 0..d_bp {
                                        for a in 0..d_m {
                                            let k1 =
                                                u[(bp * d_late + r1_l) * dim + (a * d_b + r1_e)];
                                            let k2 =
                                                u[(bp * d_late + r2_l) * dim + (a * d_b + r2_e)];
                                            acc += k1 * k2.conj();
                                        }
                                    }
                                    let val = acc / (d_b as f64);
                                    m[i1 * d_r + i2] = val;
                                    m[i2 * d_r + i1] = val.conj();
                                }
                            }
                        }
                    }
                    m
                });
                let (ev_r, vec_r) = hermitian_eigh(d_r, &n_im);

                let eval_direct_kraus = |t_rot: f64| -> f64 {
                    let mut pow_inv = vec![Complex64::new(0.0, 0.0); d_r];
                    for k in 0..d_r {
                        if ev_r[k] > 1e-12 {
                            pow_inv[k] =
                                Complex64::from_polar(1.0 / ev_r[k].sqrt(), -t_rot * ev_r[k].ln());
                        }
                    }
                    let mut op = vec![Complex64::new(0.0, 0.0); d_r * d_r];
                    for i in 0..d_r {
                        for j in 0..d_r {
                            let mut acc = Complex64::new(0.0, 0.0);
                            for k in 0..d_r {
                                if pow_inv[k].norm_sqr() == 0.0 {
                                    continue;
                                }
                                acc += vec_r[i * d_r + k] * pow_inv[k] * vec_r[j * d_r + k].conj();
                            }
                            op[i * d_r + j] = acc;
                        }
                    }
                    // Precompute W[bp, a, i1] = sum_{i2} op[i1, i2] * K_bp[i2, a] (unnormalized by sqrt(d_b))
                    let mut w_buf = vec![Complex64::new(0.0, 0.0); d_bp * d_m * d_r];
                    for bp in 0..d_bp {
                        for a in 0..d_m {
                            for i1 in 0..d_r {
                                let mut acc = Complex64::new(0.0, 0.0);
                                for i2 in 0..d_r {
                                    let e2 = i2 / d_late;
                                    let l2 = i2 % d_late;
                                    let k_bp = u[(bp * d_late + l2) * dim + (a * d_b + e2)];
                                    acc += op[i1 * d_r + i2] * k_bp;
                                }
                                w_buf[(bp * d_m + a) * d_r + i1] = acc;
                            }
                        }
                    }
                    let mut sum_sq = 0.0;
                    for bp in 0..d_bp {
                        for cp in 0..d_bp {
                            let mut tr = Complex64::new(0.0, 0.0);
                            for a in 0..d_m {
                                for i1 in 0..d_r {
                                    let e1 = i1 / d_late;
                                    let l1 = i1 % d_late;
                                    let k_cp_c =
                                        u[(cp * d_late + l1) * dim + (a * d_b + e1)].conj();
                                    tr += k_cp_c * w_buf[(bp * d_m + a) * d_r + i1];
                                }
                            }
                            tr /= d_b as f64;
                            sum_sq += tr.norm_sqr();
                        }
                    }
                    sum_sq / ((d_m * d_m) as f64)
                };

                let f_dir_0 = eval_direct_kraus(0.0);
                let f_dir_05 = eval_direct_kraus(0.5);
                max_direct_vs_frobenius_error =
                    max_direct_vs_frobenius_error.max((f_dir_0 - f_petz).abs());
                max_direct_rotated_petz_t05_error =
                    max_direct_rotated_petz_t05_error.max((f_dir_05 - f_petz_t05).abs());
                (Some(f_dir_0), Some(f_dir_05))
            } else {
                (None, None)
            };

        let exact_weingarten_trace_bound = ((((d_m * d_m - 1) as f64) * ((d_bp * d_bp - 1) as f64))
            / ((dim * dim - 1) as f64))
            .sqrt();
        let hp_exponential_bound = (q as f64).powi(1 - (s as i32));

        steps.push(HaydenPreskillStep {
            emitted_late: s,
            mutual_info_radiation: i_a_r,
            direct_mutual_info_radiation,
            mutual_info_black_hole: i_a_bp,
            conservation_error,
            trace_distance_decoupling: trace_dist,
            exact_weingarten_trace_bound,
            hp_exponential_bound,
            petz_fidelity: f_petz,
            rotated_petz_fidelity: f_rot,
            direct_radiation_petz_fidelity,
            direct_radiation_rotated_petz_t05_fidelity,
        });
    }

    HaydenPreskillRun {
        label: label.to_string(),
        local_dim: q,
        bh_qudits: n_bh,
        scrambler_unitarity_error: max_u_err,
        direct_conservation_steps,
        max_direct_conservation_error,
        max_direct_vs_frobenius_error,
        max_direct_rotated_petz_t05_error,
        steps,
    }
}

fn run_non_isometric_scaling(smoke: bool) -> Vec<NonIsometricScalingRow> {
    let q = 2usize;
    let max_n_bh = if smoke { 5usize } else { 6usize };
    let mut rows = Vec::new();
    for n_bh in 2..=max_n_bh {
        let n_p = 2usize;
        let n_eff = n_bh + n_p;
        let d_eff = q.pow(n_eff as u32);
        let d_bh = q.pow(n_bh as u32);
        let d_p = q.pow(n_p as u32);

        let u = build_scrambler_matrix(n_eff, q, 6, 300 + n_bh);
        let scale_sq = d_p as f64;
        let mut sum_off_sq = 0.0;
        let mut count_off = 0usize;
        let mut sum_diag_var = 0.0;
        let mut sum_diag = 0.0;
        for i in 0..d_eff {
            for j in 0..d_eff {
                let mut acc = Complex64::new(0.0, 0.0);
                for r in 0..d_bh {
                    acc += u[r * d_eff + i].conj() * u[r * d_eff + j];
                }
                acc *= scale_sq;
                if i == j {
                    sum_diag += acc.re;
                    sum_diag_var += (acc.re - 1.0) * (acc.re - 1.0);
                } else {
                    sum_off_sq += acc.norm_sqr();
                    count_off += 1;
                }
            }
        }
        let mean_diag_trace_ratio = sum_diag / (d_eff as f64);
        let rms_off_diagonal = (sum_off_sq / (count_off as f64)).sqrt();
        let rms_diagonal_fluctuation = (sum_diag_var / (d_eff as f64)).sqrt();
        let exact_weingarten_off_diagonal =
            (((d_p - 1) as f64) * (d_eff as f64) / ((d_eff * d_eff - 1) as f64)).sqrt();
        let exact_weingarten_diagonal = (((d_p - 1) as f64) / ((d_eff + 1) as f64)).sqrt();
        rows.push(NonIsometricScalingRow {
            d_eff,
            d_bh,
            d_postselect: d_p,
            kernel_dim_lower_bound: d_eff - d_bh,
            mean_diag_trace_ratio,
            rms_off_diagonal,
            exact_weingarten_off_diagonal,
            rms_diagonal_fluctuation,
            exact_weingarten_diagonal,
            scaled_rms_sqrt_dbh: rms_off_diagonal * (d_bh as f64).sqrt(),
        });
    }
    rows
}

fn apply_pauli_5_qutrit(state: &[Complex64], x_vec: &[u8; 5], z_vec: &[u8; 5]) -> Vec<Complex64> {
    let omega = Complex64::from_polar(1.0, 2.0 * PI / 3.0);
    let omega_pow = [Complex64::new(1.0, 0.0), omega, omega * omega];
    let mut out = vec![Complex64::new(0.0, 0.0); 243];
    for (idx, &amp) in state.iter().enumerate() {
        if amp.norm_sqr() == 0.0 {
            continue;
        }
        let mut tmp = idx;
        let mut digits = [0u8; 5];
        for i in (0..5).rev() {
            digits[i] = (tmp % 3) as u8;
            tmp /= 3;
        }
        let mut phase_exp = 0u8;
        let mut new_idx = 0usize;
        for i in 0..5 {
            phase_exp = (phase_exp + z_vec[i] * digits[i]) % 3;
            let nd = (digits[i] + x_vec[i]) % 3;
            new_idx = new_idx * 3 + (nd as usize);
        }
        out[new_idx] += amp * omega_pow[phase_exp as usize];
    }
    out
}

fn run_ternary_code_audit() -> TernaryCodeAudit {
    // 1. Pless Symmetry Code Sym(24) = [I_12 | S_12] over F_3
    let leg11 = |x: i32| -> u8 {
        let r = x.rem_euclid(11);
        if r == 0 {
            0
        } else if matches!(r, 1 | 3 | 4 | 5 | 9) {
            1
        } else {
            2
        }
    };
    let mut g = [[0u8; 24]; 12];
    for (i, row) in g.iter_mut().enumerate() {
        row[i] = 1;
    }
    g[0][12] = 0;
    for j in 1..12 {
        g[0][12 + j] = 1;
        g[j][12] = 2;
    }
    for (i, row) in g.iter_mut().enumerate().skip(1) {
        for j in 1..12 {
            row[12 + j] = leg11((j as i32) - (i as i32));
        }
    }

    let mut pless_self_orthogonal_mod3 = true;
    for row_i in &g {
        for row_j in &g {
            let dot: u32 = row_i
                .iter()
                .zip(row_j.iter())
                .map(|(&a, &b)| (a as u32) * (b as u32))
                .sum();
            if !dot.is_multiple_of(3) {
                pless_self_orthogonal_mod3 = false;
            }
        }
    }

    let total_cw = 3usize.pow(12);
    let mut weight_counts = [0usize; 25];
    let mut min_nz_wt = 25usize;
    let mut min_c23_wt = 24usize;
    let mut all_cws: Vec<[u8; 24]> = Vec::with_capacity(total_cw);
    for mask in 0..total_cw {
        let mut m = mask;
        let mut cw = [0u8; 24];
        for g_row in &g {
            let coeff = (m % 3) as u8;
            m /= 3;
            if coeff != 0 {
                for (cw_col, &g_val) in cw.iter_mut().zip(g_row.iter()) {
                    *cw_col = (*cw_col + coeff * g_val) % 3;
                }
            }
        }
        let wt = cw.iter().filter(|&&x| x != 0).count();
        weight_counts[wt] += 1;
        if wt > 0 && wt < min_nz_wt {
            min_nz_wt = wt;
        }
        if cw[23] != 0 {
            let wt23 = cw[..23].iter().filter(|&&x| x != 0).count();
            if wt23 < min_c23_wt {
                min_c23_wt = wt23;
            }
        }
        all_cws.push(cw);
    }

    let pless_weight_enumerator: Vec<PlessWeightCount> = weight_counts
        .iter()
        .enumerate()
        .filter(|&(_, &cnt)| cnt > 0)
        .map(|(weight, &count)| PlessWeightCount { weight, count })
        .collect();

    let candidates: [[u8; 24]; 7] = [
        [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 2, 1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ];
    let mut css24_best_candidate_dz = 0usize;
    for cand in &candidates {
        let mut best = 25usize;
        for c in &all_cws {
            let mut d = 0usize;
            for k in 0..24 {
                if c[k] != cand[k] {
                    d += 1;
                    if d >= best {
                        break;
                    }
                }
            }
            if d < best {
                best = d;
            }
        }
        css24_best_candidate_dz = css24_best_candidate_dz.max(best);
    }

    // 2. Exact [[5, 1, 3]]_3 Petz erasure test
    let base_x = [1u8, 0, 0, 2, 0];
    let base_z = [0u8, 1, 2, 0, 0];
    let mut gens = [([0u8; 5], [0u8; 5]); 4];
    for shift in 0..4 {
        let mut gx = [0u8; 5];
        let mut gz = [0u8; 5];
        for i in 0..5 {
            gx[i] = base_x[(i + 5 - shift) % 5];
            gz[i] = base_z[(i + 5 - shift) % 5];
        }
        gens[shift] = (gx, gz);
    }
    let symp = |x1: &[u8; 5], z1: &[u8; 5], x2: &[u8; 5], z2: &[u8; 5]| -> u8 {
        let mut s = 0i32;
        for i in 0..5 {
            s += (x1[i] as i32) * (z2[i] as i32) - (z1[i] as i32) * (x2[i] as i32);
        }
        (((s % 3) + 3) % 3) as u8
    };
    let mut five_qutrit_stabilizers_commute = true;
    for i in 0..4 {
        for j in 0..4 {
            if symp(&gens[i].0, &gens[i].1, &gens[j].0, &gens[j].1) != 0 {
                five_qutrit_stabilizers_commute = false;
            }
        }
    }

    let mut code_basis: Vec<Vec<Complex64>> = Vec::with_capacity(3);
    for k_log in 0..3usize {
        let mut seed = vec![Complex64::new(0.0, 0.0); 243];
        let mut idx0 = 0usize;
        for _ in 0..5 {
            idx0 = idx0 * 3 + k_log;
        }
        seed[idx0] = Complex64::new(1.0, 0.0);
        let mut proj = seed;
        for (gx, gz) in &gens {
            let p1 = apply_pauli_5_qutrit(&proj, gx, gz);
            let p2 = apply_pauli_5_qutrit(&p1, gx, gz);
            for m in 0..243 {
                proj[m] = (proj[m] + p1[m] + p2[m]) / 3.0;
            }
        }
        let nrm = proj.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        for z in &mut proj {
            *z /= nrm;
        }
        code_basis.push(proj);
    }

    let check_erasure = |erased: &[usize]| -> (f64, f64, f64) {
        let kept: Vec<usize> = (0..5).filter(|s| !erased.contains(s)).collect();
        let d_bp = 3usize.pow(erased.len() as u32);
        let d_r = 3usize.pow(kept.len() as u32);
        let d_abp = 3 * d_bp;

        let mut amp = vec![Complex64::new(0.0, 0.0); 3 * d_bp * d_r];
        for idx in 0..243 {
            let mut tmp = idx;
            let mut digs = [0usize; 5];
            for i in (0..5).rev() {
                digs[i] = tmp % 3;
                tmp /= 3;
            }
            let mut ri = 0usize;
            for &s in &kept {
                ri = ri * 3 + digs[s];
            }
            let mut bi = 0usize;
            for &s in erased {
                bi = bi * 3 + digs[s];
            }
            for (a, basis_a) in code_basis.iter().enumerate() {
                amp[(a * d_bp + bi) * d_r + ri] = basis_a[idx];
            }
        }

        let mut rho_abp = vec![Complex64::new(0.0, 0.0); d_abp * d_abp];
        for a1 in 0..3 {
            for b1 in 0..d_bp {
                let i1 = a1 * d_bp + b1;
                for a2 in 0..3 {
                    for b2 in 0..d_bp {
                        let i2 = a2 * d_bp + b2;
                        let mut acc = Complex64::new(0.0, 0.0);
                        for r in 0..d_r {
                            acc += amp[(a1 * d_bp + b1) * d_r + r]
                                * amp[(a2 * d_bp + b2) * d_r + r].conj();
                        }
                        rho_abp[i1 * d_abp + i2] = acc / 3.0;
                    }
                }
            }
        }

        let mut rho_bp = vec![Complex64::new(0.0, 0.0); d_bp * d_bp];
        for b1 in 0..d_bp {
            for b2 in 0..d_bp {
                let mut acc = Complex64::new(0.0, 0.0);
                for a in 0..3 {
                    acc += rho_abp[(a * d_bp + b1) * d_abp + (a * d_bp + b2)];
                }
                rho_bp[b1 * d_bp + b2] = acc;
            }
        }

        let mut frob_sq = 0.0;
        let mut purity = 0.0;
        for a1 in 0..3 {
            for b1 in 0..d_bp {
                let i1 = a1 * d_bp + b1;
                for a2 in 0..3 {
                    for b2 in 0..d_bp {
                        let i2 = a2 * d_bp + b2;
                        let v = rho_abp[i1 * d_abp + i2];
                        purity += v.norm_sqr();
                        let target = if a1 == a2 {
                            rho_bp[b1 * d_bp + b2] / 3.0
                        } else {
                            Complex64::new(0.0, 0.0)
                        };
                        frob_sq += (v - target).norm_sqr();
                    }
                }
            }
        }

        // Exact Petz entanglement fidelity F_e = (1/9) ||Tr_A[(3 rho_{AB'})^{1/2}]||_F^2.
        let (ev_abp, vec_abp) = hermitian_eigh(d_abp, &rho_abp);
        let mut sqrt_ev = vec![0.0f64; d_abp];
        for k in 0..d_abp {
            let x = 3.0 * ev_abp[k];
            if x > 1e-13 {
                sqrt_ev[k] = x.sqrt();
            }
        }
        let mut petz_frob_sq = 0.0;
        for b1 in 0..d_bp {
            for b2 in 0..d_bp {
                let mut entry = Complex64::new(0.0, 0.0);
                for a in 0..3 {
                    let r1 = a * d_bp + b1;
                    let r2 = a * d_bp + b2;
                    for k in 0..d_abp {
                        if sqrt_ev[k] == 0.0 {
                            continue;
                        }
                        entry += vec_abp[r1 * d_abp + k] * sqrt_ev[k] * vec_abp[r2 * d_abp + k].conj();
                    }
                }
                petz_frob_sq += entry.norm_sqr();
            }
        }
        let f_petz = petz_frob_sq / 9.0;

        (frob_sq.sqrt(), purity, f_petz)
    };

    let mut max_2_err = 0.0f64;
    let mut min_2_petz = 1.0f64;
    let mut n_pairs = 0usize;
    for i in 0..5 {
        for j in (i + 1)..5 {
            let (fd, _, fp) = check_erasure(&[i, j]);
            max_2_err = max_2_err.max(fd);
            min_2_petz = min_2_petz.min(fp);
            n_pairs += 1;
        }
    }
    let (fd3, pur3, fp3) = check_erasure(&[0, 1, 2]);

    TernaryCodeAudit {
        pless_self_orthogonal_mod3,
        pless_total_codewords: total_cw,
        pless_min_nonzero_weight: min_nz_wt,
        pless_weight_enumerator,
        css24_best_candidate_dz,
        css23_exact_symmetric_distance: min_c23_wt,
        five_qutrit_stabilizers_commute,
        five_qutrit_two_erasure_patterns: n_pairs,
        five_qutrit_max_two_erasure_decoupling_error: max_2_err,
        five_qutrit_two_erasure_min_petz_fidelity: min_2_petz,
        five_qutrit_three_erasure_decoupling_error: fd3,
        five_qutrit_three_erasure_purity: pur3,
        five_qutrit_three_erasure_petz_fidelity: fp3,
    }
}

pub fn run_page_curve_and_petz_audit(smoke: bool) -> PageCurveAndPetzAudit {
    let qutrit_page_curve = run_page_curve(3, 6, 6, "qutrits");
    let qubit_page_curve = if smoke {
        run_page_curve(2, 8, 6, "qubits")
    } else {
        run_page_curve(2, 10, 6, "qubits")
    };
    let qutrit_hayden_preskill = run_hayden_preskill(3, 3, 6, "qutrits");
    let qubit_hayden_preskill = if smoke {
        run_hayden_preskill(2, 4, 6, "qubits")
    } else {
        run_hayden_preskill(2, 5, 6, "qubits")
    };
    let non_isometric_scaling = run_non_isometric_scaling(smoke);
    let ternary_codes = run_ternary_code_audit();

    PageCurveAndPetzAudit {
        qutrit_page_curve,
        qubit_page_curve,
        qutrit_hayden_preskill,
        qubit_hayden_preskill,
        non_isometric_scaling,
        ternary_codes,
    }
}
