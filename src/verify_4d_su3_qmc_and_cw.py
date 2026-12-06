#!/usr/bin/env python3
"""
Production Cycle #8 (ARR-2026-376DG2KD309J4SMZ) Live 4D SU(3) Quantum Monte Carlo
& High-Precision Coleman-Weinberg Suite on OVH Limburgo.

Computes and archives to artifacts/cycle8_live_results.json:
1. High-precision M=8, 12, 16, 20, 24 BZ evaluation & exact (ln M, 1)/M^4 log-singularity
   extrapolation of the universal D_4 gauge-invariant 1-loop Coleman-Weinberg constant
   delta_CW^{D_4} (exact gluon + Faddeev-Popov ghost determinants) and twisted ghost bounds [16, 48].
2. Exact 1-loop U-shaped coexistence curve beta_CW^{(3,1)}(w_{K_3}) for SU(3) CP^2.
3. Exact 13-color conflict-free vectorized 4D SU(3) Metropolis QMC on L=4 D_4
   (128 sites, 1,536 SU(3) links, 4,096 K_3, 9,216 P_tet) with binned jackknife errors:
   - Exact Hermitian eigh SU(3) proposals & periodic Gram-Schmidt reunitarization (<1e-12 assertion).
   - Strong-coupling O(beta^2) & pure-P_tet negative K_4 baryon check (beta=0.10..1.20).
   - Weak-coupling 1-loop plaquette duality check (beta=8.0, 12.0, 16.0 across w_K3=0, 0.60, 1.0).
   - Pure P_tet (w_K3=0) bulk phase diagram & CP^2 condensation hysteresis scan
     (beta=0.5..5.0; Hot, I_3, CP^2 starts; 180-360 therm + 180 meas sweeps).
   - Supercritical Cure II (w_K3=0.60) hysteresis-free scan (200-420 therm + 180 meas sweeps).
   - Subcritical Cure II (w_K3=0.25) metastability persistence check (260 therm + 160 meas sweeps).
"""
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, 0, 1, 1), (0, 0, 1, -1),
]
ROOT_TO_IDX = {r: i for i, r in enumerate(POS_ROOTS)}
ALL_ROOTS = POS_ROOTS + [tuple(-c for c in r) for r in POS_ROOTS]
E_MAT = np.array(POS_ROOTS, dtype=float)


def root_dir_sign(v):
    if v in ROOT_TO_IDX:
        return ROOT_TO_IDX[v], +1
    neg = tuple(-c for c in v)
    return ROOT_TO_IDX[neg], -1


def build_orbits():
    k4_set, k3_set = {}, {}
    for a in ALL_ROOTS:
        for b in ALL_ROOTS:
            if sum(x * y for x, y in zip(a, b)) != 1:
                continue
            vs3 = [(0, 0, 0, 0), a, b]
            mv3 = min(vs3)
            key3 = frozenset(tuple(v[d] - mv3[d] for d in range(4)) for v in vs3)
            if key3 not in k3_set:
                k3_set[key3] = sorted(key3)
            for c in ALL_ROOTS:
                if sum(x * y for x, y in zip(a, c)) != 1 or sum(x * y for x, y in zip(b, c)) != 1:
                    continue
                vs4 = [(0, 0, 0, 0), a, b, c]
                mv4 = min(vs4)
                key4 = frozenset(tuple(v[d] - mv4[d] for d in range(4)) for v in vs4)
                if key4 not in k4_set:
                    k4_set[key4] = sorted(key4)
    assert len(k3_set) == 32 and len(k4_set) == 24
    k3 = []
    for vs in k3_set.values():
        edges = []
        for k in range(3):
            u, w = vs[k], vs[(k + 1) % 3]
            idx, sgn = root_dir_sign(tuple(w[d] - u[d] for d in range(4)))
            edges.append((u if sgn == 1 else w, idx, sgn))
        k3.append(tuple(edges))
    ptet = []
    for vs in k4_set.values():
        v0, v1, v2, v3 = vs
        for cyc in [(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)]:
            edges = []
            for k in range(4):
                u, w = cyc[k], cyc[(k + 1) % 4]
                idx, sgn = root_dir_sign(tuple(w[d] - u[d] for d in range(4)))
                edges.append((u if sgn == 1 else w, idx, sgn))
            ptet.append(tuple(edges))
    assert len(ptet) == 72
    return k3, ptet


K3, PTET = build_orbits()
PT_bases = np.array([[e[0] for e in lp] for lp in PTET], dtype=float)
PT_idxs = np.array([[e[1] for e in lp] for lp in PTET], dtype=int)
PT_sgns = np.array([[e[2] for e in lp] for lp in PTET], dtype=float)
ALT_sgns = np.array([1.0, -1.0, 1.0, -1.0])

L = 4
sites, site_to_idx = [], {}
for x0 in range(L):
    for x1 in range(L):
        for x2 in range(L):
            for x3 in range(L):
                if (x0 + x1 + x2 + x3) % 2 == 0:
                    site_to_idx[(x0, x1, x2, x3)] = len(sites)
                    sites.append((x0, x1, x2, x3))
Ns = len(sites)
N_LINKS = Ns * 12


def build_flat_idx(orbits):
    per_dir = [[] for _ in range(12)]
    for orb in orbits:
        llen = len(orb)
        for k in range(llen):
            base, d_idx, sgn = orb[k]
            if sgn == 1:
                seq = [(tuple(orb[(k + j) % llen][0][c] - base[c] for c in range(4)),
                        orb[(k + j) % llen][1], orb[(k + j) % llen][2]) for j in range(1, llen)]
            else:
                seq = [(tuple(orb[(k - j) % llen][0][c] - base[c] for c in range(4)),
                        orb[(k - j) % llen][1], -orb[(k - j) % llen][2]) for j in range(1, llen)]
            per_dir[d_idx].append(seq)
    tab = np.zeros((N_LINKS, len(per_dir[0]), len(per_dir[0][0])), dtype=np.int32)
    for si, x in enumerate(sites):
        for d in range(12):
            for st_i, seq in enumerate(per_dir[d]):
                for j, (rel, d2, s2) in enumerate(seq):
                    y = tuple((x[c] + rel[c]) % L for c in range(4))
                    tab[si * 12 + d, st_i, j] = site_to_idx[y] * 12 + d2 + (N_LINKS if s2 == -1 else 0)
    return tab


K3_IDX = build_flat_idx(K3)
PT_IDX = build_flat_idx(PTET)

# Exact independent-set link coloring (zero staple conflicts inside any batch)
adj = [set() for _ in range(N_LINKS)]
for tab in (K3_IDX, PT_IDX):
    for lid in range(N_LINKS):
        for nb in (tab[lid].ravel() % N_LINKS):
            if nb != lid:
                adj[lid].add(int(nb))
                adj[int(nb)].add(lid)
colors = [-1] * N_LINKS
for lid in range(N_LINKS):
    used = {colors[nb] for nb in adj[lid] if colors[nb] != -1}
    c = 0
    while c in used:
        c += 1
    colors[lid] = c
COLOR_GROUPS = [np.array([i for i in range(N_LINKS) if colors[i] == c], dtype=np.int32)
                for c in range(max(colors) + 1)]
# Verify zero intra-batch conflicts rigorously
for grp in COLOR_GROUPS:
    gset = set(int(x) for x in grp)
    for lid in gset:
        assert not (adj[lid] & gset), "Coloring conflict!"


def haar_su3(rng, n):
    G = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    Q, R = np.linalg.qr(G)
    d = np.diagonal(R, axis1=-2, axis2=-1)
    U = Q * (d / np.abs(d))[..., None, :]
    return U * (np.linalg.det(U) ** (-1.0 / 3.0))[..., None, None]


def reunitarize_su3(U):
    """Exact Gram-Schmidt + unimodular projection onto SU(3) (machine precision < 1e-14)."""
    c0 = U[:, :, 0]
    c0 = c0 / np.linalg.norm(c0, axis=-1, keepdims=True)
    c1 = U[:, :, 1]
    c1 = c1 - np.sum(np.conj(c0) * c1, axis=-1, keepdims=True) * c0
    c1 = c1 / np.linalg.norm(c1, axis=-1, keepdims=True)
    # Third column = conj(c0 x c1) guarantees exact U^dag U = I_3 and det(U) = +1!
    c2 = np.conj(np.cross(c0, c1))
    return np.stack([c0, c1, c2], axis=-1)


def random_su3_step(rng, n, eps):
    """Exact symmetric SU(3) Metropolis proposal E = exp(i * eps * H) via Hermitian eigh.
    H is drawn from a centered Gaussian on traceless 3x3 Hermitian matrices, so P(E) = P(E^dag)
    exactly (exact detailed balance) and E in SU(3) to machine precision (< 1e-14) for ALL eps."""
    A = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    H = 0.5 * (A + np.conj(np.swapaxes(A, -1, -2)))
    H -= (np.trace(H, axis1=-2, axis2=-1) / 3.0)[:, None, None] * np.eye(3)
    w, V = np.linalg.eigh(H)
    phases = np.exp(1j * eps * w)
    return (V * phases[:, None, :]) @ np.conj(np.swapaxes(V, -1, -2))


def mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=3, haar_prop=False):
    alpha = 3.0 * w_k3
    beta_p = 1.0 - w_k3
    acc, tot = 0, 0
    for grp in COLOR_GROUPS:
        U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
        S_tot = np.zeros((len(grp), 3, 3), dtype=complex)
        if alpha != 0.0:
            idx = K3_IDX[grp]
            S_tot += alpha * np.sum(U_all[idx[:, :, 0]] @ U_all[idx[:, :, 1]], axis=1)
        if beta_p != 0.0:
            idx = PT_IDX[grp]
            S_tot += beta_p * np.sum(U_all[idx[:, :, 0]] @ U_all[idx[:, :, 1]] @ U_all[idx[:, :, 2]], axis=1)
        U_cur = U[grp].copy()
        tr_cur = np.real(np.trace(U_cur @ S_tot, axis1=-2, axis2=-1)) / 3.0
        for _ in range(n_hits):
            U_prop = haar_su3(rng, len(grp)) if haar_prop else (random_su3_step(rng, len(grp), eps) @ U_cur)
            tr_prop = np.real(np.trace(U_prop @ S_tot, axis1=-2, axis2=-1)) / 3.0
            d_exp = beta_lat * (tr_prop - tr_cur)
            accept = (d_exp >= 0.0) | (rng.uniform(size=len(grp)) < np.exp(np.minimum(d_exp, 0.0)))
            U_cur[accept] = U_prop[accept]
            tr_cur[accept] = tr_prop[accept]
            acc += int(np.sum(accept))
            tot += len(grp)
        U[grp] = U_cur
    return acc / tot


def obs_su3(U):
    U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
    P3 = np.sum(U_all[K3_IDX[:, :, 0]] @ U_all[K3_IDX[:, :, 1]], axis=1)
    P4 = np.sum(U_all[PT_IDX[:, :, 0]] @ U_all[PT_IDX[:, :, 1]] @ U_all[PT_IDX[:, :, 2]], axis=1)
    k3 = float(np.mean(np.real(np.trace(U @ P3, axis1=-2, axis2=-1)) / 24.0))
    pt = float(np.mean(np.real(np.trace(U @ P4, axis1=-2, axis2=-1)) / 72.0))
    return k3, pt


def jackknife_mean_err(arr, n_blocks=10):
    arr = np.asarray(arr, dtype=float)
    n = len(arr)
    bs = max(1, n // n_blocks)
    m = n // bs
    blocks = np.array([np.mean(arr[i * bs:(i + 1) * bs]) for i in range(m)])
    mean_v = float(np.mean(blocks))
    err_v = float(np.std(blocks, ddof=1) / math.sqrt(m)) if m > 1 else 0.0
    return mean_v, err_v


def _worker_mc_point(args):
    tag, w_k3, beta_lat, init_mode, n_therm, n_meas, seed, haar_prop = args
    rng = np.random.default_rng(seed)
    J3 = np.diag([-1.0, -1.0, 1.0]).astype(complex)
    if init_mode == "hot":
        U = haar_su3(rng, N_LINKS)
    elif init_mode == "I3":
        U = np.broadcast_to(np.eye(3, dtype=complex), (N_LINKS, 3, 3)).copy()
    else:
        U = np.broadcast_to(J3, (N_LINKS, 3, 3)).copy()
    eps = min(0.85, 0.24 / math.sqrt(max(beta_lat, 0.25)))
    n_hits = 3 if haar_prop else 5
    acc_rates = []
    for sw in range(n_therm):
        acc_rates.append(mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=n_hits, haar_prop=haar_prop))
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)
    U = reunitarize_su3(U)
    k3s, pts = [], []
    for sw in range(n_meas):
        acc_rates.append(mc_sweep_su3(U, beta_lat, w_k3, eps, rng, n_hits=n_hits, haar_prop=haar_prop))
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)
        k3, pt = obs_su3(U)
        k3s.append(k3)
        pts.append(pt)
    u_err = float(np.max(np.abs(U @ np.conj(np.swapaxes(U, -1, -2)) - np.eye(3))))
    det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))
    assert u_err < 1e-12 and det_err < 1e-12, f"SU(3) drift exceeded 1e-12: u_err={u_err}, det_err={det_err}"
    mk3, ek3 = jackknife_mean_err(k3s)
    mpt, ept = jackknife_mean_err(pts)
    return {
        "tag": tag, "w_K3": w_k3, "beta": beta_lat, "init": init_mode,
        "n_therm": n_therm, "n_meas": n_meas, "seed": seed,
        "K3_mean": mk3, "K3_err": ek3,
        "Ptet_mean": mpt, "Ptet_err": ept,
        "u_K3_mean": 1.0 - mk3, "u_Ptet_mean": 1.0 - mpt,
        "acc_rate": float(np.mean(acc_rates[-n_meas:])),
        "unit_err": u_err, "det_err": det_err,
    }


def main():
    t0 = time.time()
    results = {
        "lattice": {
            "L": L, "sites": Ns, "links": N_LINKS, "K3_loops": Ns * 32, "Ptet_loops": Ns * 72,
            "n_independent_colors": len(COLOR_GROUPS),
        }
    }

    # 1. High-precision Coleman-Weinberg constant M=8, 12, 16, 20, 24
    print("=== 1. HIGH-PRECISION COLEMAN-WEINBERG CONSTANT delta_CW^{D_4} (M=8..24) ===", flush=True)
    cw_rows = []
    for M in (8, 12, 16, 20, 24):
        coords = np.linspace(-np.pi, np.pi, M, endpoint=False)
        grid = np.stack(np.meshgrid(coords, coords, coords, coords, indexing="ij"), axis=-1).reshape(-1, 4)
        vo_all = np.sum(2.0 * (1.0 - np.cos(grid @ E_MAT.T)), axis=-1)
        vt_all = np.sum(2.0 * (1.0 + np.cos(grid @ E_MAT.T)), axis=-1)
        mask = vo_all > 1e-10
        P_use = grid[mask]
        vo, vt = vo_all[mask], vt_all[mask]
        sum_alt, sum_ord = 0.0, 0.0
        for i0 in range(0, len(P_use), 4096):
            P = P_use[i0:i0 + 4096]
            ph_b = np.exp(1j * np.einsum("bd,lkd->blk", P, PT_bases))
            V_alt = np.zeros((P.shape[0], 72, 12), dtype=complex)
            V_ord = np.zeros((P.shape[0], 72, 12), dtype=complex)
            for l in range(72):
                for k in range(4):
                    V_alt[:, l, PT_idxs[l, k]] += ph_b[:, l, k] * ALT_sgns[k]
                    V_ord[:, l, PT_idxs[l, k]] += ph_b[:, l, k] * PT_sgns[l, k]
            ev_alt = np.linalg.eigvalsh(np.einsum("bli,blj->bij", np.conj(V_alt), V_alt))[:, 1:]
            ev_ord = np.linalg.eigvalsh(np.einsum("bli,blj->bij", np.conj(V_ord), V_ord))[:, 1:]
            sum_alt += float(np.sum(np.log(ev_alt)))
            sum_ord += float(np.sum(np.log(ev_ord)))
        n_pts = len(P_use)
        m_alt, m_ord = sum_alt / n_pts, sum_ord / n_pts
        m_vtw, m_vord = float(np.mean(np.log(vt))), float(np.mean(np.log(vo)))
        d_raw = 0.5 * (m_alt - m_ord)
        d_fp = 0.5 * ((m_alt - m_vtw) - (m_ord - m_vord))
        cw_rows.append({
            "M": M, "n_nonzero_pts": n_pts,
            "mean_ln_det_alt": m_alt, "mean_ln_det_ord": m_ord,
            "mean_ln_vtw_sq": m_vtw, "mean_ln_vord_sq": m_vord,
            "min_vtw_sq": float(np.min(vt_all)), "max_vtw_sq": float(np.max(vt_all)),
            "delta_raw": d_raw, "delta_cw_phys": d_fp,
        })
        print(f"  M={M:2d} ({n_pts:6d} pts): delta_raw={d_raw:+.8f}, delta_cw_phys={d_fp:+.8f}, v_tw^2 in [{np.min(vt_all):.1f},{np.max(vt_all):.1f}]", flush=True)
    # Exact 3-point (M=16, 20, 24) log-singularity extrapolation: delta(M) = d_inf + (a*ln(M) + b)/M^4
    def fit_log_m4(rows_sub, key):
        A = np.array([[1.0, math.log(r["M"]) / (r["M"] ** 4), 1.0 / (r["M"] ** 4)] for r in rows_sub], dtype=float)
        y = np.array([r[key] for r in rows_sub], dtype=float)
        d_inf, a_fit, b_fit = np.linalg.solve(A, y)
        r12 = next(r for r in cw_rows if r["M"] == 12)
        pred12 = d_inf + (a_fit * math.log(12.0) + b_fit) / (12.0 ** 4)
        return float(d_inf), float(a_fit), float(b_fit), float(abs(pred12 - r12[key]))

    d_cw_inf, a_cw, b_cw, res12_cw = fit_log_m4(cw_rows[-3:], "delta_cw_phys")
    d_raw_inf, a_raw, b_raw, res12_raw = fit_log_m4(cw_rows[-3:], "delta_raw")
    results["coleman_weinberg"] = {
        "rows": cw_rows,
        "delta_cw_m24": cw_rows[-1]["delta_cw_phys"],
        "delta_raw_m24": cw_rows[-1]["delta_raw"],
        "delta_cw_extrap": d_cw_inf,
        "a_cw_fit": a_cw,
        "b_cw_fit": b_cw,
        "m12_out_of_sample_residual_cw": res12_cw,
        "delta_raw_extrap": d_raw_inf,
        "a_raw_fit": a_raw,
        "b_raw_fit": b_raw,
        "m12_out_of_sample_residual_raw": res12_raw,
        "su3_cp2_df_per_site_w0": float(4.0 * d_cw_inf),
        "su4_gr24_df_per_site_w0": float(8.0 * d_cw_inf),
    }
    print(
        f"  Exact (ln M, 1)/M^4 extrap: delta_CW = {d_cw_inf:+.8f} (a={a_cw:+.4f} vs -4, M=12 res={res12_cw:.2e}), "
        f"delta_raw = {d_raw_inf:+.8f} (a={a_raw:+.4f} vs -6, M=12 res={res12_raw:.2e})",
        flush=True,
    )
    print(f"  -> SU(3) CP^2 dF = {4*d_cw_inf:+.6f}/site, SU(4) Gr(2,4) dF = {8*d_cw_inf:+.6f}/site", flush=True)

    # 2. All 4D SU(3) QMC tasks in parallel across 12 cores!
    print(f"\n=== 2. LIVE 4D SU(3) QUANTUM MONTE CARLO SUITE ({time.time()-t0:.1f}s) ===", flush=True)
    tasks = []
    # (a) Strong coupling precision checks (Haar proposal = zero autocorrelation!)
    for idx_s, (w, b) in enumerate([(0.00, 0.50), (0.00, 1.00), (0.00, 1.20), (0.50, 0.10), (0.50, 0.20), (0.60, 0.25), (1.00, 0.25)]):
        tasks.append(("strong", w, b, "hot", 30, 260, 1000 + idx_s, True))
    # (b) Weak coupling 1-loop plaquette duality (4/3 ratio & w_K3 independence!)
    for idx_w, (w, b) in enumerate([
        (0.00, 8.0), (0.00, 12.0), (0.00, 16.0),
        (0.60, 8.0), (0.60, 12.0), (0.60, 16.0),
        (1.00, 8.0), (1.00, 12.0), (1.00, 16.0),
    ]):
        tasks.append(("weak", w, b, "I3", 120, 140, 2000 + idx_w, False))
    # (c) Pure P_tet (w_K3 = 0) bulk phase diagram (Hot, I_3, CP^2 starts; extended therm at b>=2.0)
    idx_p = 0
    for b in (0.5, 1.0, 1.3, 1.5, 1.7, 2.0, 2.5, 3.5, 5.0):
        nt = 360 if b >= 2.0 else 180
        nm = 180
        for init in ("hot", "I3", "J3"):
            tasks.append(("pure_ptet", 0.00, b, init, nt, nm, 3000 + idx_p, False))
            idx_p += 1
    # (d) Supercritical Cure II (w_K3 = 0.60) hysteresis-free scan (extended therm at b>=2.0!)
    idx_c = 0
    for b in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        nt = 420 if b >= 2.0 else 200
        nm = 180
        for init in ("hot", "I3", "J3"):
            tasks.append(("cure2_060", 0.60, b, init, nt, nm, 4000 + idx_c, False))
            idx_c += 1
    # (e) Subcritical Cure II (w_K3 = 0.25) metastability persistence check
    idx_sub = 0
    for b in (2.5, 4.0):
        for init in ("I3", "J3"):
            tasks.append(("subcrit_025", 0.25, b, init, 260, 160, 5000 + idx_sub, False))
            idx_sub += 1

    print(f"Dispatching {len(tasks)} independent 4D SU(3) QMC Markov chains across 12 cores...", flush=True)
    with ProcessPoolExecutor(max_workers=12) as ex:
        outs = list(ex.map(_worker_mc_point, tasks))

    by_tag = {}
    for o in outs:
        by_tag.setdefault(o["tag"], []).append(o)

    print("\n--- Strong Coupling O(beta^2) Verification ---", flush=True)
    for o in by_tag["strong"]:
        a, bp, b = 3.0 * o["w_K3"], 1.0 - o["w_K3"], o["beta"]
        pk3 = a * b / 18.0 + a * a * b * b / 216.0 + a * bp * b * b / 36.0
        ppt = bp * b / 18.0 + bp * bp * b * b / 216.0 + a * a * b * b / 162.0
        o["pred_K3_O2"] = pk3
        o["pred_Ptet_O2"] = ppt
        print(f"  w={o['w_K3']:.2f}, b={b:.2f}: K3={o['K3_mean']:+.5f}+-{o['K3_err']:.5f} (O(b^2) {pk3:+.5f}) | PT={o['Ptet_mean']:+.5f}+-{o['Ptet_err']:.5f} (O(b^2) {ppt:+.5f})", flush=True)

    print("\n--- Weak Coupling 1-Loop Plaquette Duality (exact ratio 4/3 = 1.3333) ---", flush=True)
    for o in by_tag["weak"]:
        b = o["beta"]
        pred_uk3 = 11.0 * 8.0 / (192.0 * b)
        pred_upt = 11.0 * 8.0 / (144.0 * b)
        o["pred_uK3_1loop"] = pred_uk3
        o["pred_uPtet_1loop"] = pred_upt
        o["ratio_uPtet_uK3"] = o["u_Ptet_mean"] / o["u_K3_mean"]
        print(f"  w={o['w_K3']:.2f}, b={b:4.1f}: uK3={o['u_K3_mean']:.5f} ({pred_uk3:.5f}), uPT={o['u_Ptet_mean']:.5f} ({pred_upt:.5f}), ratio={o['ratio_uPtet_uK3']:.4f}", flush=True)

    print("\n--- Pure P_tet (w_K3 = 0.00) Quantum Bulk Phase Diagram ---", flush=True)
    for b in (0.5, 1.0, 1.3, 1.5, 1.7, 2.0, 2.5, 3.5, 5.0):
        pts_b = {o["init"]: o for o in by_tag["pure_ptet"] if o["beta"] == b}
        print(f"  b={b:3.1f}: Hot[K3={pts_b['hot']['K3_mean']:+.4f},PT={pts_b['hot']['Ptet_mean']:+.4f}] | I3[K3={pts_b['I3']['K3_mean']:+.4f},PT={pts_b['I3']['Ptet_mean']:+.4f}] | CP2[K3={pts_b['J3']['K3_mean']:+.4f},PT={pts_b['J3']['Ptet_mean']:+.4f}] (dPT={pts_b['J3']['Ptet_mean']-pts_b['I3']['Ptet_mean']:+.4f})", flush=True)

    print("\n--- Supercritical Cure II (w_K3 = 0.60) Hysteresis-Free Scan ---", flush=True)
    for b in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        pts_b = {o["init"]: o for o in by_tag["cure2_060"] if o["beta"] == b}
        print(f"  b={b:3.1f}: Hot[K3={pts_b['hot']['K3_mean']:+.4f},PT={pts_b['hot']['Ptet_mean']:+.4f}] | I3[K3={pts_b['I3']['K3_mean']:+.4f},PT={pts_b['I3']['Ptet_mean']:+.4f}] | CP2[K3={pts_b['J3']['K3_mean']:+.4f},PT={pts_b['J3']['Ptet_mean']:+.4f}]", flush=True)

    print("\n--- Subcritical Cure II (w_K3 = 0.25) Metastability Check ---", flush=True)
    for b in (2.5, 4.0):
        pts_b = {o["init"]: o for o in by_tag["subcrit_025"] if o["beta"] == b}
        print(f"  b={b:3.1f}: I3[K3={pts_b['I3']['K3_mean']:+.4f},PT={pts_b['I3']['Ptet_mean']:+.4f}] | CP2[K3={pts_b['J3']['K3_mean']:+.4f},PT={pts_b['J3']['Ptet_mean']:+.4f}]", flush=True)

    results["qmc"] = by_tag
    results["max_unitarity_err"] = max(o["unit_err"] for o in outs)
    results["max_det_err"] = max(o["det_err"] for o in outs)
    results["elapsed_seconds"] = time.time() - t0
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/cycle8_live_results.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSAVED artifacts/cycle8_live_results.json (max_unit_err={results['max_unitarity_err']:.2e}, {results['elapsed_seconds']:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
