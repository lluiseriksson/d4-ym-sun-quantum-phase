#!/usr/bin/env python3
"""
Generate 3 publication-grade Type-42 vector PDF figures for Cycle #8 (ARR-2026-376DG2KD309J4SMZ)
directly from artifacts/cycle8_live_results.json.
"""
import json
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "lines.linewidth": 1.8,
})

os.makedirs("figures", exist_ok=True)
with open("artifacts/cycle8_live_results.json", "r", encoding="utf-8") as f:
    DATA = json.load(f)

# =============================================================================
# FIGURE 1: 1-Loop Coleman-Weinberg Convergence & U-Shaped Coexistence Curve
# =============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

cw_rows = DATA["coleman_weinberg"]["rows"]
inv_m4 = [1.0 / (r["M"] ** 4) for r in cw_rows]
d_phys = [r["delta_cw_phys"] for r in cw_rows]
d_raw = [r["delta_raw"] for r in cw_rows]
d_ext = DATA["coleman_weinberg"]["delta_cw_extrap"]

ax1.plot(inv_m4, d_phys, "o-", color="#d62728", ms=6.5, label=r"Gauge-invariant $\delta_{\mathrm{CW}}^{D_4}$ (gluon + FP ghost)")
ax1.plot(inv_m4, d_raw, "s--", color="#1f77b4", ms=6.0, label=r"Gluon-only $\frac{1}{2}\langle\ln(\det' H_{\mathrm{alt}}/\det' H_{\mathrm{ord}})\rangle$")
ax1.axhline(d_ext, color="#d62728", ls=":", lw=1.2, label=rf"$(\ln M,1)/M^4$ extrap.: ${d_ext:.6f}$")
ax1.plot([0.0], [d_ext], "D", color="#d62728", ms=7, zorder=6)
for r in cw_rows:
    ax1.annotate(f"M={r['M']}", xy=(1.0 / (r["M"] ** 4), r["delta_cw_phys"]),
                 xytext=(0, -13), textcoords="offset points", ha="center", fontsize=8, color="#444444")
ax1.set_xlabel(r"Inverse finite-volume scaling $M^{-4}$ ($M\in\{8,12,16,20,24\}$)")
ax1.set_ylabel(r"1-loop free-energy shift per coset generator")
ax1.set_title(r"(a) Universal $D_4$ Coleman--Weinberg Constant $\delta_{\mathrm{CW}}^{D_4} < 0$")
ax1.set_xlim(-1.5e-5, 2.7e-4)
ax1.set_ylim(-0.0865, -0.0745)
ax1.legend(loc="lower left", framealpha=0.93)
ax1.grid(True, ls=":", alpha=0.5)

# Panel (b): Exact U-shaped 1-loop coexistence curve beta_CW^{(N,m)}(w_{K_3}) on (0, 1/2)
ws = np.linspace(0.002, 0.498, 400)
d_abs = abs(d_ext)
def beta_cw_curve(N, m, w_arr):
    k = N - 2 * m
    q_gain = 4 * m * k * d_abs + 5.5 * (
        (4 * m * m - 1) * np.log(1.0 / (1.0 - 2.0 * w_arr))
        + (np.log(N / (N - 2.0 * k * w_arr)) if k >= 1 else 0.0)
        + 4 * m * k * np.log(1.0 / (1.0 - w_arr))
    )
    return (N / (384.0 * m * w_arr)) * q_gain

ax2.axvspan(0.5, 0.65, color="#d5f5e3", alpha=0.45, label=r"Supercritical Cure II ($w_{K_3}\geq\frac{1}{2}$: no $\mathcal{M}_{N,m}$)")
ax2.axvline(0.5, color="#222222", ls="--", lw=1.4)
for (N, m, col, lbl) in [
    (3, 1, "#d62728", r"$\mathrm{SU}(3)\;\mathbb{CP}^2$ ($\dim 4$)"),
    (4, 1, "#1f77b4", r"$\mathrm{SU}(4)\;\mathrm{Gr}(2,4)$ ($\dim 8$)"),
    (5, 1, "#2ca02c", r"$\mathrm{SU}(5)\;\mathrm{Gr}(2,5)$ ($\dim 12$)"),
]:
    ax2.plot(ws, beta_cw_curve(N, m, ws), color=col, lw=2.0, label=lbl)
ax2.set_xlabel(r"Triangle weight $w_{K_3}$ ($\alpha = 3w_{K_3},\; \beta_P = 1-w_{K_3}$)")
ax2.set_ylabel(r"1-loop coexistence coupling $\beta_{\mathrm{CW}}^{(N,m)}(w_{K_3})$")
ax2.set_title(r"(b) Exact 1-Loop Coexistence Curves $\Delta F_{\mathrm{1-loop}}=0$")
ax2.set_xlim(0.0, 0.62)
ax2.set_ylim(0.0, 4.5)
ax2.legend(loc="upper right", framealpha=0.93)
ax2.grid(True, ls=":", alpha=0.5)

fig.tight_layout()
fig.savefig("figures/fig1_cw_order_by_disorder.pdf")
plt.close(fig)

# =============================================================================
# FIGURE 2: Live 4D SU(3) QMC Bulk Phase Diagram (Pure P_tet vs Cure II w=0.60)
# =============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

for ax, tag, title_str in [
    (ax1, "pure_ptet", r"(a) Pure $P_{\mathrm{tet}}$ ($w_{K_3}=0$): $\mathbb{CP}^2$ Bulk Condensation"),
    (ax2, "cure2_060", r"(b) Supercritical Cure II ($w_{K_3}=0.60$): Single True Phase"),
]:
    rows = DATA["qmc"][tag]
    betas = sorted(set(r["beta"] for r in rows))
    for init_key, lbl, col, mk, ls in [
        ("hot", r"Hot Haar start", "#d62728", "o", "-"),
        ("I3",  r"Cold $I_3$ start", "#1f77b4", "s", "--"),
        ("J3",  r"Cold $J_3\in\mathbb{CP}^2$ start", "#2ca02c", "^", ":"),
    ]:
        ys = [next(r["K3_mean"] for r in rows if r["beta"] == b and r["init"] == init_key) for b in betas]
        es = [next(r["K3_err"] for r in rows if r["beta"] == b and r["init"] == init_key) for b in betas]
        ax.errorbar(betas, ys, yerr=es, fmt=f"{mk}{ls}", color=col, ms=6, capsize=3, label=lbl)
    ax.axhline(-1.0 / 3.0, color="#2ca02c", ls=":", lw=1.0, alpha=0.7)
    ax.axhline(0.0, color="#888888", ls="-", lw=0.7, alpha=0.5)
    ax.axhline(1.0, color="#1f77b4", ls=":", lw=1.0, alpha=0.5)
    ax.set_xlabel(r"Lattice coupling $\beta_{\mathrm{lat}}$ ($L=4$, $128$ sites, $1{,}536$ $\mathrm{SU}(3)$ links)")
    ax.set_ylabel(r"Mean triangle $\langle\frac{1}{3}\mathrm{Re}\,\mathrm{Tr}\,U_{K_3}\rangle$")
    ax.set_title(title_str)
    ax.set_xlim(0.3, 5.25)
    ax.set_ylim(-0.42, 1.05)
    ax.legend(loc="center right" if tag == "pure_ptet" else "lower right", framealpha=0.93)
    ax.grid(True, ls=":", alpha=0.5)

fig.tight_layout()
fig.savefig("figures/fig2_su3_qmc_bulk_phase_diagram.pdf")
plt.close(fig)

# =============================================================================
# FIGURE 3: Weak-Coupling 4/3 Duality + Two-Loop CP^2 Excess & Strong-Coupling Check
# =============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

weak_rows = DATA["qmc"]["weak"]
for w_val, col, mk, lbl in [
    (0.00, "#d62728", "o", r"Pure $P_{\mathrm{tet}}$ ($w_{K_3}=0.00$)"),
    (0.60, "#1f77b4", "s", r"Cure II ($w_{K_3}=0.60$)"),
    (1.00, "#2ca02c", "^", r"Pure $K_3$ ($w_{K_3}=1.00$)"),
]:
    sub = sorted([r for r in weak_rows if abs(r["w_K3"] - w_val) < 1e-6], key=lambda x: x["beta"])
    inv_b = [1.0 / r["beta"] for r in sub]
    rats = [r["ratio_uPtet_uK3"] for r in sub]
    ax1.plot(inv_b, rats, f"{mk}-", color=col, ms=6.5, label=lbl)
ax1.axhline(4.0 / 3.0, color="#222222", ls="--", lw=1.3, label=r"Exact 1-loop duality $\frac{4}{3}=1.3333$")
ax1.plot([0.0], [4.0 / 3.0], "D", color="#222222", ms=7, zorder=6)
ax1.set_xlabel(r"Inverse coupling $1/\beta_{\mathrm{lat}}$ ($\beta_{\mathrm{lat}}\in\{8, 12, 16\}$)")
ax1.set_ylabel(r"Weak-coupling ratio $\langle u_{P_{\mathrm{tet}}}\rangle / \langle u_{K_3}\rangle$")
ax1.set_title(r"(a) Universal 1-Loop $\frac{4}{3}$ Plaquette Duality ($\mathrm{SU}(3)$)")
ax1.set_xlim(-0.005, 0.135)
ax1.set_ylim(1.312, 1.338)
ax1.legend(loc="lower left", framealpha=0.93)
ax1.grid(True, ls=":", alpha=0.5)

# Panel (b): Strong-coupling O(beta^2) verification & negative SU(3) K_4 baryon sign flip at w_{K_3}=0
strong_rows = DATA["qmc"]["strong"]
pure_rows = DATA["qmc"]["pure_ptet"]

# Plot pure P_tet (w_K3=0) confined-phase <K_3> vs exact -beta^3 / 1944 leading baryon prediction!
sc_pure = sorted([r for r in strong_rows if abs(r["w_K3"]) < 1e-6], key=lambda x: x["beta"])
bs_sc = [r["beta"] for r in sc_pure]
k3_sc = [r["K3_mean"] for r in sc_pure]
k3_err = [r["K3_err"] for r in sc_pure]
# Also add confined hot-start points b=1.3, 1.5 from pure_ptet scan
for b_extra in (1.3, 1.5):
    re = next(r for r in pure_rows if abs(r["beta"] - b_extra) < 1e-6 and r["init"] == "hot")
    bs_sc.append(re["beta"])
    k3_sc.append(re["K3_mean"])
    k3_err.append(re["K3_err"])

b_grid = np.linspace(0.0, 1.55, 200)
baryon_o3 = -(b_grid ** 3) / 1944.0

ax2.axhline(0.0, color="#222222", ls="--", lw=1.1, label=r"Vanishing $O(\beta^2)$ prediction ($\langle K_3\rangle = 0$)")
ax2.plot(b_grid, baryon_o3, "-", color="#1f77b4", lw=2.0,
         label=r"Exact leading $K_4$ baryon $-\beta_{\mathrm{lat}}^3 / 1{,}944$")
ax2.errorbar(bs_sc[:3], k3_sc[:3], yerr=k3_err[:3], fmt="o", color="#d62728", ms=6.5, capsize=3.5,
             label=r"Live 4D $\mathrm{SU}(3)$ Haar QMC ($w_{K_3}=0$)")
ax2.errorbar(bs_sc[3:], k3_sc[3:], yerr=k3_err[3:], fmt="s", color="#9467bd", ms=6.0, capsize=3.5,
             label=r"Confined hot branch ($\beta_{\mathrm{lat}}=1.3, 1.5$)")
ax2.set_xlabel(r"Lattice coupling $\beta_{\mathrm{lat}}$ (pure $P_{\mathrm{tet}}$, confined phase)")
ax2.set_ylabel(r"Mean triangle $\langle\frac{1}{3}\mathrm{Re}\,\mathrm{Tr}\,U_{K_3}\rangle$")
ax2.set_title(r"(b) Negative $\mathrm{SU}(3)$ $K_4$ Baryon Sign Flip ($w_{K_3}=0$)")
ax2.set_xlim(0.35, 1.60)
ax2.set_ylim(-0.0115, 0.0018)
ax2.legend(loc="lower left", framealpha=0.93)
ax2.grid(True, ls=":", alpha=0.5)

fig.tight_layout()
fig.savefig("figures/fig3_weak_strong_dualities_and_twoloop.pdf")
plt.close(fig)

print("GENERATED 3 CYCLE #8 VECTOR PDF FIGURES:")
for fn in sorted(os.listdir("figures")):
    if fn.endswith(".pdf"):
        print(f"  figures/{fn} ({os.path.getsize(os.path.join('figures', fn))} bytes)")
