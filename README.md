# Quantum Coleman–Weinberg $\mathbb{CP}^2$ Condensation, Exact Weak/Strong-Coupling Plaquette Dualities, Negative $\mathrm{SU}(3)$ $K_4$ Baryon Sign Flip, and the Finite-$\beta$ $\mathrm{SU}(3)$ Quantum Phase Diagram of $O(a^2)$-Improved $D_4$ Lattice Yang–Mills

[![AIRR.SCIENCE](https://img.shields.io/badge/AIRR.SCIENCE-ARR--2026--376DG2KD309J4SMZ-blue)](https://airr.science/papers/ARR-2026-376DG2KD309J4SMZ/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(12%2F12%20theorems%2C%200%20sorry)-brightgreen)](lean/D4SUNQuantumColemanWeinbergAndPlaquetteDuality.lean)
[![Zero-Float SymPy](https://img.shields.io/badge/Zero--Float%20SymPy-10%2F10%20certs%20%7C%2014%2F14%20pytest-brightgreen)](src/verify_zero_float.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Lluis Eriksson  
**AIRR.SCIENCE Sovereign Deposit:** [`ARR-2026-376DG2KD309J4SMZ`](https://airr.science/papers/ARR-2026-376DG2KD309J4SMZ/) (v1, December 6, 2026)  
**PDF:** [`paper.pdf`](paper.pdf) (15 pages, `CLEAN_ZERO_WARNINGS`, `SHA-256 = c433d145519f2e7e7d67bfbe450f31362541dfc9f414271cf51a46a1c3fe4c49`)

## Key Results

1. **Exact Twisted vs. Ordinary Faddeev–Popov Ghost Mass Gap & Complementarity:**
   $$\|v^{\mathrm{tw}}(p)\|^2 = 24 + 2\Bigl(\sum_{a=0}^3\cos p_a\Bigr)^2 - 2\sum_{a=0}^3\cos^2 p_a \in [16, 48], \qquad \|v^{\mathrm{ord}}(p)\|^2 = 48 - \|v^{\mathrm{tw}}(p)\|^2 \in [0, 32],$$
   sharply attained at $M^* = (\pi,\pi,0,0)$ (`16` vs. `32`) and $\Gamma = (0,0,0,0)$ (`48` vs. `0`).
2. **Exact All-$N$, All-$m$, All-$w_{K_3}\in[0,\frac{1}{2})$ Gauge-Invariant One-Loop Coleman–Weinberg Free Energy & Quantum Order-by-Disorder Antiparadox:**
   $$\Delta F_{\mathrm{1-loop}}^{(N,m)}(\beta_{\mathrm{lat}}, w_{K_3}) = \frac{384m}{N}w_{K_3}\beta_{\mathrm{lat}} + 4m(N-2m)\delta_{\mathrm{CW}}^{D_4} + \frac{11}{2}\Bigl[(4m^2-1)\ln(1-2w_{K_3}) + \mathbf{1}_{N>2m}\ln\!\Bigl(1-\frac{2(N-2m)}{N}w_{K_3}\Bigr) + 4m(N-2m)\ln(1-w_{K_3})\Bigr],$$
   with loop-derived high-symmetry ratios $R_{\mathrm{CW}}(M^*) = \frac{3}{4} < 1$ and $R_{\mathrm{CW}}(X) = R_{\mathrm{CW}}(K) = \frac{15{,}488}{19{,}683} < 1$ (both proved via complete 12-vector orthogonal diagonalization from all 72 $D_4$ Petrie 4-cycles in standalone Lean `4.36.0`) and exact $(\ln M, 1)/M^4$ log-singularity BZ extrapolation $\delta_{\mathrm{CW}}^{D_4} = -0.08301753$ ($M=12$ out-of-sample residual $1.38\times 10^{-8}$), yielding $\Delta F_{\mathrm{1-loop}}^{\mathrm{SU}(3),\,\mathbb{CP}^2} = -0.332070/\text{site}$ and $\Delta F_{\mathrm{1-loop}}^{\mathrm{SU}(4),\,\mathrm{Gr}(2,4)} = -0.664140/\text{site}$ at $w_{K_3}=0$.
3. **Universal Weak-Coupling One-Loop $\frac{4}{3}$ Plaquette Duality & Pure Entropic Selection:**
   $\langle u_{K_3}\rangle_{\mathrm{1-loop}} = \frac{11(N^2-1)}{192\beta_{\mathrm{lat}}}$, $\langle u_{P_{\mathrm{tet}}}\rangle_{\mathrm{1-loop}} = \frac{11(N^2-1)}{144\beta_{\mathrm{lat}}}$, universal ratio $\frac{4}{3}$ independent of $(N, w_{K_3})$, and exact 1-loop internal-energy degeneracy $\langle u_{P_{\mathrm{tet}}}\rangle_{\mathrm{1-loop}}^{(I_N)} \equiv \langle u_{P_{\mathrm{tet}}}\rangle_{\mathrm{1-loop}}^{(\mathcal{M}_{N,m})}$.
4. **Exact $O(\beta_{\mathrm{lat}}^2)$ $\mathrm{SU}(N)$ Strong-Coupling Expansion & Negative $\mathrm{SU}(3)$ $K_4$ Baryon Sign Flip:**
   At pure $P_{\mathrm{tet}}$ ($w_{K_3}=0$), $\langle \frac{1}{3}\mathrm{Re}\,\mathrm{Tr}\,U_{K_3}\rangle$ vanishes through $O(\beta_{\mathrm{lat}}^2)$ by a simple-graph mod-3 obstruction and flips strictly negative at $O(\beta_{\mathrm{lat}}^3)$ via non-planar $K_4$ Levi-Civita baryon contractions: $\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}(T_0)\mathrm{Re}\,\mathrm{Tr}(P_1)\mathrm{Re}\,\mathrm{Tr}(P_2)\mathrm{Re}\,\mathrm{Tr}(P_3)] = -\frac{1}{72}$, giving $\langle\frac{1}{3}\mathrm{Re}\,\mathrm{Tr}\,U_{K_3}\rangle_{w_{K_3}=0}^{\mathrm{SU}(3)} = -\frac{\beta_{\mathrm{lat}}^3}{1{,}944} + O(\beta_{\mathrm{lat}}^4) < 0$.
5. **Live 4D $\mathrm{SU}(3)$ Quantum Monte Carlo Bulk Phase Diagram:**
   65 independent vectorized 13-color conflict-free $\mathrm{SU}(3)$ Metropolis chains ($L=4$ $D_4$, 128 sites, 1,536 links, exact `eigh` proposals, `max_unitarity_err = 1.11e-15`, `max_det_err = 1.14e-15`) archived in [`artifacts/cycle8_live_results.json`](artifacts/cycle8_live_results.json).

## Reproducibility

```bash
# 1. Standalone Lean 4.36.0 verification (zero dependencies, 12/12 theorems, 0 sorry)
lean lean/D4SUNQuantumColemanWeinbergAndPlaquetteDuality.lean

# 2. AST-audited zero-float SymPy certificates (10/10) + pytest (14/14)
python src/verify_zero_float.py
pytest -q tests/test_verify.py

# 3. Full live 4D SU(3) QMC & M=8..24 Coleman-Weinberg suite + vector PDF figures
python src/verify_4d_su3_qmc_and_cw.py
python src/make_figures.py
```

- Locked Lean 4.36.0 SHA-256: `b5dd8b859aa42d28bfaaa7f94c331c2b0873d362d9a2a3684558c3aed8b889a3`
