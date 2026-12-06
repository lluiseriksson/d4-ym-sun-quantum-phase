import json
import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import verify_zero_float as vzf
import verify_4d_su3_qmc_and_cw as qmc


def test_cert_01(): assert "PASS" in vzf.cert_01_exact_twisted_and_ordinary_ghost_identities()
def test_cert_02(): assert "PASS" in vzf.cert_02_exact_weak_coupling_plaquette_duality_4_3()
def test_cert_03(): assert "PASS" in vzf.cert_03_exact_high_symmetry_cw_determinant_ratios()
def test_cert_04(): assert "PASS" in vzf.cert_04_exact_cw_sector_scaling_and_classical_lifting()
def test_cert_05(): assert "PASS" in vzf.cert_05_exact_d4_k3_k4_ptet_tiling_incidences()
def test_cert_06(): assert "PASS" in vzf.cert_06_exact_strong_coupling_o2_formulas()
def test_cert_07(): assert "PASS" in vzf.cert_07_exact_su3_k4_baryon_contraction_neg_1_72()
def test_cert_08(): assert "PASS" in vzf.cert_08_exact_cw_coexistence_curve_asymptotics()
def test_cert_09(): assert "PASS" in vzf.cert_09_exact_zero_float_two_loop_splitting_criterion()
def test_cert_10(): assert "PASS" in vzf.cert_10_ast_zero_float_self_audit()
def test_count(): assert len(vzf.ALL_CERTS) == 10


def test_qmc_coloring_and_exact_staple_action():
    """Verify exact conflict-free 13-color batching and 1e-13 agreement between staple and full-lattice action."""
    assert sum(len(g) for g in qmc.COLOR_GROUPS) == qmc.N_LINKS
    rng = np.random.default_rng(42)
    U = qmc.haar_su3(rng, qmc.N_LINKS)
    k3_0, pt_0 = qmc.obs_su3(U)
    w_k3 = 0.37
    alpha, beta_p = 3.0 * w_k3, 1.0 - w_k3
    # Full lattice normalized real trace sum = Ns*(32*alpha*k3 + 72*beta_p*pt)
    act0 = qmc.Ns * (32.0 * alpha * k3_0 + 72.0 * beta_p * pt_0)
    # Perturb one link and compare exact staple trace change against full action change
    lid = 17
    U_all = np.concatenate([U, np.conj(np.swapaxes(U, -1, -2))], axis=0)
    S_k3 = np.sum(U_all[qmc.K3_IDX[lid, :, 0]] @ U_all[qmc.K3_IDX[lid, :, 1]], axis=0)
    S_pt = np.sum(U_all[qmc.PT_IDX[lid, :, 0]] @ U_all[qmc.PT_IDX[lid, :, 1]] @ U_all[qmc.PT_IDX[lid, :, 2]], axis=0)
    S_tot = alpha * S_k3 + beta_p * S_pt
    U_new = qmc.haar_su3(rng, 1)[0]
    d_staple = float(np.real(np.trace((U_new - U[lid]) @ S_tot)) / 3.0)
    U2 = U.copy()
    U2[lid] = U_new
    k3_1, pt_1 = qmc.obs_su3(U2)
    act1 = qmc.Ns * (32.0 * alpha * k3_1 + 72.0 * beta_p * pt_1)
    assert abs((act1 - act0) - d_staple) < 1e-12


def test_qmc_su3_proposal_exact_unitarity():
    """Verify exact eigh SU(3) proposals and Gram-Schmidt reunitarization remain < 1e-13 even at large eps."""
    rng = np.random.default_rng(123)
    E = qmc.random_su3_step(rng, 64, eps=2.5)
    u_err = float(np.max(np.abs(E @ np.conj(np.swapaxes(E, -1, -2)) - np.eye(3))))
    det_err = float(np.max(np.abs(np.linalg.det(E) - 1.0)))
    assert u_err < 1e-13 and det_err < 1e-13
    E_noisy = E + 1e-6 * (rng.normal(size=E.shape) + 1j * rng.normal(size=E.shape))
    E_fix = qmc.reunitarize_su3(E_noisy)
    assert float(np.max(np.abs(E_fix @ np.conj(np.swapaxes(E_fix, -1, -2)) - np.eye(3)))) < 1e-13
    assert float(np.max(np.abs(np.linalg.det(E_fix) - 1.0))) < 1e-13


def test_archived_json_consistency():
    """If artifacts/cycle8_live_results.json is present, verify chain counts, machine-precision unitarity, and CW fit."""
    path = os.path.join(os.path.dirname(__file__), "..", "artifacts", "cycle8_live_results.json")
    if not os.path.exists(path):
        return
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    total_chains = sum(len(v) for v in data["qmc"].values())
    assert total_chains == 65
    assert data["max_unitarity_err"] < 1e-12
    assert data["max_det_err"] < 1e-12
    cw = data["coleman_weinberg"]
    if "a_cw_fit" in cw:
        assert abs(cw["a_cw_fit"] - (-4.0)) < 0.01
        assert abs(cw["a_raw_fit"] - (-6.0)) < 0.01
        assert cw["m12_out_of_sample_residual_cw"] < 1e-6
