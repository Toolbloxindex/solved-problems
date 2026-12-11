#!/usr/bin/env python3
"""
Clean-room independent verification suite (v2.0) for:
  "Open-Neighborhood Clifford-Symplectic Theorems, Breuer-Hall No-Go, and
   Nonlinear sp(2) Bound-Entanglement Detection for Christandl's Complex
   PPT-Squared Conjecture in Dimension Four"

Runs under `python3 -I` (isolated mode) with numpy only.
Zero em dashes; zero shared code from prior drafts; 100% deterministic seeds
and explicit exact rational/Gaussian-rational witness matrices throughout.

Modules verified:
  1. Clifford-sp(2) basis relations, anti-automorphism tau, and exact composition Eq. (1).
  2. Adversarial stress-test of Lemma 1 (Singular-Marginal Clifford Matrix-Ball Inequality).
  3. Adversarial stress-test of Lemma 2 (Master Operator-Ball Separability Criterion),
     exact Werner separability boundary (d = 2, 3, 4, 5), and Clifford vs Gurvits-Barnum.
  4. Theorem C verification across all three cases (birank <= 4 and local rank <= 3).
  5. DPS-2 analytic inverse (L L^*)^{-1}, 4-block ADMM solver calibration, and
     Hildebrand (2007) exact 4x4 absolute-PPT LMI verification.
  6. Explicit pinned Gaussian-rational separation certificates for Theorems A and B
     (strictly beating Tomar 2026, Gurvits-Barnum, and Hildebrand's 4x4 absolute-PPT LMI).
  7. Canonical 4x4 PPT benchmarks and exact closed-form ratios for Horodecki_Pbit_R8.
  8. Exact rank-1-output structural blind spot of Theorem B (Delta_1(T) = 0).
  9. Explicit pinned falsification witnesses (exact integer 2+2 block-upper-triangular
     Schur-complement cross-block NPT witness + deterministic 3x4 rank-5 2D slices).
 10. Theorem D: Universal m-dimensional reduction-map PPT matrix-ball inequality,
     5-line qubit-wire PPT^2 corollary (m = 2), and universal d = 4 bound S_F + S_E <= 3 F_0.
 11. Theorem E: One-sided open-neighborhood x arbitrary PPT partner (Theorem A+) and
     complementary dual pure-(C I_4 + sp(2)) Theorem A'.
 12. Theorem F: Cartan-deflated operator-ball criterion and exact closed-form resolution
     of Horodecki_Pbit_R8^2 in Sep (exact Lemma 2 ratio = 1).
 13. Theorem G: Universal Breuer-Hall complete-positivity and O(5)-rotated witness no-go
     theorem for all M_{d_1} -> M_m -> M_4 PPT compositions.
 14. Theorem H: Nonlinear sp(2) matrix-ball separability criterion S_E(T) <= 2 F_0(T) and
     zero-float exact rational LDL^T certification of the embedded 16x16 Z[i] witness C_int.
"""

from __future__ import annotations

import sys
from fractions import Fraction
import numpy as np
from numpy.linalg import eigh, svd, norm, inv, matrix_rank

ASSERTION_COUNT = 0


def check(cond: bool, msg: str) -> None:
    global ASSERTION_COUNT
    if not cond:
        raise AssertionError(f"VERIFICATION FAILURE: {msg}")
    ASSERTION_COUNT += 1


# ===========================================================================
# Basic linear-algebra primitives
# ===========================================================================
I2 = np.eye(2, dtype=complex)
SX = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
SY = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
SZ = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
I4 = np.eye(4, dtype=complex)

GAMMAS = [
    np.kron(SX, I2),
    np.kron(SY, I2),
    np.kron(SZ, SX),
    np.kron(SZ, SY),
    np.kron(SZ, SZ),
]
V_SYMP = np.kron(SX, SY)
LS = [-1.0j * (GAMMAS[i] @ GAMMAS[j]) for i in range(5) for j in range(i + 1, 5)]
BASIS_16 = [I4] + GAMMAS + LS


def tau_map(Y: np.ndarray) -> np.ndarray:
    return V_SYMP.conj().T @ Y.T @ V_SYMP


def ptB(X: np.ndarray, dA: int = 4, dB: int = 4) -> np.ndarray:
    return X.reshape(dA, dB, dA, dB).transpose(0, 3, 2, 1).reshape(dA * dB, dA * dB)


def ptA(X: np.ndarray, dA: int = 4, dB: int = 4) -> np.ndarray:
    return X.reshape(dA, dB, dA, dB).transpose(2, 1, 0, 3).reshape(dA * dB, dA * dB)


def trB(X: np.ndarray, dA: int = 4, dB: int = 4) -> np.ndarray:
    return np.trace(X.reshape(dA, dB, dA, dB), axis1=1, axis2=3)


def trA(X: np.ndarray, dA: int = 4, dB: int = 4) -> np.ndarray:
    return np.trace(X.reshape(dA, dB, dA, dB), axis1=0, axis2=2)


def choi_compose(C2: np.ndarray, C1: np.ndarray, d1: int = 4, dm: int = 4, d2: int = 4) -> np.ndarray:
    T1 = C1.reshape(d1, dm, d1, dm)
    T2 = C2.reshape(dm, d2, dm, d2)
    return np.einsum("irjs,rasb->iajb", T1, T2).reshape(d1 * d2, d1 * d2)


def apply_choi(C: np.ndarray, X: np.ndarray, d_in: int = 4, d_out: int = 4) -> np.ndarray:
    return np.einsum("ij,iajb->ab", X, C.reshape(d_in, d_out, d_in, d_out))


def min_eig(M: np.ndarray) -> float:
    return float(eigh(0.5 * (M + M.conj().T))[0][0])


def max_eig(M: np.ndarray) -> float:
    return float(eigh(0.5 * (M + M.conj().T))[0][-1])


def proj_psd(M: np.ndarray) -> np.ndarray:
    vals, vecs = eigh(0.5 * (M + M.conj().T))
    return (vecs * np.maximum(vals, 0.0)) @ vecs.conj().T


def psd_pinv(M: np.ndarray, tol: float = 1e-11) -> np.ndarray:
    vals, vecs = eigh(0.5 * (M + M.conj().T))
    thresh = tol * max(1.0, float(vals.max()))
    iv = np.zeros_like(vals)
    mask = vals > thresh
    iv[mask] = 1.0 / vals[mask]
    return (vecs * iv) @ vecs.conj().T


def psd_inv_sqrt(M: np.ndarray, tol: float = 1e-11) -> np.ndarray:
    vals, vecs = eigh(0.5 * (M + M.conj().T))
    thresh = tol * max(1.0, float(vals.max()))
    iv = np.zeros_like(vals)
    mask = vals > thresh
    iv[mask] = 1.0 / np.sqrt(vals[mask])
    return (vecs * iv) @ vecs.conj().T


def ccnr_norm(rho: np.ndarray, dA: int = 4, dB: int = 4) -> float:
    R = rho.reshape(dA, dB, dA, dB).transpose(0, 2, 1, 3).reshape(dA * dA, dB * dB)
    return float(np.sum(svd(R, compute_uv=False)))


def op_schmidt_rank(rho: np.ndarray, dA: int = 4, dB: int = 4, tol: float = 1e-12) -> int:
    R = rho.reshape(dA, dB, dA, dB).transpose(0, 2, 1, 3).reshape(dA * dA, dB * dB)
    return int(np.sum(svd(R, compute_uv=False) > tol))


def cmc_val(rho: np.ndarray, dA: int = 4, dB: int = 4) -> float:
    rho_n = rho / np.real(np.trace(rho))
    rA = trB(rho_n, dA, dB)
    rB = trA(rho_n, dA, dB)
    diff = rho_n - np.kron(rA, rB)
    term = max(0.0, (1.0 - float(np.real(np.trace(rA @ rA)))) * (1.0 - float(np.real(np.trace(rB @ rB)))))
    return ccnr_norm(diff, dA, dB) - float(np.sqrt(term))


def sinkhorn_normalize(C: np.ndarray, max_iter: int = 300, tol: float = 1e-13) -> np.ndarray:
    X = 0.5 * (C + C.conj().T)
    X = X / np.real(np.trace(X))
    for _ in range(max_iter):
        Ainv = psd_inv_sqrt(trB(X, 4, 4)) * 0.5
        X = np.kron(Ainv, I4) @ X @ np.kron(Ainv, I4).conj().T
        Binv = psd_inv_sqrt(trA(X, 4, 4)) * 0.5
        X = np.kron(I4, Binv) @ X @ np.kron(I4, Binv).conj().T
        X = 0.5 * (X + X.conj().T)
        X = X / np.real(np.trace(X))
        if norm(trB(X, 4, 4) - I4 / 4.0) < tol and norm(trA(X, 4, 4) - I4 / 4.0) < tol:
            break
    return X


def hildebrand_4x4_abs_ppt(rho: np.ndarray) -> tuple[float, float, float]:
    """Exact Hildebrand (2007, PRA 76, 052325) 4x4 absolute-PPT LMI matrices L1, L2."""
    x = np.sort(eigh(0.5 * (rho + rho.conj().T))[0])[::-1]
    L1 = np.array([
        [2 * x[15], x[14] - x[0], x[12] - x[1], x[9] - x[2]],
        [x[14] - x[0], 2 * x[13], x[11] - x[3], x[8] - x[4]],
        [x[12] - x[1], x[11] - x[3], 2 * x[10], x[7] - x[5]],
        [x[9] - x[2], x[8] - x[4], x[7] - x[5], 2 * x[6]],
    ], dtype=float)
    L2 = np.array([
        [2 * x[15], x[14] - x[0], x[12] - x[1], x[10] - x[2]],
        [x[14] - x[0], 2 * x[13], x[11] - x[3], x[8] - x[4]],
        [x[12] - x[1], x[11] - x[3], 2 * x[9], x[7] - x[5]],
        [x[10] - x[2], x[8] - x[4], x[7] - x[5], 2 * x[6]],
    ], dtype=float)
    l1, l2 = min_eig(L1), min_eig(L2)
    return min(l1, l2), l1, l2


def breuer_hall_witness_4x4() -> np.ndarray:
    W = np.zeros((16, 16), dtype=complex)
    for i in range(4):
        for j in range(4):
            Eij = np.zeros((4, 4), dtype=complex)
            Eij[i, j] = 1.0
            W[i * 4:(i + 1) * 4, j * 4:(j + 1) * 4] = np.trace(Eij) * I4 - Eij - V_SYMP.conj().T @ Eij.T @ V_SYMP
    return W


def choi_witness_3x3() -> np.ndarray:
    W = np.zeros((9, 9), dtype=complex)
    for i in range(3):
        for j in range(3):
            Eij = np.zeros((3, 3), dtype=complex)
            Eij[i, j] = 1.0
            out = -Eij.copy()
            if i == j:
                out[i, i] += 2.0
                out[(i - 1) % 3, (i - 1) % 3] += 1.0
            W[i * 3:(i + 1) * 3, j * 3:(j + 1) * 3] = out
    return W


W_BH = breuer_hall_witness_4x4()
W_CHOI = choi_witness_3x3()


def clifford_metrics(C1: np.ndarray, C2: np.ndarray, T: np.ndarray = I4) -> dict:
    Tinv = inv(T)
    C1t = np.kron(I4, Tinv) @ C1 @ np.kron(I4, Tinv).conj().T
    C2t = np.kron(T.T, I4) @ C2 @ np.kron(T.T, I4).conj().T
    F0 = trB(C1t, 4, 4)
    Fs = [trB(C1t @ np.kron(I4, g), 4, 4) for g in GAMMAS]
    Es = [trB(C1t @ np.kron(I4, L), 4, 4) for L in LS]
    G0 = trA(C2t, 4, 4)
    Gs = [apply_choi(C2t, g, 4, 4) for g in GAMMAS]
    Hs = [apply_choi(C2t, L, 4, 4) for L in LS]
    F0p = psd_pinv(F0)
    G0p = psd_pinv(G0)
    SF = sum(Fk @ F0p @ Fk for Fk in Fs)
    SE = sum(Ea @ F0p @ Ea for Ea in Es)
    SG = sum(Gk @ G0p @ Gk for Gk in Gs)
    SH = sum(Ha @ G0p @ Ha for Ha in Hs)
    D1 = 0.5 * ((F0 - SF) + (F0 - SF).conj().T)
    D2 = 0.5 * ((G0 - SG) + (G0 - SG).conj().T)

    def rel_ratio(S: np.ndarray, D: np.ndarray) -> float:
        if norm(S) < 1e-13:
            return 0.0
        vals, vecs = eigh(D)
        thresh = 1e-11 * max(1.0, float(vals.max()))
        ker = vecs[:, vals <= thresh]
        if ker.shape[1] > 0 and norm(S @ ker) > 1e-9 * max(1.0, norm(S)):
            return float("inf")
        Dh = psd_inv_sqrt(D, tol=1e-11)
        return max(0.0, max_eig(Dh @ S @ Dh))

    mu1 = rel_ratio(SE, D1)
    mu2 = rel_ratio(SH, D2)
    prod = 0.0 if (mu1 == 0.0 or mu2 == 0.0) else mu1 * mu2
    return {
        "F0": F0, "G0": G0, "SF": SF, "SE": SE, "SG": SG, "SH": SH,
        "D1": D1, "D2": D2, "mu1": mu1, "mu2": mu2, "prod": prod,
        "max_Ea_F": max(float(norm(Ea)) for Ea in Es),
        "SE_F": float(norm(SE)), "SH_F": float(norm(SH)),
    }


def lemma2_direct_ratio(rho_sink: np.ndarray) -> tuple[float, float]:
    B16_n = [b / 2.0 for b in BASIS_16]
    D = 16.0 * rho_sink - np.eye(16)
    M = np.array(
        [[float(np.real(np.trace(D @ np.kron(B16_n[a + 1], B16_n[b + 1])))) for b in range(15)] for a in range(15)],
        dtype=float,
    )
    U, s, Vt = svd(M)
    SA = np.zeros((4, 4), dtype=complex)
    SB = np.zeros((4, 4), dtype=complex)
    for j in range(15):
        if s[j] < 1e-14:
            continue
        Xj = sum(U[a, j] * B16_n[a + 1] for a in range(15))
        Yj = sum(Vt[j, b] * B16_n[b + 1] for b in range(15))
        SA += s[j] * (Xj @ Xj)
        SB += s[j] * (Yj @ Yj)
    l2_ratio = float(np.sqrt(max_eig(SA) * max_eig(SB)))
    gb_ratio = float(np.sqrt((15.0 / 16.0) * float(np.sum(s ** 2))))
    return l2_ratio, gb_ratio


# ===========================================================================
# DPS-2 bosonic isometry & rigorous 4-block ADMM solver
# ===========================================================================
def build_v_sym() -> np.ndarray:
    cols = []
    for i in range(4):
        for j in range(i, 4):
            v = np.zeros(16, dtype=complex)
            if i == j:
                v[i * 4 + i] = 1.0
            else:
                v[i * 4 + j] = 1.0 / np.sqrt(2.0)
                v[j * 4 + i] = 1.0 / np.sqrt(2.0)
            cols.append(v)
    return np.column_stack(cols)


V_SYM = build_v_sym()
IV_SYM = np.kron(I4, V_SYM)


def L_map(X40: np.ndarray) -> np.ndarray:
    Y64 = IV_SYM @ X40 @ IV_SYM.conj().T
    return np.trace(Y64.reshape(16, 4, 16, 4), axis1=1, axis2=3)


def L_adj(M16: np.ndarray) -> np.ndarray:
    return IV_SYM.conj().T @ np.kron(M16, I4) @ IV_SYM


def LL_adj_inv(M16: np.ndarray) -> np.ndarray:
    return (2.0 / 3.0) * M16 - (1.0 / 15.0) * np.kron(trB(M16, 4, 4), I4)


def ptA_40(X40: np.ndarray) -> np.ndarray:
    return X40.reshape(4, 10, 4, 10).transpose(2, 1, 0, 3).reshape(40, 40)


def ptB2_64(Y64: np.ndarray) -> np.ndarray:
    return Y64.reshape(16, 4, 16, 4).transpose(0, 3, 2, 1).reshape(64, 64)


def dps2_solve(rho16: np.ndarray, max_iter: int = 400, tol: float = 1e-9, check_every: int = 50):
    rho = 0.5 * (rho16 + rho16.conj().T)
    rho = rho / np.real(np.trace(rho))
    Z = L_adj(LL_adj_inv(rho))
    U1 = np.zeros((40, 40), dtype=complex)
    U2 = np.zeros((40, 40), dtype=complex)
    U3 = np.zeros((40, 40), dtype=complex)
    U4 = np.zeros((64, 64), dtype=complex)
    best_res = float("inf")
    best_w = 0.0
    best_W = None

    for it in range(1, max_iter + 1):
        X1 = proj_psd(Z - U1)
        X2 = ptA_40(proj_psd(ptA_40(Z - U2)))
        diff3 = L_map(Z - U3) - rho
        X3 = (Z - U3) - L_adj(LL_adj_inv(diff3))
        YZ = IV_SYM @ Z @ IV_SYM.conj().T
        Y4 = ptB2_64(proj_psd(ptB2_64(YZ - U4)))

        Z_new = 0.25 * ((X1 + U1) + (X2 + U2) + (X3 + U3) + IV_SYM.conj().T @ (Y4 + U4) @ IV_SYM)
        Z_new = 0.5 * (Z_new + Z_new.conj().T)

        U1 += X1 - Z_new
        U2 += X2 - Z_new
        U3 += X3 - Z_new
        U4 += Y4 - IV_SYM @ Z_new @ IV_SYM.conj().T
        Z = Z_new

        if it % check_every == 0 or it == max_iter:
            res = max(
                float(norm(X1 - Z)),
                float(norm(X2 - Z)),
                float(norm(X3 - Z)),
                float(norm(Y4 - IV_SYM @ Z @ IV_SYM.conj().T)),
                float(norm(L_map(X1) - rho)),
            )
            best_res = min(best_res, res)
            if res < tol:
                return "FEASIBLE", res, 0.0, it, None

            M1 = proj_psd(U1)
            M2 = ptA_40(proj_psd(ptA_40(U2)))
            N4 = ptB2_64(proj_psd(ptB2_64(U4)))
            M40 = M1 + M2 + IV_SYM.conj().T @ N4 @ IV_SYM
            W_cand = LL_adj_inv(L_map(-U3))
            W_cand = 0.5 * (W_cand + W_cand.conj().T)
            slack_min = min_eig(L_adj(W_cand) - M40)
            eps = max(0.0, -slack_min)
            W_shift = W_cand + eps * np.eye(16)
            nrm = float(norm(W_shift))
            if nrm > 1e-15:
                W_rig = W_shift / nrm
                val = float(np.real(np.trace(W_rig @ rho)))
                if val < best_w:
                    best_w = val
                    best_W = W_rig
                if val < -1e-6:
                    return "ENTANGLED_CERTIFIED", res, val, it, W_rig

    return "INCONCLUSIVE", best_res, best_w, max_iter, best_W


# ===========================================================================
# Canonical PPT benchmark states
# ===========================================================================
def build_rho_pv() -> np.ndarray:
    return (1.0 / 16.0) * (np.eye(16, dtype=complex) + (1.0 / 3.0) * sum(np.kron(g, g) for g in GAMMAS))


def build_horodecki_pbit() -> np.ndarray:
    U4 = np.diag([1.0, 0.0, 0.0, -1.0]).astype(complex)
    U4[1, 2] = 1.0
    U4[2, 1] = 1.0
    p = 2.0 - np.sqrt(2.0)
    M = np.zeros((16, 16), dtype=complex)
    M[0:4, 0:4] = (p / 2.0) * (np.eye(4) / 4.0)
    M[12:16, 12:16] = (p / 2.0) * (np.eye(4) / 4.0)
    M[0:4, 12:16] = (p / 2.0) * (U4 / 4.0)
    M[12:16, 0:4] = (p / 2.0) * (U4.conj().T / 4.0)
    P03 = np.diag([1.0, 0.0, 0.0, 1.0]) / 2.0
    M[4:8, 4:8] = ((1.0 - p) / 2.0) * P03
    M[8:12, 8:12] = ((1.0 - p) / 2.0) * P03
    T = M.reshape(2, 2, 2, 2, 2, 2, 2, 2).transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(16, 16)
    return 0.5 * (T + T.conj().T)


def build_tiles_3x3_embedded() -> np.ndarray:
    def ket(v):
        arr = np.array(v, dtype=complex)
        return arr / norm(arr)

    tiles = [
        np.kron(ket([1, 0, 0]), ket([1, -1, 0])),
        np.kron(ket([0, 0, 1]), ket([0, 1, -1])),
        np.kron(ket([1, -1, 0]), ket([0, 0, 1])),
        np.kron(ket([0, 1, -1]), ket([1, 0, 0])),
        np.kron(ket([1, 1, 1]), ket([1, 1, 1])),
    ]
    P3 = (np.eye(9, dtype=complex) - sum(np.outer(v, v.conj()) for v in tiles)) / 4.0
    emb = np.zeros((16, 9), dtype=complex)
    for i in range(3):
        for j in range(3):
            emb[i * 4 + j, i * 3 + j] = 1.0
    return emb @ P3 @ emb.conj().T


def build_horodecki_2x4_embedded(b: float = 0.4) -> np.ndarray:
    rho8 = np.zeros((8, 8), dtype=complex)
    rho8[0, 0] = rho8[1, 1] = rho8[2, 2] = rho8[3, 3] = b
    rho8[5, 5] = rho8[6, 6] = b
    rho8[4, 4] = rho8[7, 7] = (1.0 + b) / 2.0
    rho8[4, 7] = rho8[7, 4] = np.sqrt(1.0 - b * b) / 2.0
    rho8[0, 5] = rho8[5, 0] = b
    rho8[1, 6] = rho8[6, 1] = b
    rho8[2, 7] = rho8[7, 2] = b
    rho8 /= np.trace(rho8)
    rho16 = np.zeros((16, 16), dtype=complex)
    rho16[:8, :8] = rho8
    return rho16


# ===========================================================================
# Module 1: Clifford-sp(2) algebra & exact composition Eq. (1)
# ===========================================================================
def run_module_1(rng: np.random.Generator) -> None:
    print("=== MODULE 1: CLIFFORD-sp(2) ALGEBRA & COMPOSITION EQ. (1) ===")
    max_ac = 0.0
    for i in range(5):
        check(norm(GAMMAS[i] - GAMMAS[i].conj().T) < 1e-15, f"gamma_{i+1} Hermitian")
        check(norm(GAMMAS[i] @ GAMMAS[i] - I4) < 1e-15, f"gamma_{i+1}^2 = I4")
        for j in range(5):
            if i != j:
                max_ac = max(max_ac, float(norm(GAMMAS[i] @ GAMMAS[j] + GAMMAS[j] @ GAMMAS[i])))
    check(max_ac < 1e-15, f"anticommutation err {max_ac}")
    prod5 = GAMMAS[0] @ GAMMAS[1] @ GAMMAS[2] @ GAMMAS[3] @ GAMMAS[4]
    check(norm(prod5 + I4) < 1e-15, "gamma_1..gamma_5 = -I4")
    check(norm(V_SYMP.T + V_SYMP) < 1e-15, "V^T = -V")
    check(norm(V_SYMP.conj().T @ V_SYMP - I4) < 1e-15, "V unitary")

    gram = np.array([[np.trace(Ba @ Bb) for Bb in BASIS_16] for Ba in BASIS_16])
    gram_err = float(norm(gram - 4.0 * np.eye(16)))
    check(gram_err < 1e-14, f"Gram err {gram_err}")
    tau_g_err = max(float(norm(tau_map(g) - g)) for g in GAMMAS)
    tau_L_err = max(float(norm(tau_map(L) + L)) for L in LS)
    gT_err = max(float(norm(g.T - V_SYMP @ g @ V_SYMP.conj().T)) for g in GAMMAS)
    LT_err = max(float(norm(L.T + V_SYMP @ L @ V_SYMP.conj().T)) for L in LS)
    check(max(tau_g_err, tau_L_err, gT_err, LT_err) < 1e-14, "tau/transpose identities")

    max_c1_err = max_c2_err = max_eq1_err = 0.0
    n_pairs = 0
    for d1, d2 in [(4, 4), (2, 5), (3, 4), (5, 3), (1, 4), (4, 1)]:
        for _ in range(10):
            r1 = int(rng.integers(1, d1 * 4 + 1))
            r2 = int(rng.integers(1, 4 * d2 + 1))
            Z1 = rng.standard_normal((d1 * 4, r1)) + 1j * rng.standard_normal((d1 * 4, r1))
            Z2 = rng.standard_normal((4 * d2, r2)) + 1j * rng.standard_normal((4 * d2, r2))
            C1 = Z1 @ Z1.conj().T
            C2 = Z2 @ Z2.conj().T
            T = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
            Tinv = inv(T)
            C1t = np.kron(np.eye(d1), Tinv) @ C1 @ np.kron(np.eye(d1), Tinv).conj().T
            C2t = np.kron(T.T, np.eye(d2)) @ C2 @ np.kron(T.T, np.eye(d2)).conj().T

            F0 = trB(C1t, d1, 4)
            Fs = [trB(C1t @ np.kron(np.eye(d1), g), d1, 4) for g in GAMMAS]
            Es = [trB(C1t @ np.kron(np.eye(d1), L), d1, 4) for L in LS]
            G0 = trA(C2t, 4, d2)
            Gs = [apply_choi(C2t, g, 4, d2) for g in GAMMAS]
            Hs = [apply_choi(C2t, L, 4, d2) for L in LS]

            C1_rec = 0.25 * (
                np.kron(F0, I4)
                + sum(np.kron(Fk, g) for Fk, g in zip(Fs, GAMMAS))
                + sum(np.kron(Ea, L) for Ea, L in zip(Es, LS))
            )
            C2_rec = 0.25 * (
                np.kron(I4, G0)
                + sum(np.kron(g.T, Gk) for Gk, g in zip(Gs, GAMMAS))
                + sum(np.kron(L.T, Ha) for Ha, L in zip(Hs, LS))
            )
            C12_dir = choi_compose(C2, C1, d1, 4, d2)
            C12_eq1 = 0.25 * (
                np.kron(F0, G0)
                + sum(np.kron(Fk, Gk) for Fk, Gk in zip(Fs, Gs))
                + sum(np.kron(Ea, Ha) for Ea, Ha in zip(Es, Hs))
            )
            max_c1_err = max(max_c1_err, float(norm(C1t - C1_rec) / max(1.0, norm(C1t))))
            max_c2_err = max(max_c2_err, float(norm(C2t - C2_rec) / max(1.0, norm(C2t))))
            max_eq1_err = max(max_eq1_err, float(norm(C12_dir - C12_eq1) / max(1.0, norm(C12_dir))))
            n_pairs += 1
    check(max_c1_err < 1e-12 and max_c2_err < 1e-12 and max_eq1_err < 1e-12, "Eq. (1) errors")
    print(f"  Basis Gram err={gram_err:.2e}, tau/T errs=({tau_g_err:.1e},{tau_L_err:.1e},{gT_err:.1e},{LT_err:.1e})")
    print(f"  {n_pairs} gauged rectangular pairs: max rel err C1={max_c1_err:.2e}, C2={max_c2_err:.2e}, Eq.(1)={max_eq1_err:.2e}")


# ===========================================================================
# Module 2: Adversarial stress-test of Lemma 1
# ===========================================================================
def run_module_2(rng: np.random.Generator) -> None:
    print("\n=== MODULE 2: ADVERSARIAL STRESS-TEST OF LEMMA 1 ===")

    def spin_proj_psd(rho: np.ndarray, d: int) -> np.ndarray:
        IV = np.kron(np.eye(d), V_SYMP)
        rs = 0.5 * (rho + IV.conj().T @ ptB(rho, d, 4) @ IV)
        rs = 0.5 * (rs + rs.conj().T)
        lm = min_eig(rs)
        if lm < 0.0:
            rs = rs + (-lm + 1e-12) * np.eye(4 * d)
        return rs

    worst_eig = -float("inf")
    max_ratio = 0.0
    max_ker = 0.0
    n_tests = 0

    for d in [1, 2, 3, 4, 5]:
        for mode in ["full", "singular", "boundary_prod", "ill_cond", "boundary_push"]:
            n_trials = 120 if d <= 4 else 40
            for _ in range(n_trials):
                if mode == "full":
                    r = int(rng.integers(1, 4 * d + 1))
                    Z = rng.standard_normal((4 * d, r)) + 1j * rng.standard_normal((4 * d, r))
                    rho = spin_proj_psd(Z @ Z.conj().T, d)
                elif mode == "singular":
                    r0 = int(rng.integers(0, d))
                    if r0 == 0:
                        rho = np.zeros((4 * d, 4 * d), dtype=complex)
                    else:
                        Q, _ = np.linalg.qr(rng.standard_normal((d, r0)) + 1j * rng.standard_normal((d, r0)))
                        rc = int(rng.integers(1, 4 * r0 + 1))
                        Z = rng.standard_normal((4 * r0, rc)) + 1j * rng.standard_normal((4 * r0, rc))
                        rho_sub = spin_proj_psd(Z @ Z.conj().T, r0)
                        rho = np.kron(Q, I4) @ rho_sub @ np.kron(Q, I4).conj().T
                elif mode == "boundary_prod":
                    a = rng.standard_normal(d) + 1j * rng.standard_normal(d)
                    b = rng.standard_normal(4) + 1j * rng.standard_normal(4)
                    raw = np.kron(np.outer(a, a.conj()), np.outer(b, b.conj()))
                    IV = np.kron(np.eye(d), V_SYMP)
                    rho = 0.5 * (raw + IV.conj().T @ ptB(raw, d, 4) @ IV)
                elif mode == "ill_cond":
                    scales = 10.0 ** rng.uniform(-2.5, 2.5, size=d)
                    U, _ = np.linalg.qr(rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)))
                    D = U @ np.diag(scales) @ U.conj().T
                    Z = rng.standard_normal((4 * d, 2 * d)) + 1j * rng.standard_normal((4 * d, 2 * d))
                    rho = np.kron(D, I4) @ spin_proj_psd(Z @ Z.conj().T, d) @ np.kron(D, I4).conj().T
                else:
                    r0 = int(rng.integers(1, d + 1))
                    Q, _ = np.linalg.qr(rng.standard_normal((d, r0)) + 1j * rng.standard_normal((d, r0)))
                    A = rng.standard_normal((r0, r0)) + 1j * rng.standard_normal((r0, r0))
                    F0_sub = A @ A.conj().T + 0.01 * np.eye(r0)
                    Fks_sub = []
                    for _k in range(5):
                        M = rng.standard_normal((r0, r0)) + 1j * rng.standard_normal((r0, r0))
                        Fks_sub.append(0.5 * (M + M.conj().T))
                    Fh = psd_inv_sqrt(F0_sub)
                    H = sum(np.kron(Fh @ Fk @ Fh, g) for Fk, g in zip(Fks_sub, GAMMAS))
                    lm = min_eig(H)
                    sc = (-1.0 / lm) if lm < -1e-12 else 0.0
                    rho_sub = np.kron(F0_sub, I4) + sc * sum(np.kron(Fk, g) for Fk, g in zip(Fks_sub, GAMMAS))
                    rho = np.kron(Q, I4) @ rho_sub @ np.kron(Q, I4).conj().T

                F0 = 0.25 * trB(rho, d, 4)
                Fs = [0.25 * trB(rho @ np.kron(np.eye(d), g), d, 4) for g in GAMMAS]
                vals0, vecs0 = eigh(0.5 * (F0 + F0.conj().T))
                tol0 = 1e-12 * max(1.0, float(vals0.max()))
                ker = vecs0[:, vals0 <= tol0]
                if ker.shape[1] > 0:
                    for Fk in Fs:
                        max_ker = max(max_ker, float(norm(Fk @ ker) / max(1.0, norm(F0))))
                F0p = psd_pinv(F0, tol=1e-12)
                SF = sum(Fk @ F0p @ Fk for Fk in Fs)
                me = max_eig(SF - F0) / max(1.0, float(norm(F0)))
                worst_eig = max(worst_eig, me)
                if norm(F0) > 1e-12:
                    Fh = psd_inv_sqrt(F0, tol=1e-12)
                    max_ratio = max(max_ratio, max_eig(Fh @ SF @ Fh))
                n_tests += 1

    check(max_ker < 1e-11, f"Lemma 1 kernel inclusion err {max_ker}")
    check(worst_eig < 1e-11, f"Lemma 1 Loewner violation {worst_eig}")
    check(abs(max_ratio - 1.0) < 1e-10, f"Lemma 1 sharpness {max_ratio}")
    print(f"  Tested {n_tests} adversarial Lemma 1 instances (d=1..5, incl. singular & boundary).")
    print(f"  max kernel err={max_ker:.2e}, max eig(S_F - F_0)/||F_0||={worst_eig:.3e}, max ratio={max_ratio:.10f}")


# ===========================================================================
# Module 3: Adversarial stress-test of Lemma 2 + Werner & Clifford sharpness
# ===========================================================================
def run_module_3(rng: np.random.Generator) -> None:
    print("\n=== MODULE 3: LEMMA 2 BOUNDARY TESTS, WITNESS ATTACKS, WERNER & CLIFFORD ===")
    min_psd = min_ppt = min_choi = min_bh = float("inf")
    max_ccnr = max_cmc = -float("inf")
    n_tests = 0

    for dA, dB in [(2, 2), (2, 3), (3, 3), (2, 4), (4, 4)]:
        for m in [1, 3, 5, 10, 15, 20]:
            for trial in range(25):
                rA = dA if trial < 15 else int(rng.integers(1, dA + 1))
                rB = dB if trial < 15 else int(rng.integers(1, dB + 1))
                QA, _ = np.linalg.qr(rng.standard_normal((dA, rA)) + 1j * rng.standard_normal((dA, rA)))
                QB, _ = np.linalg.qr(rng.standard_normal((dB, rB)) + 1j * rng.standard_normal((dB, rB)))
                ZA = rng.standard_normal((rA, rA)) + 1j * rng.standard_normal((rA, rA))
                ZB = rng.standard_normal((rB, rB)) + 1j * rng.standard_normal((rB, rB))
                Ph = ZA @ ZA.conj().T + 0.05 * np.eye(rA)
                Qh = ZB @ ZB.conj().T + 0.05 * np.eye(rB)
                P = QA @ Ph @ QA.conj().T
                Q = QB @ Qh @ QB.conj().T
                Ats = [0.5 * (X + X.conj().T) for X in [rng.standard_normal((rA, rA)) + 1j * rng.standard_normal((rA, rA)) for _ in range(m)]]
                Bts = [0.5 * (Y + Y.conj().T) for Y in [rng.standard_normal((rB, rB)) + 1j * rng.standard_normal((rB, rB)) for _ in range(m)]]
                alpha = 10.0 ** rng.uniform(-2, 2)
                beta = 1.0 / alpha
                lA = max_eig(sum(A @ A for A in Ats))
                lB = max_eig(sum(B @ B for B in Bts))
                Ats = [np.sqrt(alpha / lA) * A for A in Ats]
                Bts = [np.sqrt(beta / lB) * B for B in Bts]
                vP, uP = eigh(0.5 * (Ph + Ph.conj().T))
                Ph_sq = (uP * np.sqrt(vP)) @ uP.conj().T
                vQ, uQ = eigh(0.5 * (Qh + Qh.conj().T))
                Qh_sq = (uQ * np.sqrt(vQ)) @ uQ.conj().T
                As = [QA @ Ph_sq @ At @ Ph_sq @ QA.conj().T for At in Ats]
                Bs = [QB @ Qh_sq @ Bt @ Qh_sq @ QB.conj().T for Bt in Bts]
                W = np.kron(P, Q) + sum(np.kron(A, B) for A, B in zip(As, Bs))
                W = 0.5 * (W + W.conj().T)
                scale_pq = float(norm(P) * norm(Q))
                trW = float(np.real(np.trace(W)))
                if trW <= 1e-12 * scale_pq:
                    # Exact W = 0 boundary (e.g. rA = rB = m = 1 with At_1 Bt_1 = -1)
                    check(float(norm(W)) < 1e-11 * scale_pq, f"Exact W=0 boundary norm {norm(W)}")
                    n_tests += 1
                    continue
                Wn = W / trW

                min_psd = min(min_psd, min_eig(Wn))
                min_ppt = min(min_ppt, min_eig(ptB(Wn, dA, dB)))
                max_ccnr = max(max_ccnr, ccnr_norm(Wn, dA, dB))
                max_cmc = max(max_cmc, cmc_val(Wn, dA, dB))
                if (dA, dB) == (3, 3):
                    U1, _ = np.linalg.qr(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
                    U2, _ = np.linalg.qr(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
                    U12 = np.kron(U1, U2)
                    min_choi = min(min_choi, float(np.real(np.trace((U12 @ W_CHOI @ U12.conj().T) @ Wn))))
                if (dA, dB) == (4, 4):
                    U1, _ = np.linalg.qr(rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4)))
                    U2, _ = np.linalg.qr(rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4)))
                    U12 = np.kron(U1, U2)
                    min_bh = min(min_bh, float(np.real(np.trace((U12 @ W_BH @ U12.conj().T) @ Wn))))
                n_tests += 1

    check(min_psd > -1e-12 and min_ppt > -1e-12, f"Lemma 2 PSD/PPT ({min_psd}, {min_ppt})")
    check(max_ccnr <= 1.0 + 1e-11 and max_cmc <= 1e-11, f"Lemma 2 CCNR/CMC ({max_ccnr}, {max_cmc})")
    check(min_choi >= -1e-11 and min_bh >= -1e-11, f"Lemma 2 witnesses ({min_choi}, {min_bh})")
    print(f"  {n_tests} boundary instances: min_eig={min_psd:.2e}, min_PT={min_ppt:.2e}, max_CCNR={max_ccnr:.6f}, max_CMC={max_cmc:.2e}")
    print(f"  Random local-unitary witnesses: min Tr(W_Choi W)={min_choi:.6f}, min Tr(W_BH W)={min_bh:.6f}")

    # Gradient witness attack on Lemma 2
    def attack(W_ew: np.ndarray, d: int, m: int, steps: int = 300, lr: float = 0.15) -> float:
        Ats = [0.5 * (X + X.conj().T) for X in [rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)) for _ in range(m)]]
        Bts = [0.5 * (X + X.conj().T) for X in [rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)) for _ in range(m)]]

        def proj(Ms):
            lm = max_eig(sum(M @ M for M in Ms))
            return [M / np.sqrt(lm) for M in Ms] if lm > 1.0 else Ms

        Ats, Bts = proj(Ats), proj(Bts)
        best = float("inf")
        for step in range(steps):
            W = np.eye(d * d, dtype=complex) + sum(np.kron(A, B) for A, B in zip(Ats, Bts))
            best = min(best, float(np.real(np.trace(W_ew @ W))))
            eta = lr / (1.0 + 0.01 * step)
            gAs, gBs = [], []
            for A, B in zip(Ats, Bts):
                gA = trB(W_ew @ np.kron(np.eye(d), B), d, d)
                gB = trA(W_ew @ np.kron(A, np.eye(d)), d, d)
                gAs.append(0.5 * (gA + gA.conj().T))
                gBs.append(0.5 * (gB + gB.conj().T))
            Ats = proj([A - eta * gA for A, gA in zip(Ats, gAs)])
            Bts = proj([B - eta * gB for B, gB in zip(Bts, gBs)])
        return best

    for name, W_ew, d in [("Choi_3x3", W_CHOI, 3), ("BreuerHall_4x4", W_BH, 4)]:
        vals_m = []
        for m in [3, 5, 9, 15]:
            bv = min(attack(W_ew, d, m) for _ in range(3))
            check(bv >= -1e-10, f"Gradient attack {name} m={m}: {bv}")
            vals_m.append(f"m={m}:{bv:+.6f}")
        print(f"  Gradient attack {name}: " + ", ".join(vals_m))

    # Exact Werner boundary in d = 2, 3, 4, 5 via generalized Gell-Mann basis
    for d in [2, 3, 4, 5]:
        # Orthonormal Hermitian traceless basis T_k with Tr(T_k T_l) = d delta_{kl}
        basis = []
        for i in range(d):
            for j in range(i + 1, d):
                S = np.zeros((d, d), dtype=complex); S[i, j] = S[j, i] = np.sqrt(d / 2.0)
                A = np.zeros((d, d), dtype=complex); A[i, j] = -1j * np.sqrt(d / 2.0); A[j, i] = 1j * np.sqrt(d / 2.0)
                basis.extend([S, A])
        for k in range(1, d):
            D = np.zeros((d, d), dtype=complex)
            for j in range(k):
                D[j, j] = 1.0
            D[k, k] = -float(k)
            D *= np.sqrt(d / (k * (k + 1.0)))
            basis.append(D)
        check(len(basis) == d * d - 1, f"traceless basis count d={d}")
        sum_sq = sum(T @ T for T in basis)
        check(norm(sum_sq - (d * d - 1.0) * np.eye(d)) < 1e-12, f"sum T_k^2 = (d^2-1) I_d for d={d}")
        # Set A_k = T_k / sqrt(d^2-1), B_k = -T_k / sqrt(d^2-1) -> Lemma 2 gives W = (d^2/(d^2-1))(I - (1/d) F)
        F_swap = np.zeros((d * d, d * d), dtype=complex)
        for i in range(d):
            for j in range(d):
                F_swap[i * d + j, j * d + i] = 1.0
        W_lem2 = np.eye(d * d, dtype=complex) - sum(np.kron(T, T) for T in basis) / (d * d - 1.0)
        W_werner = (d * d / (d * d - 1.0)) * (np.eye(d * d) - (1.0 / d) * F_swap)
        check(norm(W_lem2 - W_werner) < 1e-12, f"Werner boundary match d={d}")
        pt_min = min_eig(ptB(W_werner, d, d))
        check(abs(pt_min) < 1e-13, f"Werner exact boundary d={d}: {pt_min}")
    print("  Exact Werner separability boundary I - (1/d) F verified for d = 2, 3, 4, 5 (err < 1e-12).")

    # Clifford-ball state vs Gurvits-Barnum
    rho_cliff = (1.0 / 16.0) * (np.eye(16, dtype=complex) + 0.2 * sum(np.kron(g, g) for g in GAMMAS))
    pur_cliff = float(np.real(np.trace(rho_cliff @ rho_cliff)))
    rad2_cliff = float(norm(16.0 * rho_cliff - np.eye(16)) ** 2)
    rad2_gb = 16.0 / 15.0
    check(abs(pur_cliff - 0.075) < 1e-14, "Clifford purity = 3/40")
    check(abs(rad2_cliff - 3.2) < 1e-13, "Clifford squared Frobenius radius = 16/5")
    print(f"  Clifford ball boundary: purity={pur_cliff:.6f} vs GB 1/15={1/15:.6f}; rad^2={rad2_cliff:.4f} vs GB={rad2_gb:.4f} (3.00x).")


# ===========================================================================
# Module 4: Theorem C verification (all 3 cases)
# ===========================================================================
def run_module_4(rng: np.random.Generator) -> None:
    print("\n=== MODULE 4: THEOREM C VERIFICATION (ALL 3 CASES) ===")
    rho_tiles = build_tiles_3x3_embedded()
    rho_pbit = build_horodecki_pbit()
    # Extract 9x9 Tiles state
    idx3 = [i * 4 + j for i in range(3) for j in range(3)]
    P_tiles_9 = rho_tiles[np.ix_(idx3, idx3)]

    def rand_rank4_4x4():
        A = rng.standard_normal((4, 3)) + 1j * rng.standard_normal((4, 3))
        B = rng.standard_normal((4, 3)) + 1j * rng.standard_normal((4, 3))
        C = np.kron(A, B) @ P_tiles_9 @ np.kron(A, B).conj().T
        return 0.5 * (C + C.conj().T) / np.real(np.trace(C))

    def rand_locrank3_out_ppt():
        Q3, _ = np.linalg.qr(rng.standard_normal((4, 3)) + 1j * rng.standard_normal((4, 3)))
        P3 = Q3 @ Q3.conj().T
        U, _ = np.linalg.qr(rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4)))
        C = np.kron(U, P3) @ rho_pbit @ np.kron(U, P3).conj().T
        return 0.5 * (C + C.conj().T) / np.real(np.trace(C))

    max_ccnr = 0.0
    min_pt = float("inf")
    n_ok = 0
    for case in [1, 2, 3]:
        for _ in range(30):
            if case == 1:
                C1, C2 = rand_rank4_4x4(), rand_locrank3_out_ppt()
            elif case == 2:
                C1 = rand_locrank3_out_ppt().reshape(4, 4, 4, 4).transpose(1, 0, 3, 2).reshape(16, 16)
                C2 = rand_rank4_4x4()
            else:
                C1, C2 = rand_rank4_4x4(), rand_rank4_4x4()
            C12 = choi_compose(C2, C1)
            tr = float(np.real(np.trace(C12)))
            if tr < 1e-12:
                continue
            C12 /= tr
            max_ccnr = max(max_ccnr, ccnr_norm(C12))
            min_pt = min(min_pt, min_eig(ptB(C12)))
            n_ok += 1
    check(max_ccnr <= 1.0 + 1e-11 and min_pt > -1e-12, f"Theorem C CCNR={max_ccnr}, PT={min_pt}")
    print(f"  {n_ok} instances across Cases (1)-(3): max CCNR={max_ccnr:.6f} (<=1), min PT eig={min_pt:.2e}")


# ===========================================================================
# Module 5: DPS-2 analytic inverse, ADMM calibration, Hildebrand LMI check
# ===========================================================================
def run_module_5(rng: np.random.Generator) -> None:
    print("\n=== MODULE 5: DPS-2 ANALYTIC INVERSE, CALIBRATION & HILDEBRAND LMI ===")
    check(norm(V_SYM.conj().T @ V_SYM - np.eye(10)) < 1e-14, "V_sym isometry")
    err_Lstar_I = float(norm(L_adj(np.eye(16)) - np.eye(40)))
    max_adj_err = max_inv_err = 0.0
    for _ in range(20):
        X40 = rng.standard_normal((40, 40)) + 1j * rng.standard_normal((40, 40))
        X40 = 0.5 * (X40 + X40.conj().T)
        M16 = rng.standard_normal((16, 16)) + 1j * rng.standard_normal((16, 16))
        M16 = 0.5 * (M16 + M16.conj().T)
        max_adj_err = max(max_adj_err, float(abs(np.trace(M16.conj().T @ L_map(X40)) - np.trace(L_adj(M16).conj().T @ X40))))
        max_inv_err = max(max_inv_err, float(norm(LL_adj_inv(L_map(L_adj(M16))) - M16) / norm(M16)))
    check(err_Lstar_I < 1e-14 and max_adj_err < 1e-12 and max_inv_err < 1e-14, "DPS-2 L/L^* inverse")

    st_I, res_I, _, it_I, _ = dps2_solve(np.eye(16, dtype=complex) / 16.0, max_iter=200)
    check(st_I == "FEASIBLE" and res_I < 1e-14, f"DPS-2 I_16/16 failed: {st_I} {res_I}")
    rho_PV = build_rho_pv()
    rho_symp = ptB(rho_PV)
    bh_symp = float(np.real(np.trace(W_BH @ rho_symp)))
    check(abs(bh_symp + 1.0 / 3.0) < 1e-14, f"Tr(W_BH rho_symp) = -1/3, got {bh_symp}")
    st_pv, _, w_pv, it_pv, W_pv = dps2_solve(rho_PV, max_iter=300)
    st_sy, _, w_sy, it_sy, _ = dps2_solve(rho_symp, max_iter=300)
    check(st_pv == "ENTANGLED_CERTIFIED" and w_pv < -0.06, f"DPS-2 rho_PV {st_pv} {w_pv}")
    check(st_sy == "ENTANGLED_CERTIFIED" and w_sy < -0.06, f"DPS-2 rho_symp {st_sy} {w_sy}")
    mv_prod = float("inf")
    for _ in range(2000):
        a = rng.standard_normal(4) + 1j * rng.standard_normal(4); a /= norm(a)
        b = rng.standard_normal(4) + 1j * rng.standard_normal(4); b /= norm(b)
        ab = np.kron(a, b)
        mv_prod = min(mv_prod, float(np.real(ab.conj() @ W_pv @ ab)))
    check(mv_prod > 0.0, f"W_pv product min {mv_prod}")

    # Verify Hildebrand L1/L2 identity against explicit Bell-basis unitary conjugation
    tx = np.sort(rng.uniform(0.0, 1.0, size=16))[::-1]
    tx /= np.sum(tx)
    for label, pairs, diag in [
        ("L1", [(0, 1, 14, 0), (0, 2, 12, 1), (0, 3, 9, 2), (1, 2, 11, 3), (1, 3, 8, 4), (2, 3, 7, 5)],
         [(0, 15), (1, 13), (2, 10), (3, 6)]),
        ("L2", [(0, 1, 14, 0), (0, 2, 12, 1), (0, 3, 10, 2), (1, 2, 11, 3), (1, 3, 8, 4), (2, 3, 7, 5)],
         [(0, 15), (1, 13), (2, 9), (3, 6)]),
    ]:
        R = np.zeros((16, 16), dtype=complex)
        for i, idx in diag:
            v = np.zeros(16); v[i * 4 + i] = 1.0
            R += tx[idx] * np.outer(v, v)
        for i, j, ip, im in pairs:
            vp = np.zeros(16); vp[i * 4 + j] = vp[j * 4 + i] = 1.0 / np.sqrt(2.0)
            vm = np.zeros(16); vm[i * 4 + j] = 1.0 / np.sqrt(2.0); vm[j * 4 + i] = -1.0 / np.sqrt(2.0)
            R += tx[ip] * np.outer(vp, vp) + tx[im] * np.outer(vm, vm)
        blk = ptB(R)[np.ix_([0, 5, 10, 15], [0, 5, 10, 15])]
        _, l1_val, l2_val = hildebrand_4x4_abs_ppt(R)
        ref = 0.5 * (l1_val if label == "L1" else l2_val)
        check(abs(min_eig(blk) - ref) < 1e-14, f"Hildebrand {label} Bell-conjugation identity")

    print(f"  ||L^*(I16)-I40||={err_Lstar_I:.2e}, (LL^*)^-1 rel err={max_inv_err:.2e}")
    print(f"  DPS-2 calibration: I16/16={st_I} (it={it_I}, res={res_I:.2e}); rho_PV w={w_pv:.6f} (prod min={mv_prod:+.6f}); rho_symp w={w_sy:.6f}")
    print("  Hildebrand 4x4 absolute-PPT LMI (L1, L2) Bell-basis unitary conjugation identity exact (< 1e-14).")


# ===========================================================================
# Module 6: Explicit pinned Gaussian-rational separation certificates (Thms A & B)
# ===========================================================================
def run_module_6() -> None:
    print("\n=== MODULE 6: PINNED GAUSSIAN-RATIONAL SEPARATION CERTIFICATES (THMS A & B) ===")
    rho_PV = build_rho_pv()
    rho_symp = ptB(rho_PV)
    rho_pbit = build_horodecki_pbit()

    # Pinned exact Gaussian-rational Householder unitaries:
    # u = (1, 1+i, 2, i)^T (||u||^2 = 8) => U_rot = I4 - (1/4) u u^H in (1/4) Z[i]^{4x4}
    # v = (2, -1, 1-i, 1+i)^T (||v||^2 = 9) => V_rot = I4 - (2/9) v v^H in (1/9) Z[i]^{4x4}
    u = np.array([1.0, 1.0 + 1.0j, 2.0, 1.0j], dtype=complex)
    v = np.array([2.0, -1.0, 1.0 - 1.0j, 1.0 + 1.0j], dtype=complex)
    U_rot = I4 - (2.0 / np.vdot(u, u)) * np.outer(u, u.conj())
    V_rot = I4 - (2.0 / np.vdot(v, v)) * np.outer(v, v.conj())
    check(norm(U_rot.conj().T @ U_rot - I4) < 1e-15 and norm(V_rot.conj().T @ V_rot - I4) < 1e-15, "U_rot, V_rot unitary")
    check(norm(4.0 * U_rot - np.round(4.0 * U_rot.real) - 1j * np.round(4.0 * U_rot.imag)) < 1e-14, "4 U_rot Gaussian integer")
    check(norm(9.0 * V_rot - np.round(9.0 * V_rot.real) - 1j * np.round(9.0 * V_rot.imag)) < 1e-14, "9 V_rot Gaussian integer")

    # (6a) Theorem A pinned certificate:
    # A1 = diag(1, 3/2, 7/10, 2), A2 in (1/10) Z[i]^{4x4}
    A1 = np.diag([1.0, 1.5, 0.7, 2.0]).astype(complex)
    A2 = 0.1 * np.array([
        [12.0, 4.0 + 2.0j, -3.0, 1.0],
        [1.0 - 2.0j, 9.0, 5.0, -2.0j],
        [2.0, -1.0, 14.0, 3.0],
        [-3.0j, 2.0, 1.0, 8.0],
    ], dtype=complex)
    C_Phi1 = (
        0.85 * np.kron(A1, I4) @ rho_PV @ np.kron(A1, I4).conj().T
        + 0.15 * np.kron(A2, I4) @ rho_PV @ np.kron(A2, I4).conj().T
    )
    C_Phi1 = 0.5 * (C_Phi1 + C_Phi1.conj().T)
    C_Phi1 /= np.real(np.trace(C_Phi1))

    # Partner Phi_2 = rotated Horodecki private-bit (rank-4 canonical Kraus operators, birank (8,10), entangled)
    C_Phi2 = np.kron(U_rot, V_rot) @ rho_pbit @ np.kron(U_rot, V_rot).conj().T
    C_Phi2 = 0.5 * (C_Phi2 + C_Phi2.conj().T)
    vals2, vecs2 = eigh(C_Phi2)
    kraus_ranks_2 = [int(matrix_rank(vecs2[:, i].reshape(4, 4), tol=1e-10)) for i in range(16) if vals2[i] > 1e-10]
    check(all(r == 4 for r in kraus_ranks_2), f"Phi_2 all 8 canonical Kraus ops have rank 4: {kraus_ranks_2}")

    metA = clifford_metrics(C_Phi1, C_Phi2, I4)
    check(metA["max_Ea_F"] < 1e-15, f"Phi_1 one-sided spin-factor err {metA['max_Ea_F']}")
    non_unital_A = float(norm(trA(C_Phi1) - I4 / 4.0))
    check(non_unital_A > 0.05 or float(norm(trB(C_Phi1) - I4 / 4.0)) > 0.05, "Phi_1 strictly non-doubly-stochastic")
    st_A1, _, w_A1, _, _ = dps2_solve(C_Phi1, max_iter=300)
    st_A2, _, w_A2, _, _ = dps2_solve(C_Phi2, max_iter=300)
    C_Acomp = choi_compose(C_Phi2, C_Phi1)
    C_Acomp /= np.real(np.trace(C_Acomp))
    st_Ac, res_Ac, _, it_Ac, _ = dps2_solve(C_Acomp, max_iter=300)
    check(st_A1 == "ENTANGLED_CERTIFIED" and st_A2 == "ENTANGLED_CERTIFIED", "Both Phi_1 and Phi_2 entangled")
    check(st_Ac == "FEASIBLE", f"Phi_2 o Phi_1 DPS-2 status {st_Ac}")
    print(f"  Theorem A cert: max||E_a||_F={metA['max_Ea_F']:.2e}, ||Tr_B(C_1)-I/4||_F={norm(trB(C_Phi1)-I4/4):.6f}")
    print(f"    DPS-2(Phi_1)={st_A1} (w={w_A1:.6f}), DPS-2(Phi_2)={st_A2} (w={w_A2:.6f}, Kraus ranks={kraus_ranks_2})")
    print(f"    DPS-2(Phi_2 o Phi_1)={st_Ac} (it={it_Ac}, res={res_Ac:.2e}, CCNR={ccnr_norm(C_Acomp):.6f})")

    # (6b) Theorem B pinned certificates:
    # Primary flagship certificate C_ex (weights 0.45, 0.45, 0.10 with rho_symp) + secondary C_ex_alt (0.50, 0.35, 0.15 with rho_PV)
    Bf = np.diag([1.3, 0.9, 1.1, 0.7]).astype(complex)
    for tag, base, weights in [
        ("C_ex (0.45, 0.45, 0.10; rho_symp)", rho_symp, (0.45, 0.45, 0.10)),
        ("C_ex_alt (0.50, 0.35, 0.15; rho_PV)", rho_PV, (0.50, 0.35, 0.15)),
    ]:
        C = (
            weights[0] * base
            + weights[1] * (np.eye(16, dtype=complex) + np.kron(GAMMAS[0], GAMMAS[0].T)) / 16.0
            + weights[2] * np.kron(U_rot, V_rot) @ rho_pbit @ np.kron(U_rot, V_rot).conj().T
        )
        C = 0.5 * (C + C.conj().T)
        ds_err = max(float(norm(trB(C) - I4 / 4.0)), float(norm(trA(C) - I4 / 4.0)))
        lmin_C = min_eig(C)
        lmin_CT = min_eig(ptB(C))
        osr = op_schmidt_rank(C)
        met = clifford_metrics(C, C, I4)
        bh_C = float(np.real(np.trace(W_BH @ C)))
        bh_CT = float(np.real(np.trace(W_BH @ ptB(C))))
        st_C, _, w_C, _, _ = dps2_solve(C, max_iter=300)
        C2 = sinkhorn_normalize(choi_compose(C, C))
        pur2 = float(np.real(np.trace(C2 @ C2)))
        h2, h2_1, h2_2 = hildebrand_4x4_abs_ppt(C2)

        check(ds_err < 1e-14, f"{tag} doubly stochastic err {ds_err}")
        check(lmin_C > 1e-4 and lmin_CT > 1e-4, f"{tag} strict interior PPT ({lmin_C}, {lmin_CT})")
        check(osr == 15, f"{tag} OSR={osr}")
        check(met["SE_F"] > 1e-4 and met["SH_F"] > 1e-4, f"{tag} nonzero sp(2)")
        check(min(bh_C, bh_CT) < -0.05, f"{tag} analytic Breuer-Hall entanglement ({bh_C}, {bh_CT})")
        check(st_C == "ENTANGLED_CERTIFIED", f"{tag} DPS-2 entangled")
        check(met["prod"] < 0.05, f"{tag} Theorem B certified mu1*mu2={met['prod']}")
        check(pur2 > 1.0 / 15.0 + 5e-4, f"{tag} strictly beats Gurvits-Barnum ({pur2})")
        check(h2 < -1e-3, f"{tag} strictly violates Hildebrand 4x4 abs-PPT LMI ({h2})")

        print(f"  {tag}:")
        print(f"    ds_err={ds_err:.1e}, OSR={osr}, lmin(C)={lmin_C:.6f}, lmin(C^TB)={lmin_CT:.6f}")
        print(f"    ||S_E||_F={met['SE_F']:.6f}, ||S_H||_F={met['SH_F']:.6f}, Tr(W_BH C)={bh_C:+.6f}, Tr(W_BH C^TB)={bh_CT:+.6f}, DPS-2 w={w_C:.6f}")
        print(f"    Theorem B: mu1={met['mu1']:.6f}, mu2={met['mu2']:.6f}, mu1*mu2={met['prod']:.6f} << 1")
        print(f"    Sinkhorn C^2: purity={pur2:.6f} (>1/15={1/15:.6f}), Hildebrand LMI min={h2:+.6f} (L1={h2_1:+.6f}, L2={h2_2:+.6f})")

        # Non-unital CPTP filtered channel Phi_nu
        Cf = np.kron(I4, Bf) @ (4.0 * C) @ np.kron(I4, Bf).conj().T
        Af = psd_inv_sqrt(trB(Cf))
        Cnu = np.kron(Af, I4) @ Cf @ np.kron(Af, I4).conj().T
        Cnu = 0.5 * (Cnu + Cnu.conj().T)
        nu_err = float(norm(trB(Cnu) - I4))
        non_unital = float(norm(trA(Cnu) - I4))
        met_I = clifford_metrics(Cnu, Cnu, I4)
        met_B = clifford_metrics(Cnu, Cnu, Bf)
        Cnu2 = sinkhorn_normalize(choi_compose(Cnu, Cnu))
        pur_nu2 = float(np.real(np.trace(Cnu2 @ Cnu2)))
        h_nu2, h_nu2_1, h_nu2_2 = hildebrand_4x4_abs_ppt(Cnu2)
        check(nu_err < 1e-13 and non_unital > 0.8, f"Phi_nu CPTP & non-unital ({nu_err}, {non_unital})")
        check(met_I["prod"] < 0.05 and met_B["prod"] < 0.05, "Phi_nu Theorem B certified at I4 and Bf")
        check(pur_nu2 > 1.0 / 15.0 + 5e-4 and h_nu2 < -1e-3, "Phi_nu^2 beats GB and Hildebrand LMI")
        print(f"    Non-unital CPTP Phi_nu: ||Phi(I)-I||_F={non_unital:.6f}, lmin(C_nu/4)={min_eig(Cnu/4):.6f}, lmin(C_nu^TB/4)={min_eig(ptB(Cnu/4)):.6f}")
        print(f"      T=I4: mu1={met_I['mu1']:.6f}, mu2={met_I['mu2']:.6f}, prod={met_I['prod']:.6f}")
        print(f"      T=Bf: mu1={met_B['mu1']:.6f}, mu2={met_B['mu2']:.6f}, prod={met_B['prod']:.6f}")
        print(f"      Sinkhorn Phi_nu^2: purity={pur_nu2:.6f}, Hildebrand LMI min={h_nu2:+.6f} (L1={h_nu2_1:+.6f}, L2={h_nu2_2:+.6f})")

        # Singular-marginal projection check on rank-3 subspace span{|0>,|1>,|2>}
        P3 = np.diag([1.0, 1.0, 1.0, 0.0]).astype(complex)
        C_sing = np.kron(P3, I4) @ C @ np.kron(P3, I4)
        met_s = clifford_metrics(C_sing, C_sing, I4)
        check(matrix_rank(met_s["F0"], tol=1e-10) == 3, "Singular projection rank(F0) = 3")
        check(abs(min_eig(met_s["D1"])) < 1e-13, "Singular projection min_eig(Delta_1) = 0")


# ===========================================================================
# Module 7: Canonical 4x4 PPT benchmarks & exact Horodecki_Pbit_R8 values
# ===========================================================================
def run_module_7() -> None:
    print("\n=== MODULE 7: CANONICAL 4x4 PPT BENCHMARKS ===")
    benchmarks = [
        ("Tiles_3x3_R4", build_tiles_3x3_embedded()),
        ("Horodecki_2x4_R5", build_horodecki_2x4_embedded(0.4)),
        ("PalVertesi_Symp", build_rho_pv()),
        ("Horodecki_Pbit_R8", build_horodecki_pbit()),
    ]
    for name, rho in benchmarks:
        ev = eigh(0.5 * (rho + rho.conj().T))[0]
        pos = ev[ev > 1e-10]
        ev_pt = eigh(0.5 * (ptB(rho) + ptB(rho).conj().T))[0]
        pos_pt = ev_pt[ev_pt > 1e-10]
        C2 = choi_compose(rho, rho)
        C2 = 0.5 * (C2 + C2.conj().T) / np.real(np.trace(C2))
        e2 = eigh(C2)[0]
        pos2 = e2[e2 > 1e-10]
        lmin_pt2 = min_eig(ptB(C2))
        pur2 = float(np.real(np.trace(C2 @ C2)))
        print(
            f"  {name:18s}: birank=({len(pos)},{len(pos_pt)}), C={pos[0]:.6f}/{pos[-1]:.6f}, "
            f"C^TB={pos_pt[0]:.6f}/{pos_pt[-1]:.6f}, C^2 rk={len(pos2)} ({pos2[0]:.6f}/{pos2[-1]:.6f}), "
            f"lmin(C2^TB)={lmin_pt2:.2e}, pur={pur2:.6f}, CCNR={ccnr_norm(rho):.4f}"
        )
        if name == "PalVertesi_Symp":
            m = clifford_metrics(rho, rho, I4)
            l2r, gbr = lemma2_direct_ratio(sinkhorn_normalize(C2))
            check(m["prod"] < 1e-14 and abs(l2r - 5.0 / 9.0) < 1e-12, f"PV ratios ({m['prod']}, {l2r})")
            print(f"    -> mu1*mu2={m['prod']:.6f}, Lemma 2 ratio={l2r:.6f} (exact 5/9), GB ratio={gbr:.6f}")
        elif name == "Horodecki_Pbit_R8":
            m = clifford_metrics(rho, rho, I4)
            l2r, gbr = lemma2_direct_ratio(sinkhorn_normalize(C2))
            exact_mu1 = (16.0 * np.sqrt(2.0) - 15.0) / 7.0
            exact_l2 = 35.0 - 24.0 * np.sqrt(2.0)
            check(abs(m["mu1"] - exact_mu1) < 1e-12 and abs(m["mu2"] - exact_mu1) < 1e-12, "Pbit exact mu1")
            check(abs(l2r - exact_l2) < 1e-12, "Pbit exact Lemma 2 ratio")
            print(
                f"    -> mu1=mu2={m['mu1']:.6f} (exact (16*sqrt(2)-15)/7), mu1*mu2={m['prod']:.6f}, "
                f"Lemma 2 ratio={l2r:.6f} (exact 35-24*sqrt(2)), GB ratio={gbr:.6f}"
            )


# ===========================================================================
# Module 8: Exact rank-1-output structural blind spot of Theorem B
# ===========================================================================
def run_module_8(rng: np.random.Generator) -> None:
    print("\n=== MODULE 8: RANK-1-OUTPUT STRUCTURAL BLIND SPOT OF THEOREM B ===")
    # (8a) Exact spin-factor / sp(2) norms of arbitrary pure vectors |v> in C^4
    max_g_err = max_l_err = 0.0
    for _ in range(1000):
        v = rng.standard_normal(4) + 1j * rng.standard_normal(4)
        n4 = float(np.vdot(v, v).real ** 2)
        sg = sum(float(np.real(v.conj() @ g @ v)) ** 2 for g in GAMMAS)
        sl = sum(float(np.real(v.conj() @ L @ v)) ** 2 for L in LS)
        max_g_err = max(max_g_err, abs(sg - n4) / n4)
        max_l_err = max(max_l_err, abs(sl - 2.0 * n4) / n4)
    check(max_g_err < 1e-13 and max_l_err < 1e-13, f"Pure-vector Clifford/sp(2) norms ({max_g_err}, {max_l_err})")

    # (8b) Classical dephasing C_deph = sum |ii><ii| across 50 random T in GL_4(C)
    C_deph = sum(np.outer(np.eye(16)[i * 4 + i], np.eye(16)[i * 4 + i]) for i in range(4)).astype(complex)
    max_D1_err = max_SE_err = 0.0
    for _ in range(50):
        T = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        m = clifford_metrics(C_deph, C_deph, T)
        max_D1_err = max(max_D1_err, float(norm(m["D1"]) / norm(m["F0"])))
        max_SE_err = max(max_SE_err, float(norm(m["SE"] - 2.0 * m["F0"]) / norm(m["F0"])))
        check(np.isinf(m["mu1"]) and np.isinf(m["mu2"]), "Dephasing mu1 = mu2 = +inf")
    check(max_D1_err < 1e-13 and max_SE_err < 1e-13, f"Dephasing Delta_1=0, S_E=2F_0 ({max_D1_err}, {max_SE_err})")

    # (8c) General PPT map with a single rank-1 output Phi_1(|x><x|) = |v><v|
    # Construct C = |x*><x*| otimes |v><v| + (I - |x*><x*|) otimes rho_PV_marginals (non-dephasing!)
    rho_PV = build_rho_pv()
    max_u_D1 = 0.0
    min_u_SE_ratio = float("inf")
    for _ in range(30):
        x = rng.standard_normal(4) + 1j * rng.standard_normal(4); x /= norm(x)
        u_vec = x.conj()
        v = rng.standard_normal(4) + 1j * rng.standard_normal(4); v /= norm(v)
        P_perp = I4 - np.outer(u_vec, u_vec.conj())
        C1 = np.kron(np.outer(u_vec, u_vec.conj()), np.outer(v, v.conj())) + np.kron(P_perp, I4) @ rho_PV @ np.kron(P_perp, I4)
        T = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        m = clifford_metrics(C1, C1, T)
        w = inv(T) @ v
        w2 = float(np.vdot(w, w).real)
        u_D1 = float(np.real(u_vec.conj() @ m["D1"] @ u_vec))
        u_SE = float(np.real(u_vec.conj() @ m["SE"] @ u_vec))
        max_u_D1 = max(max_u_D1, abs(u_D1) / w2)
        min_u_SE_ratio = min(min_u_SE_ratio, u_SE / w2)
        check(np.isinf(m["mu1"]), "Rank-1 output forces mu1(T) = +inf")
    check(max_u_D1 < 1e-12 and min_u_SE_ratio >= 2.0 - 1e-12, f"Single rank-1 output blind spot ({max_u_D1}, {min_u_SE_ratio})")
    print(f"  1,000 pure vectors: sum<v|gamma_k|v>^2=||v||^4 (err={max_g_err:.2e}), sum<v|L_a|v>^2=2||v||^4 (err={max_l_err:.2e})")
    print(f"  Classical dephasing (50 GL_4 gauges): max||Delta_1||/||F_0||={max_D1_err:.2e}, max||S_E-2F_0||/||F_0||={max_SE_err:.2e}")
    print(f"  30 general single-rank-1-output PPT maps: max <u|Delta_1|u>/||w||^2={max_u_D1:.2e}, min <u|S_E|u>/||w||^2={min_u_SE_ratio:.6f} (>=2)")


# ===========================================================================
# Module 9: Explicit pinned falsification witnesses (Section 4.3)
# ===========================================================================
def run_module_9() -> None:
    print("\n=== MODULE 9: PINNED FALSIFICATION WITNESSES (SCHUR CROSS-BLOCK & 3x4 SLICES) ===")
    # (9a) Exact integer 0/1/2-entry 2+2 block-upper-triangular PPT map of birank (5, 6)
    P_idx = [0, 1, 4, 5]
    QP_idx = [8, 9, 12, 13]
    Q_idx = [10, 11, 14, 15]

    def e16(i: int, a: int) -> np.ndarray:
        vec = np.zeros(16, dtype=float)
        vec[i * 4 + a] = 1.0
        return vec

    k1 = e16(0, 0) + e16(3, 1)
    k2 = e16(0, 1)
    m1 = e16(2, 0) + e16(3, 3)
    m2 = e16(2, 3)
    s0 = e16(3, 0)

    X_bt = np.outer(k1, k1) + np.outer(k2, k2) + np.outer(m1, m1) + np.outer(m2, m2) + 2.0 * np.outer(s0, s0)
    rk_X = matrix_rank(X_bt, tol=1e-10)
    rk_XT = matrix_rank(ptB(X_bt), tol=1e-10)
    check(rk_X == 5 and rk_XT == 6, f"Exact integer BT22 birank ({rk_X}, {rk_XT})")
    check(min_eig(X_bt) > -1e-14 and min_eig(ptB(X_bt)) > -1e-14, "Exact integer BT22 is PPT")

    X_PP = X_bt[np.ix_(P_idx, P_idx)]
    Y = X_bt[np.ix_(P_idx, QP_idx)]
    X_QQ = X_bt[np.ix_(Q_idx, Q_idx)]
    W = X_bt[np.ix_(QP_idx, Q_idx)]
    L1 = Y.T @ psd_pinv(X_PP) @ Y
    R1 = W @ psd_pinv(X_QQ) @ W.T

    C_L = np.zeros((16, 16), dtype=float)
    C_L[np.ix_(P_idx, P_idx)] = X_PP
    C_L[np.ix_(P_idx, QP_idx)] = Y
    C_L[np.ix_(QP_idx, P_idx)] = Y.T
    C_L[np.ix_(QP_idx, QP_idx)] = L1

    C_R = np.zeros((16, 16), dtype=float)
    C_R[np.ix_(Q_idx, Q_idx)] = X_QQ
    C_R[np.ix_(QP_idx, Q_idx)] = W
    C_R[np.ix_(Q_idx, QP_idx)] = W.T
    C_R[np.ix_(QP_idx, QP_idx)] = R1

    S_rem = X_bt - C_L - C_R
    check(norm(S_rem - 2.0 * np.outer(s0, s0)) < 1e-14, "Exact Schur splitting X = C_L + C_R + 2|3,0><3,0|")
    check(min_eig(C_L) > -1e-14 and min_eig(C_R) > -1e-14, "C_L, C_R are CP")
    phi_neg = 0.5 * (1.0 - np.sqrt(5.0))
    check(abs(min_eig(ptB(C_L)) - phi_neg) < 1e-13 and abs(min_eig(ptB(C_R)) - phi_neg) < 1e-13, "C_L, C_R NPT = (1-sqrt(5))/2")

    M_full = choi_compose(C_L, C_R)
    M_qp = M_full[np.ix_(QP_idx, QP_idx)]
    M_qp_exact = np.array([[1, 0, 0, 1], [0, 2, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]], dtype=float)
    check(norm(M_qp - M_qp_exact) < 1e-14, "Exact M_QP matrix")
    lmin_mqp = min_eig(ptB(M_qp, 2, 2))
    tr_mqp = float(np.trace(M_qp))
    check(abs(lmin_mqp - (1.0 - np.sqrt(2.0))) < 1e-13, "Exact min_eig(M_QP^TB) = 1 - sqrt(2)")
    print(f"  Exact integer BT22 witness: birank=({rk_X},{rk_XT}), C_L/C_R PT min={phi_neg:.6f}")
    print(f"    M_QP = (C_L o C_R)|_QP: Tr={tr_mqp:.1f}, min_eig(M_QP^TB)={lmin_mqp:.6f} (exact 1-sqrt(2)), ratio={lmin_mqp/tr_mqp:.6f} (exact (1-sqrt(2))/4)")

    # (9b) Deterministic 3x4 rank-(5,5) PPT edge state + 5 explicit rational 2D projections Q_1..Q_5
    rng_34 = np.random.default_rng(20261211)
    rho_34 = None
    for _attempt in range(25):
        Z = rng_34.standard_normal((12, 5)) + 1j * rng_34.standard_normal((12, 5))
        X = Z @ Z.conj().T
        X /= np.trace(X)
        for _ in range(800):
            vals, vecs = eigh(0.5 * (X + X.conj().T))
            idx = np.argsort(vals)[::-1][:5]
            X = (vecs[:, idx] * np.maximum(vals[idx], 0.0)) @ vecs[:, idx].conj().T
            Xt = ptB(X, 3, 4)
            vals, vecs = eigh(0.5 * (Xt + Xt.conj().T))
            idx = np.argsort(vals)[::-1][:5]
            Xt = (vecs[:, idx] * np.maximum(vals[idx], 0.0)) @ vecs[:, idx].conj().T
            X = ptB(Xt, 3, 4)
            X /= np.real(np.trace(X))
        if min_eig(X) > -1e-9 and min_eig(ptB(X, 3, 4)) > -1e-9:
            if matrix_rank(X, tol=1e-7) == 5 and matrix_rank(ptB(X, 3, 4), tol=1e-7) == 5:
                rho_34 = 0.5 * (X + X.conj().T)
                break
    check(rho_34 is not None, "Deterministic 3x4 birank-(5,5) PPT edge state generated")
    # 5 explicit integer-column 2D projections (orthonormalized via QR)
    raw_Qs = [
        np.array([[1, 0], [0, 1], [1, 1]], dtype=complex),
        np.array([[1, 0], [1, 1], [0, -1]], dtype=complex),
        np.array([[2, 1], [-1, 1], [1, -2]], dtype=complex),
        np.array([[1, 1j], [1j, 1], [1, -1]], dtype=complex),
        np.array([[1, 2], [2, -1], [-1, 1j]], dtype=complex),
    ]
    ws = []
    for k, Qraw in enumerate(raw_Qs, 1):
        Qk, _ = np.linalg.qr(Qraw)
        sl = np.kron(Qk.conj().T, I4) @ rho_34 @ np.kron(Qk, I4)
        sl = 0.5 * (sl + sl.conj().T) / np.real(np.trace(sl))
        emb24 = np.zeros((16, 16), dtype=complex)
        emb24[:8, :8] = sl
        st, _, w, _, _ = dps2_solve(emb24, max_iter=500, check_every=50)
        check(st == "ENTANGLED_CERTIFIED" and w < -1e-6, f"3x4 slice {k} entangled ({st}, {w})")
        ws.append(w)
    print(f"  Deterministic 3x4 birank-(5,5) PPT edge state (CCNR={ccnr_norm(rho_34, 3, 4):.4f}):")
    print("    5 explicit 2D slices DPS-2 witnesses: " + ", ".join(f"{w:.3e}" for w in ws))



# ===========================================================================
# Embedded exact 16x16 Gaussian-integer witness C_int = R + i I (Theorem H)
# ===========================================================================
EXACT_WITNESS_R: list[list[int]] = [
    [  5640,   2611,   1732,   -617,  -1060,   -330,  -2092,    222,    537,   -183,    287,  -3165,  -1411,    135,   -607,   2232],
    [  2611,   2288,    471,   1762,  -1942,   -730,  -1333,   -530,    867,    163,    986,  -1101,   -891,    115,   -445,    149],
    [  1732,    471,   3046,   -613,    464,    884,   -676,   1003,     30,   -966,    166,  -3056,    758,   1056,   -203,     87],
    [  -617,   1762,   -613,   9054,  -2358,    570,    972,   2464,   2901,    689,   2895,   -867,   -222,    330,   -917,   1500],
    [ -1060,  -1942,    464,  -2358,   4955,   1945,   1106,  -1642,    887,    766,   -825,   -875,    275,    -13,    304,    509],
    [  -330,   -730,    884,    570,   1945,   2220,    427,   1222,    337,   -201,     37,  -1171,    236,   -697,   -248,    747],
    [ -2092,  -1333,   -676,    972,   1106,    427,   2508,   -530,   -487,   -186,    -79,   -344,    353,   -158,   -138,   1203],
    [   222,   -530,   1003,   2464,  -1642,   1222,   -530,  10321,     80,   -824,   -139,   -608,    -84,    685,   -592,    563],
    [   537,    867,     30,   2901,    887,    337,   -487,     80,   6284,   2535,    902,  -1879,    274,    241,   -662,   -513],
    [  -183,    163,   -966,    689,    766,   -201,   -186,   -824,   2535,   2160,    453,    308,    378,    381,    194,   -926],
    [   287,    986,    166,   2895,   -825,     37,    -79,   -139,    902,    453,   2897,   -498,    213,     12,    131,   -515],
    [ -3165,  -1101,  -3056,   -867,   -875,  -1171,   -344,   -608,  -1879,    308,   -498,   8662,    584,   -287,   -574,   -788],
    [ -1411,   -891,    758,   -222,    275,    236,    353,    -84,    274,    378,    213,    584,   4993,   2096,    625,  -1680],
    [   135,    115,   1056,    330,    -13,   -697,   -158,    685,    241,    381,     12,   -287,   2096,   3354,    891,   -295],
    [  -607,   -445,   -203,   -917,    304,   -248,   -138,   -592,   -662,    194,    131,   -574,    625,    891,   2883,  -1258],
    [  2232,    149,     87,   1500,    509,    747,   1203,    563,   -513,   -926,   -515,   -788,  -1680,   -295,  -1258,   8769],
]

EXACT_WITNESS_I: list[list[int]] = [
    [     0,   1068,  -3379,   1307,  -2823,  -2298,   -128,  -1456,   -384,    833,    759,   3364,  -1458,  -1186,    -39,    121],
    [ -1068,      0,  -2146,   2284,  -1075,   -721,   1019,    386,    502,    574,    109,   1180,   -921,   -553,     50,    977],
    [  3379,   2146,      0,   1228,  -1363,   -898,   -849,   -902,   1267,    569,    873,  -1724,  -1076,   -152,   -530,   1516],
    [ -1307,  -2284,  -1228,      0,   2381,    998,   1747,   4392,   2885,   1337,  -1735,  -1061,   -692,   -586,   -424,   2540],
    [  2823,   1075,   1363,  -2381,      0,    445,  -2682,    245,   -114,   -229,   -524,     49,   -120,    255,     11,     97],
    [  2298,    721,    898,   -998,   -445,      0,  -1456,   2140,    469,    375,     -2,   -887,   -686,    226,   -162,    432],
    [   128,  -1019,    849,  -1747,   2682,   1456,      0,     82,    269,    337,    171,   -649,    967,    117,    136,    317],
    [  1456,   -386,    902,  -4392,   -245,  -2140,    -82,      0,    153,   -268,   -901,   -435,   -515,    315,   -258,   -242],
    [   384,   -502,  -1267,  -2885,    114,   -469,   -269,   -153,      0,    456,  -3385,     49,   -573,   -480,    463,    756],
    [  -833,   -574,   -569,  -1337,    229,   -375,   -337,    268,   -456,      0,  -1836,   1540,    -15,    756,    231,   -161],
    [  -759,   -109,   -873,   1735,    524,      2,   -171,    901,   3385,   1836,      0,    -74,    408,    529,    496,   -683],
    [ -3364,  -1180,   1724,   1061,    -49,    887,    649,    435,    -49,  -1540,     74,      0,    -41,   -393,   -881,   -681],
    [  1458,    921,   1076,    692,    120,    686,   -967,    515,    573,     15,   -408,     41,      0,    -75,  -2078,    567],
    [  1186,    553,    152,    586,   -255,   -226,   -117,   -315,    480,   -756,   -529,    393,     75,      0,  -1492,   2358],
    [    39,    -50,    530,    424,    -11,    162,   -136,    258,   -463,   -231,   -496,    881,   2078,   1492,      0,    502],
    [  -121,   -977,  -1516,  -2540,    -97,   -432,   -317,    242,   -756,    161,    683,    681,   -567,  -2358,   -502,      0],
]

# ===========================================================================
# Module 10: Theorem D (Universal m-dim reduction-map PPT inequality)
# ===========================================================================
def run_module_10(rng: np.random.Generator) -> None:
    print("\n=== MODULE 10: THEOREM D (UNIVERSAL m-DIM PPT MATRIX-BALL & QUBIT-WIRE) ===")
    worst_c0 = -1e9
    worst_tr = 0.0
    worst_m4 = 0.0
    for d, m in [(2, 2), (3, 2), (4, 2), (3, 3), (4, 3), (2, 4), (4, 4), (5, 4), (4, 5)]:
        for _ in range(40):
            rk = int(rng.integers(1, d * m + 1))
            Z = rng.standard_normal((d * m, rk)) + 1j * rng.standard_normal((d * m, rk))
            C = Z @ Z.conj().T
            for _ in range(20):
                C = proj_psd(C)
                C = ptB(proj_psd(ptB(C, d, m)), d, m)
            lm = min(min_eig(C), min_eig(ptB(C, d, m)))
            if lm < 0:
                C += (-lm + 1e-12) * np.eye(d * m)
            F0 = trB(C, d, m)
            Fh = psd_inv_sqrt(F0, tol=1e-11)
            C0 = np.kron(Fh, np.eye(m)) @ C @ np.kron(Fh, np.eye(m))
            worst_c0 = max(worst_c0, max_eig(C0 - np.eye(d * m)))
            worst_tr = max(worst_tr, max_eig(trB(C0 @ C0, d, m)))
            if m == 4:
                Fs = [trB(C @ np.kron(np.eye(d), g), d, 4) for g in GAMMAS]
                Es = [trB(C @ np.kron(np.eye(d), L), d, 4) for L in LS]
                F0p = psd_pinv(F0, tol=1e-11)
                SFE = sum(Fk @ F0p @ Fk for Fk in Fs) + sum(Ea @ F0p @ Ea for Ea in Es)
                worst_m4 = max(worst_m4, max_eig(Fh @ SFE @ Fh))
    check(worst_c0 < 1e-11, f"Theorem D C_0 <= I_r x I_m violation {worst_c0}")
    check(worst_tr <= 1.0 + 1e-11, f"Theorem D Tr_B(C_0^2) <= I_r violation {worst_tr}")
    check(worst_m4 <= 3.0 + 1e-11, f"Theorem D m=4 S_F + S_E <= 3 F_0 violation {worst_m4}")

    # Qubit-wire corollary (m = 2) for arbitrary outer dimensions (d1, d2)
    paulis2 = [SX, SY, SZ]
    max_q_alpha = 0.0
    max_q_beta = 0.0
    max_q_ccnr = 0.0
    for d1, d2 in [(2, 2), (3, 4), (4, 3), (5, 4), (4, 5)]:
        for _ in range(20):
            Z1 = rng.standard_normal((2 * d1, d1 + 1)) + 1j * rng.standard_normal((2 * d1, d1 + 1))
            C1 = Z1 @ Z1.conj().T
            for _ in range(15):
                C1 = proj_psd(C1)
                C1 = ptB(proj_psd(ptB(C1, d1, 2)), d1, 2)
            lm = min(min_eig(C1), min_eig(ptB(C1, d1, 2)))
            if lm < 0:
                C1 += (-lm + 1e-11) * np.eye(2 * d1)
            Z2 = rng.standard_normal((2 * d2, d2 + 1)) + 1j * rng.standard_normal((2 * d2, d2 + 1))
            C2 = Z2 @ Z2.conj().T
            for _ in range(15):
                C2 = proj_psd(C2)
                C2 = ptB(proj_psd(ptB(C2, 2, d2)), 2, d2)
            lm = min(min_eig(C2), min_eig(ptB(C2, 2, d2)))
            if lm < 0:
                C2 += (-lm + 1e-11) * np.eye(2 * d2)
            F0 = trB(C1, d1, 2)
            G0 = trA(C2, 2, d2)
            Fh = psd_inv_sqrt(F0, tol=1e-11)
            Gh = psd_inv_sqrt(G0, tol=1e-11)
            SA = sum(trB(C1 @ np.kron(np.eye(d1), p), d1, 2) @ psd_pinv(F0) @ trB(C1 @ np.kron(np.eye(d1), p), d1, 2) for p in paulis2)
            SB = sum(apply_choi(C2, p, 2, d2) @ psd_pinv(G0) @ apply_choi(C2, p, 2, d2) for p in paulis2)
            max_q_alpha = max(max_q_alpha, max_eig(Fh @ SA @ Fh))
            max_q_beta = max(max_q_beta, max_eig(Gh @ SB @ Gh))
            comp = choi_compose(C2, C1, d1, 2, d2)
            comp = 0.5 * (comp + comp.conj().T) / np.real(np.trace(comp))
            max_q_ccnr = max(max_q_ccnr, ccnr_norm(comp, d1, d2))
    check(max_q_alpha <= 1.0 + 1e-11 and max_q_beta <= 1.0 + 1e-11, f"Qubit-wire bounds ({max_q_alpha}, {max_q_beta})")
    check(max_q_ccnr <= 1.0 + 1e-11, f"Qubit-wire composition CCNR ({max_q_ccnr})")
    print(f"  360 PPT tests (d,m): max eig(C0-I)={worst_c0:+.2e}, max eig(Tr_B(C0^2))={worst_tr:.8f}, m=4 max(S_F+S_E)/F_0={worst_m4:.8f}")
    print(f"  100 qubit-wire (m=2) compositions: max(alpha,beta)=({max_q_alpha:.6f},{max_q_beta:.6f}) <= 1, max CCNR={max_q_ccnr:.6f} <= 1")


# ===========================================================================
# Module 11: Theorem E (One-sided open neighborhood A+ and dual Theorem A')
# ===========================================================================
def run_module_11(rng: np.random.Generator) -> None:
    print("\n=== MODULE 11: THEOREM E (ONE-SIDED OPEN NEIGHBORHOOD A+ & DUAL A') ===")
    rho_pv = build_rho_pv()
    rho_symp = ptB(rho_pv)
    rho_pbit = build_horodecki_pbit()
    u = np.array([1.0, 1.0 + 1j, 2.0, 1j], dtype=complex)
    v = np.array([2.0, -1.0, 1.0 - 1j, 1.0 + 1j], dtype=complex)
    U_rot = I4 - (2.0 / np.vdot(u, u)) * np.outer(u, u.conj())
    V_rot = I4 - (2.0 / np.vdot(v, v)) * np.outer(v, v.conj())

    C_ex = (
        0.45 * rho_symp
        + 0.45 * (np.eye(16, dtype=complex) + np.kron(GAMMAS[0], GAMMAS[0].T)) / 16.0
        + 0.10 * np.kron(U_rot, V_rot) @ rho_pbit @ np.kron(U_rot, V_rot).conj().T
    )
    C_ex = 0.5 * (C_ex + C_ex.conj().T)
    Bf = np.diag([1.3, 0.9, 1.1, 0.7]).astype(complex)
    Cf = np.kron(I4, Bf) @ (4.0 * C_ex) @ np.kron(I4, Bf).conj().T
    Af = psd_inv_sqrt(trB(Cf))
    C_nu = np.kron(Af, I4) @ Cf @ np.kron(Af, I4).conj().T
    C_nu = 0.5 * (C_nu + C_nu.conj().T)

    theta = 0.22619
    ratios_aplus = {}
    for tag, Cmat, Tmat in [("C_ex", C_ex, I4), ("Phi_nu", C_nu, Bf)]:
        m = clifford_metrics(Cmat, Cmat, Tmat)
        Fh = psd_inv_sqrt(m["F0"])
        r_val = max_eig(Fh @ ((1.0 / (1.0 - 2.0 * theta / 3.0)) * m["SF"] + (3.0 / theta) * m["SE"]) @ Fh)
        ratios_aplus[tag] = r_val
        check(abs(r_val - 0.672227) < 2e-5 and r_val < 1.0, f"Theorem A+ ratio on {tag}: {r_val}")

    # Verify partner-side convex combination across canonical + dephasing + 60 random PPT partners
    C_deph = sum(np.outer(np.eye(16)[i * 4 + i], np.eye(16)[i * 4 + i]) for i in range(4)).astype(complex) / 4.0
    partners = [C_deph, rho_pbit, rho_pv, rho_symp, build_tiles_3x3_embedded(), build_horodecki_2x4_embedded(0.4)]
    for _ in range(60):
        Z = rng.standard_normal((16, 10)) + 1j * rng.standard_normal((16, 10))
        Cp = Z @ Z.conj().T
        for _ in range(15):
            Cp = proj_psd(Cp)
            Cp = ptB(proj_psd(ptB(Cp)))
        lm = min(min_eig(Cp), min_eig(ptB(Cp)))
        if lm < 0:
            Cp += (-lm + 1e-11) * np.eye(16)
        partners.append(Cp / np.real(np.trace(Cp)))
    worst_partner = 0.0
    for Cp in partners:
        m2 = clifford_metrics(Cp, Cp, I4)
        Gh = psd_inv_sqrt(m2["G0"])
        r2 = max_eig(Gh @ ((1.0 - 2.0 * theta / 3.0) * m2["SG"] + (theta / 3.0) * m2["SH"]) @ Gh)
        worst_partner = max(worst_partner, r2)
    check(worst_partner <= 1.0 + 1e-11, f"Theorem A+ partner bound violated: {worst_partner}")
    # Also confirm C_deph o C_ex and Pbit o Phi_nu are DPS-2 FEASIBLE
    for C_left, C_right, lbl in [(C_deph, C_ex, "deph o C_ex"), (rho_pbit, C_nu, "pbit o Phi_nu")]:
        comp = choi_compose(C_left, C_right)
        comp = 0.5 * (comp + comp.conj().T) / np.real(np.trace(comp))
        st, res, _, _, _ = dps2_solve(comp, max_iter=150, check_every=50)
        check(st == "FEASIBLE", f"Theorem A+ DPS-2 check on {lbl}: {st} (res={res})")

    # Dual Theorem A': pure (C I_4 + A_C) maps (F_k = G_k = 0) obey S_E <= F_0 and S_H <= G_0
    worst_dual_E = 0.0
    worst_dual_H = 0.0
    worst_dual_ccnr = 0.0
    for _ in range(50):
        d1 = int(rng.integers(2, 6))
        d2 = int(rng.integers(2, 6))
        Z1 = rng.standard_normal((4 * d1, 2 * d1)) + 1j * rng.standard_normal((4 * d1, 2 * d1))
        M1 = Z1 @ Z1.conj().T
        # Project onto C I_4 + A_C by averaging over spin-factor sign flip? Wait:
        # C_tilde = (1/4)(F0 x I + sum E_a x L_a) is obtained by projecting out F_k = 0 and ensuring -I <= H <= I.
        F0 = trB(M1, d1, 4) + 0.1 * np.eye(d1)
        Fh = psd_inv_sqrt(F0)
        Es = [trB(M1 @ np.kron(np.eye(d1), L), d1, 4) for L in LS]
        H1 = sum(np.kron(Fh @ Ea @ Fh, L) for Ea, L in zip(Es, LS))
        n1 = max(1.0, float(max(abs(min_eig(H1)), abs(max_eig(H1)))))
        C1 = 0.25 * (np.kron(F0, I4) + (1.0 / n1) * sum(np.kron(Ea, L) for Ea, L in zip(Es, LS)))
        check(min_eig(C1) > -1e-12 and min_eig(ptB(C1, d1, 4)) > -1e-12, "Dual A' C1 PPT")
        F0p = psd_pinv(F0)
        SE = sum((Ea / n1) @ F0p @ (Ea / n1) for Ea in Es)
        worst_dual_E = max(worst_dual_E, max_eig(Fh @ SE @ Fh))

        Z2 = rng.standard_normal((4 * d2, 2 * d2)) + 1j * rng.standard_normal((4 * d2, 2 * d2))
        M2 = Z2 @ Z2.conj().T
        G0 = trA(M2, 4, d2) + 0.1 * np.eye(d2)
        Gh = psd_inv_sqrt(G0)
        Hs = [apply_choi(M2, L, 4, d2) for L in LS]
        H2 = sum(np.kron(L.T, Gh @ Ha @ Gh) for Ha, L in zip(Hs, LS))
        n2 = max(1.0, float(max(abs(min_eig(H2)), abs(max_eig(H2)))))
        C2 = 0.25 * (np.kron(I4, G0) + (1.0 / n2) * sum(np.kron(L.T, Ha) for Ha, L in zip(Hs, LS)))
        check(min_eig(C2) > -1e-12 and min_eig(ptB(C2, 4, d2)) > -1e-12, "Dual A' C2 PPT")
        G0p = psd_pinv(G0)
        SH = sum((Ha / n2) @ G0p @ (Ha / n2) for Ha in Hs)
        worst_dual_H = max(worst_dual_H, max_eig(Gh @ SH @ Gh))
        comp = choi_compose(C2, C1, d1, 4, d2)
        comp = 0.5 * (comp + comp.conj().T) / np.real(np.trace(comp))
        worst_dual_ccnr = max(worst_dual_ccnr, ccnr_norm(comp, d1, d2))
    check(worst_dual_E <= 1.0 + 1e-11 and worst_dual_H <= 1.0 + 1e-11, f"Dual A' bounds ({worst_dual_E}, {worst_dual_H})")
    check(worst_dual_ccnr <= 1.0 + 1e-11, f"Dual A' composition CCNR ({worst_dual_ccnr})")
    print(f"  Theorem A+: C_ex={ratios_aplus['C_ex']:.6f}, Phi_nu={ratios_aplus['Phi_nu']:.6f} (<=1); 66 partners max={worst_partner:.8f} (<=1)")
    print(f"  Dual Theorem A' (50 pairs): max(S_E/F_0, S_H/G_0)=({worst_dual_E:.6f},{worst_dual_H:.6f}) <= 1, max CCNR={worst_dual_ccnr:.6f} <= 1")


# ===========================================================================
# Module 12: Theorem F (Cartan-deflated Horodecki_Pbit_R8^2 exact proof)
# ===========================================================================
def run_module_12() -> None:
    print("\n=== MODULE 12: THEOREM F (CARTAN-DEFLATED HORODECKI_PBIT_R8^2) ===")
    rho_pbit = build_horodecki_pbit()
    C2 = choi_compose(rho_pbit, rho_pbit)
    C2 = 0.5 * (C2 + C2.conj().T) / np.real(np.trace(C2))
    C16 = 16.0 * C2

    paulis = {"I": I2, "X": SX, "Y": SY, "Z": SZ}
    def K4(s1: str, s2: str) -> np.ndarray:
        return np.kron(np.kron(paulis[s1[0]], paulis[s1[1]]), np.kron(paulis[s2[0]], paulis[s2[1]]))

    p = 2.0 - np.sqrt(2.0)
    a = p * p
    beta = (1.0 - 2.0 * p) ** 2
    check(abs(a - (6.0 - 4.0 * np.sqrt(2.0))) < 1e-14, "a = 6 - 4 sqrt(2)")
    check(abs(beta - (17.0 - 12.0 * np.sqrt(2.0))) < 1e-14, "beta = 17 - 12 sqrt(2)")

    recon = (
        K4("II", "II")
        + (a / 2.0) * (K4("IZ", "IZ") + K4("ZZ", "ZZ"))
        + beta * K4("ZI", "ZI")
        + (a / 4.0) * (
            K4("XI", "XI") + K4("XX", "XX") - K4("XY", "XY") + K4("XZ", "XZ")
            - K4("YI", "YI") - K4("YX", "YX") + K4("YY", "YY") - K4("YZ", "YZ")
        )
    )
    pauli_err = float(norm(C16 - recon))
    check(pauli_err < 1e-13, f"Exact Pauli anatomy of 16 C_pbit^2 err={pauli_err}")

    D_cl = np.zeros((16, 16), dtype=complex)
    for i in range(4):
        D_cl[i * 4 + i, i * 4 + i] = 4.0
    check(norm(D_cl - (K4("II", "II") + K4("IZ", "IZ") + K4("ZZ", "ZZ") + K4("ZI", "ZI"))) < 1e-15, "D_cl Pauli identity")

    R_lem2 = (C16 - beta * D_cl) / (1.0 - beta)
    check(norm(trB(R_lem2) / 4.0 - I4) < 1e-14 and norm(trA(R_lem2) / 4.0 - I4) < 1e-14, "R_Lem2 marginals I_4")
    check(abs((3.0 * a - 2.0 * beta) - (1.0 - beta)) < 1e-14, "Exact sum |gamma_l| = 1")
    l2_orig, _ = lemma2_direct_ratio(C2)
    l2_def, _ = lemma2_direct_ratio(R_lem2 / 16.0)
    check(abs(l2_orig - (35.0 - 24.0 * np.sqrt(2.0))) < 1e-12, "Original Lemma 2 ratio = 35 - 24 sqrt(2)")
    check(abs(l2_def - 1.0) < 1e-12, f"Deflated Lemma 2 ratio must be exact 1, got {l2_def}")
    print(f"  16 C_pbit^2 Pauli recon err={pauli_err:.2e}; orig Lem2={l2_orig:.12f}, deflated Lem2={l2_def:.12f} (exact 1)")


# ===========================================================================
# Module 13: Theorem G (Universal Breuer-Hall CP & O(5)-rotated witness no-go)
# ===========================================================================
def run_module_13(rng: np.random.Generator) -> None:
    print("\n=== MODULE 13: THEOREM G (UNIVERSAL BREUER-HALL CP & WITNESS NO-GO) ===")
    check(norm(W_BH - 0.5 * (np.eye(16) - sum(np.kron(g.T, g) for g in GAMMAS))) < 1e-15, "W_BH exact Clifford expansion")

    def apply_id_Rbh(C: np.ndarray, d1: int) -> np.ndarray:
        IV = np.kron(np.eye(d1), V_SYMP)
        return np.kron(trB(C, d1, 4), I4) - C - IV.conj().T @ ptB(C, d1, 4) @ IV

    min_cp = 1e9
    min_ppt = 1e9
    min_o5_wit = 1e9
    for d1, m in [(2, 4), (3, 4), (4, 4), (5, 4), (4, 6), (4, 8), (6, 5)]:
        for _ in range(25):
            Z1 = rng.standard_normal((d1 * m, m + 1)) + 1j * rng.standard_normal((d1 * m, m + 1))
            C1 = Z1 @ Z1.conj().T
            for _ in range(20):
                C1 = proj_psd(C1)
                C1 = ptB(proj_psd(ptB(C1, d1, m)), d1, m)
            lm = min(min_eig(C1), min_eig(ptB(C1, d1, m)))
            if lm < 0:
                C1 += (-lm + 1e-11) * np.eye(d1 * m)

            Z2 = rng.standard_normal((m * 4, m + 1)) + 1j * rng.standard_normal((m * 4, m + 1))
            C2 = Z2 @ Z2.conj().T
            for _ in range(20):
                C2 = proj_psd(C2)
                C2 = ptB(proj_psd(ptB(C2, m, 4)), m, 4)
            lm = min(min_eig(C2), min_eig(ptB(C2, m, 4)))
            if lm < 0:
                C2 += (-lm + 1e-11) * np.eye(m * 4)

            Comp = choi_compose(C2, C1, d1, m, 4)
            Comp = 0.5 * (Comp + Comp.conj().T) / np.real(np.trace(Comp))
            Rcomp = apply_id_Rbh(Comp, d1)
            min_cp = min(min_cp, min_eig(Rcomp))
            min_ppt = min(min_ppt, min_eig(ptB(Rcomp, d1, 4)))

            # Random O(5)-rotated + locally filtered witness W_O and W_O^TB
            Q_orth, _ = np.linalg.qr(rng.standard_normal((5, 5)))
            W_O = 0.5 * (np.eye(16, dtype=complex) - sum(
                np.kron(GAMMAS[k].T, sum(Q_orth[k, j] * GAMMAS[j] for j in range(5))) for k in range(5)
            ))
            U_loc = rng.standard_normal((d1, 4)) + 1j * rng.standard_normal((d1, 4))
            W_loc = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
            UW = np.kron(U_loc, W_loc)
            val_wo = float(np.real(np.trace(UW @ W_O @ UW.conj().T @ Comp)))
            val_wo_tb = float(np.real(np.trace(UW @ ptB(W_O) @ UW.conj().T @ Comp)))
            min_o5_wit = min(min_o5_wit, val_wo, val_wo_tb)

    check(min_cp > -1e-12, f"Theorem G CP violation {min_cp}")
    check(min_ppt > -1e-12, f"Theorem G PPT violation {min_ppt}")
    check(min_o5_wit > -1e-12, f"Theorem G O(5)-rotated witness violation {min_o5_wit}")
    print(f"  175 M_d1->M_m->M_4 PPT pairs: min_eig((id x R_BH)(Comp))={min_cp:+.4e}, PT={min_ppt:+.4e}, min O(5)-witness={min_o5_wit:+.4e}")


# ===========================================================================
# Module 14: Theorem H (Nonlinear sp(2) criterion S_E <= 2 F_0 & exact Z[i] witness)
# ===========================================================================
def run_module_14(rng: np.random.Generator) -> None:
    print("\n=== MODULE 14: THEOREM H (S_E <= 2 F_0 CRITERION & ZERO-FLOAT Z[i] WITNESS) ===")
    R_s = np.array(EXACT_WITNESS_R, dtype=int)
    I_s = np.array(EXACT_WITNESS_I, dtype=int)
    check(R_s.shape == (16, 16) and I_s.shape == (16, 16), "Embedded witness shape 16x16")
    check(np.array_equal(R_s, R_s.T) and np.array_equal(I_s, -I_s.T), "Embedded witness exact Hermitian Z[i]")
    check(int(np.trace(R_s)) == 80034, "Exact trace Tr(C_int) = 80034")

    def herm_to_real2n(Rm: np.ndarray, Im: np.ndarray) -> np.ndarray:
        n = Rm.shape[0]
        M = np.zeros((2 * n, 2 * n), dtype=int)
        M[:n, :n] = Rm
        M[:n, n:] = -Im
        M[n:, :n] = Im
        M[n:, n:] = Rm
        return M

    def exact_ldlt(M_frac: list[list[Fraction]]) -> list[Fraction]:
        n = len(M_frac)
        L = [[Fraction(0)] * n for _ in range(n)]
        D = [Fraction(0)] * n
        for j in range(n):
            D[j] = M_frac[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
            check(D[j] != 0, f"Exact LDL^T nonzero pivot {j}")
            L[j][j] = Fraction(1)
            for i in range(j + 1, n):
                L[i][j] = (M_frac[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
        for i in range(n):
            for j in range(n):
                if sum(L[i][k] * D[k] * L[j][k] for k in range(n)) != M_frac[i][j]:
                    raise AssertionError(f"Exact LDL^T reconstruction mismatch at ({i},{j})")
        return D

    M1 = [[Fraction(int(x)) for x in row] for row in herm_to_real2n(R_s, I_s)]
    D1 = exact_ldlt(M1)
    check(all(d > 0 for d in D1), "Zero-float exact Q LDL^T certifies C_int > 0")

    Rt = R_s.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    It = I_s.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    M2 = [[Fraction(int(x)) for x in row] for row in herm_to_real2n(Rt, It)]
    D2 = exact_ldlt(M2)
    check(all(d > 0 for d in D2), "Zero-float exact Q LDL^T certifies C_int^TB > 0")

    # Exact rational 8x8 real representation of 2 F_0 - S_E
    Ls_R = [np.round(L.real).astype(int) for L in LS]
    Ls_I = [np.round(L.imag).astype(int) for L in LS]
    F0_R = [[sum(int(R_s[i * 4 + k, j * 4 + k]) for k in range(4)) for j in range(4)] for i in range(4)]
    F0_I = [[sum(int(I_s[i * 4 + k, j * 4 + k]) for k in range(4)) for j in range(4)] for i in range(4)]

    def to_real8(Mr, Mi) -> list[list[Fraction]]:
        M = [[Fraction(0)] * 8 for _ in range(8)]
        for i in range(4):
            for j in range(4):
                M[i][j] = Fraction(Mr[i][j])
                M[i + 4][j + 4] = Fraction(Mr[i][j])
                M[i][j + 4] = Fraction(-Mi[i][j])
                M[i + 4][j] = Fraction(Mi[i][j])
        return M

    def mat_inv_frac(M: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(M)
        A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for c in range(n):
            piv = next(r for r in range(c, n) if A[r][c] != 0)
            A[c], A[piv] = A[piv], A[c]
            pv = A[c][c]
            A[c] = [x / pv for x in A[c]]
            for r in range(n):
                if r != c and A[r][c] != 0:
                    fac = A[r][c]
                    A[r] = [A[r][j] - fac * A[c][j] for j in range(2 * n)]
        return [row[n:] for row in A]

    def mm_frac(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    F0_8 = to_real8(F0_R, F0_I)
    F0_inv8 = mat_inv_frac(F0_8)
    SE_8 = [[Fraction(0)] * 8 for _ in range(8)]
    for LR, LI in zip(Ls_R, Ls_I):
        ER = [[0] * 4 for _ in range(4)]
        EI = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                sr = si = 0
                for x in range(4):
                    for y in range(4):
                        cr, ci = int(R_s[i * 4 + x, j * 4 + y]), int(I_s[i * 4 + x, j * 4 + y])
                        lr, li = int(LR[y, x]), int(LI[y, x])
                        sr += cr * lr - ci * li
                        si += cr * li + ci * lr
                ER[i][j] = sr
                EI[i][j] = si
        E8 = to_real8(ER, EI)
        term = mm_frac(mm_frac(E8, F0_inv8), E8)
        for i in range(8):
            for j in range(8):
                SE_8[i][j] += term[i][j]
    Diff8 = [[2 * F0_8[i][j] - SE_8[i][j] for j in range(8)] for i in range(8)]
    D_diff = exact_ldlt(Diff8)
    check(min(D_diff) < 0, f"Exact rational 2 F_0 - S_E must have negative pivot, got {min(D_diff)}")

    # Independent float64 cross-checks: rE, CCNR, CMC, BH, DPS-2, and C_int^2
    C_fl = R_s.astype(float) + 1j * I_s.astype(float)
    Cn = C_fl / np.real(np.trace(C_fl))
    m_w = clifford_metrics(C_fl, C_fl, I4)
    Fh_w = psd_inv_sqrt(m_w["F0"])
    rE_val = max_eig(Fh_w @ m_w["SE"] @ Fh_w)
    rF_val = max_eig(Fh_w @ m_w["SF"] @ Fh_w)
    ccnr_w = ccnr_norm(Cn)
    cmc_w = cmc_val(Cn)
    bh_w = float(np.real(np.trace(W_BH @ Cn)))
    bh_tb_w = float(np.real(np.trace(ptB(W_BH) @ Cn)))
    check(rE_val > 2.002 and rF_val < 1.0, f"rE={rE_val}, rF={rF_val}")
    check(ccnr_w < 1.0 and cmc_w < 0.0 and bh_w > 0.0 and bh_tb_w > 0.0, "Escapes CCNR, CMC, BH, BH^TB")
    st_w, _, w_dps, _, _ = dps2_solve(Cn, max_iter=200, check_every=50)
    check(st_w == "ENTANGLED_CERTIFIED" and w_dps < -5e-4, f"DPS-2 corroboration on C_int ({st_w}, {w_dps})")
    C_sq = choi_compose(Cn, Cn)
    C_sq = 0.5 * (C_sq + C_sq.conj().T) / np.real(np.trace(C_sq))
    st_sq, res_sq, _, _, _ = dps2_solve(C_sq, max_iter=200, check_every=50)
    check(st_sq == "FEASIBLE" and ccnr_norm(C_sq) < 0.5, f"C_int^2 DPS-2 FEASIBLE ({st_sq}, res={res_sq})")

    # Verify separable bound S_E <= 2 F_0 across 500 random separable d x 4 states (d = 1..5)
    max_sep_rE = 0.0
    for d in [1, 2, 3, 4, 5]:
        for _ in range(100):
            k = int(rng.integers(1, 2 * d + 2))
            Csep = np.zeros((4 * d, 4 * d), dtype=complex)
            for _ in range(k):
                a = rng.standard_normal(d) + 1j * rng.standard_normal(d)
                b = rng.standard_normal(4) + 1j * rng.standard_normal(4)
                Csep += np.kron(np.outer(a, a.conj()), np.outer(b, b.conj()))
            F0s = trB(Csep, d, 4)
            Fhs = psd_inv_sqrt(F0s, tol=1e-11)
            Ess = [trB(Csep @ np.kron(np.eye(d), L), d, 4) for L in LS]
            SEs = sum(Ea @ Fhs @ Fhs @ Ea for Ea in Ess)
            max_sep_rE = max(max_sep_rE, max_eig(Fhs @ SEs @ Fhs))
    check(max_sep_rE <= 2.0 + 1e-12, f"Separable bound S_E <= 2 F_0 violated: {max_sep_rE}")
    print(f"  Exact Q LDL^T: min_piv(C_int)={float(min(D1)):.4f}>0, min_piv(C_int^TB)={float(min(D2)):.4f}>0, min_piv(2F0-SE)={float(min(D_diff)):+.4f}<0")
    print(f"  Witness invariants: rE={rE_val:.8f}>2, rF={rF_val:.6f}, CCNR={ccnr_w:.6f}, CMC={cmc_w:.6f}, BH={bh_w:+.6f}, DPS-2 w={w_dps:.6f}")
    print(f"  500 separable d x 4 tests: max rE={max_sep_rE:.8f} (<=2); C_int^2 DPS-2={st_sq} (res={res_sq:.2e})")


def main() -> int:
    rng = np.random.default_rng(20261211)
    run_module_1(rng)
    run_module_2(rng)
    run_module_3(rng)
    run_module_4(rng)
    run_module_5(rng)
    run_module_6()
    run_module_7()
    run_module_8(rng)
    run_module_9()
    run_module_10(rng)
    run_module_11(rng)
    run_module_12()
    run_module_13(rng)
    run_module_14(rng)
    print(f"\nALL 14 MODULES PASSED: {ASSERTION_COUNT} strict assertions, 0 failures.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
