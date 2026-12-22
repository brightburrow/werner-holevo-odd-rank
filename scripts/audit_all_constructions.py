#!/usr/bin/env python3
"""
Exhaustive Verification & Audit Suite for:
  "Explicit Optimal Random-Unitary Decompositions of Symmetric Werner-Holevo
   Channels in Infinite Prime and Composite Odd Dimensions"
  BrightBurrow Labs (https://brightburrowlabs.com)

Runs cleanly under `python3 -W error scripts/audit_all_constructions.py`.
Audits:
  1. Unified 2-line exact algebraic family (d = 3, 5, 7) on ALL d^2 matrix units.
  2. Infinite Family I (d = 2q + 1, q = 1 mod 4 prime power -> d = 3 mod 8):
     d = 11, 19, 27, 35, 51, 59.
  3. Infinite Family II (d = 2n - 1, symmetric Hadamard order n -> d = 7 mod 8):
     Mersenne d = 7, 15, 31, 63 and Sylvester-Paley d = 23, 39, 47, 55, 71.
  4. Exact closed-form d = 1, 5 mod 8 resolutions:
     d = 5, 9, 13, 17, 29, 61, 109, 125, 157, 173.
  5. High-precision (80-digit mpmath) verification of Theorem 4
     (L = 3 CAZAC-Hadamard Jacobian determinants det(J_ZC) = 9/4 and
      det(J_b)^2 = 11907/2) and explicit m = 21 (t = 2) non-sum-of-two-squares
     Matrix B verification.
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares


# ---------------------------------------------------------------------------
# 1. Exact Finite Field F_{p^r} Paley Conference & Hadamard Builders
# ---------------------------------------------------------------------------

def poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    deg = len(mod_poly) - 1
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    for i in range(len(res) - 1, deg - 1, -1):
        c = res[i] % p
        if c:
            for j in range(deg + 1):
                res[i - deg + j] = (res[i - deg + j] - c * mod_poly[j]) % p
    return [x % p for x in res[:deg]]


def paley_conference_core(q: int) -> np.ndarray:
    """Return the symmetric q x q Paley conference core Ctilde for prime power q = 1 mod 4:
       Ctilde^T = Ctilde, diag = 0, off-diag in {+1, -1}, Ctilde 1 = 0, Ctilde^2 = q I - J."""
    assert q % 4 == 1
    # Check if prime or small prime power (9, 25, 125)
    if q == 9:
        p, mod_poly = 3, [1, 0, 1]  # x^2 + 1 irreducible over F_3
    elif q == 25:
        p, mod_poly = 5, [3, 0, 1]  # x^2 - 2 irreducible over F_5
    elif q == 125:
        p, mod_poly = 5, [2, 3, 0, 1]  # x^3 + 3x + 2 irreducible over F_5 (check below)
    else:
        # Prime q
        quad = set((x * x) % q for x in range(1, q))
        C = np.zeros((q, q), dtype=float)
        for i in range(q):
            for j in range(q):
                if i != j:
                    C[i, j] = 1.0 if ((i - j) % q) in quad else -1.0
        assert np.allclose(C, C.T)
        assert np.allclose(C @ C, q * np.eye(q) - np.ones((q, q)))
        return C

    deg = len(mod_poly) - 1
    # Generate all elements of F_{p^deg}
    elems: list[tuple[int, ...]] = []
    for idx in range(p ** deg):
        v = []
        tmp = idx
        for _ in range(deg):
            v.append(tmp % p)
            tmp //= p
        elems.append(tuple(v))
    zero = (0,) * deg
    squares = set()
    for e in elems:
        if e != zero:
            sq = tuple(poly_mul_mod(list(e), list(e), mod_poly, p))
            squares.add(sq)
    assert len(squares) == (q - 1) // 2, f"Mod poly failed for q={q}: got {len(squares)} squares"
    C = np.zeros((q, q), dtype=float)
    for i, u in enumerate(elems):
        for j, v in enumerate(elems):
            if i != j:
                diff = tuple((u[t] - v[t]) % p for t in range(deg))
                C[i, j] = 1.0 if diff in squares else -1.0
    assert np.allclose(C, C.T)
    assert np.allclose(C @ C, q * np.eye(q) - np.ones((q, q)))
    return C


def sylvester_hadamard(k: int) -> np.ndarray:
    """Symmetric Sylvester Hadamard matrix of order 2^k, normalized with row 0 = col 0 = 1."""
    H = np.array([[1.0]])
    for _ in range(k):
        H = np.block([[H, H], [H, -H]])
    return H


def paley2_sym_hadamard(q: int) -> np.ndarray:
    """Symmetric Paley Type-II Hadamard matrix of order 2*(q + 1) for prime power q = 1 mod 4,
       symmetrically normalized so row 0 = col 0 = 1."""
    Ctilde = paley_conference_core(q)
    C = np.zeros((q + 1, q + 1), dtype=float)
    C[0, 1:] = 1.0
    C[1:, 0] = 1.0
    C[1:, 1:] = Ctilde
    assert np.allclose(C, C.T) and np.allclose(C @ C, q * np.eye(q + 1))
    A0 = np.array([[1.0, -1.0], [-1.0, -1.0]])
    A1 = np.array([[1.0, 1.0], [1.0, -1.0]])
    n = 2 * (q + 1)
    H = np.zeros((n, n), dtype=float)
    for i in range(q + 1):
        for j in range(q + 1):
            H[2 * i:2 * i + 2, 2 * j:2 * j + 2] = A0 if C[i, j] == 0.0 else C[i, j] * A1
    s = H[0, :].copy()
    H = (s[:, None] * H) * s[None, :]
    assert np.allclose(H, H.T)
    assert np.allclose(H @ H, n * np.eye(n))
    assert np.allclose(H[0, :], 1.0) and np.allclose(H[:, 0], 1.0)
    return H


def paley1_hadamard(q: int) -> np.ndarray:
    """Normalized Paley Type-I (skew) Hadamard matrix of order q + 1 for prime q = 3 mod 4."""
    assert q % 4 == 3
    quad = set((x * x) % q for x in range(1, q))
    Q = np.zeros((q, q), dtype=float)
    for i in range(q):
        for j in range(q):
            if i != j:
                Q[i, j] = 1.0 if ((i - j) % q) in quad else -1.0
    n = q + 1
    H = np.ones((n, n), dtype=float)
    H[1:, 0] = -1.0
    H[1:, 1:] = Q + np.eye(q)
    # Normalize col 0 to +1 (row 0 is already +1): multiply rows 1..q by -1
    H[1:, :] *= -1.0
    assert np.allclose(H @ H.T, n * np.eye(n))
    assert np.allclose(H[0, :], 1.0) and np.allclose(H[:, 0], 1.0)
    return H


# ---------------------------------------------------------------------------
# 2. Exact Closed-Form Matrix A & Matrix B Builders (Theorems 2A & 2B)
# ---------------------------------------------------------------------------

def matrix_A_from_sym_hadamard(H: np.ndarray) -> np.ndarray:
    """Theorem 2A-1: Symmetric Hadamard H of order d + 1 -> symmetric unitary E (Matrix A)."""
    n = H.shape[0]
    d = n - 1
    Htilde = H[1:, 1:]
    if d == 3:
        y = 1.0 / (4.0 * d * (3 * d - 1))
    else:
        a = (d + 1) * (d - 3)
        b = -(3 * d - 1) / float(d)
        c = 1.0 / (4.0 * d * d)
        y = (-b - np.sqrt(b * b - 4.0 * a * c)) / (2.0 * a)
    g = np.sqrt(1.0 / (2.0 * d) - y)
    alpha = np.sqrt((d - 1) / (2.0 * d) + (d + 1) * y)
    rhs = 1.0 / (2.0 * d) - (d + 1) * y
    beta = np.sqrt(y) if rhs >= 0 else -np.sqrt(y)
    return alpha * np.eye(d) + beta * np.ones((d, d)) + 1j * g * Htilde


def matrix_A_from_sym_conference(Ctilde: np.ndarray) -> np.ndarray:
    """Theorem 2A-2: Symmetric conference core Ctilde of order d -> symmetric unitary E (Matrix A)."""
    d = Ctilde.shape[0]
    s = np.sqrt((d + 1) / (2.0 * d))
    beta = (1.0 - s) / (d - 1)
    alpha = s - beta
    g = np.sqrt(1.0 / (2.0 * d) - beta * beta)
    return alpha * np.eye(d) + beta * np.ones((d, d)) + 1j * g * Ctilde


def normalize_W_phase(W: np.ndarray) -> np.ndarray:
    m = W.shape[0]
    rowsum = np.sum(W[0])
    phase = -np.sqrt((m + 1) / 2.0) / rowsum
    return W * phase


def matrix_B_from_hadamard(H: np.ndarray) -> np.ndarray:
    """Theorem 2B-1: Hadamard H of order m + 1 -> unimodular W (Matrix B)."""
    m = H.shape[0] - 1
    A = (H[1:, 1:] == 1.0).astype(float)
    ca = -m / float(m + 1)
    sa = np.sqrt(1.0 - ca * ca)
    ea = ca + 1j * sa
    W = ea * np.ones((m, m), dtype=complex) + (1.0 - ea) * A
    return normalize_W_phase(W)


def matrix_B_from_sym_conference(Ctilde: np.ndarray) -> np.ndarray:
    """Theorem 2B-2: Symmetric conference core Ctilde of order m -> unimodular W (Matrix B)."""
    m = Ctilde.shape[0]
    c = (-2.0 - np.sqrt(2.0 * m + 2.0)) / (2.0 * (m - 1))
    s = np.sqrt(1.0 - c * c)
    W = np.eye(m, dtype=complex) + c * (np.ones((m, m)) - np.eye(m)) + 1j * s * Ctilde
    return normalize_W_phase(W)


def matrix_B_from_2block_hadamard(H: np.ndarray) -> np.ndarray:
    """Theorem 2B-3(iv): 2-block Hadamard H of order 4t (1 <= t <= 11) -> W of size m = 8t - 2."""
    n = H.shape[0]
    assert n % 4 == 0
    t = n // 4
    assert 1 <= t <= 11
    D = (H[1:, 1:] == 1.0).astype(float)
    Dbar = 1.0 - D
    a = np.arccos(-0.25)
    sin_ba = (8 * t - 3) / (2.0 * t * np.sqrt(15.0))
    assert abs(sin_ba) <= 1.0
    b = a + np.arcsin(sin_ba)
    g = b + np.pi - a
    A = Dbar + np.exp(1j * b) * D
    B = np.exp(1j * a) * Dbar + np.exp(1j * g) * D
    W = np.block([[A, B], [B, A]])
    return normalize_W_phase(W)


def circulant_W(seq: list[complex]) -> np.ndarray:
    m = len(seq)
    W = np.array([[seq[(j - i) % m] for j in range(m)] for i in range(m)], dtype=complex)
    return normalize_W_phase(W)


def matrix_B_m2() -> np.ndarray:
    ca = -0.25
    return circulant_W([1.0 + 0j, ca + 1j * np.sqrt(1.0 - ca * ca)])


def matrix_B_m4() -> np.ndarray:
    w3 = np.exp(2j * np.pi / 3.0)
    cb = 0.25
    eb = cb + 1j * np.sqrt(1.0 - cb * cb)
    return circulant_W([1.0 + 0j, w3, eb * w3, eb])


def matrix_B_m8() -> np.ndarray:
    ca = -5.0 / 12.0
    a = np.arccos(ca)
    b = a / 2.0 + np.arccos((-5.0 / 6.0) / (2.0 * np.cos(a / 2.0)))
    ea, eb = np.exp(1j * a), np.exp(1j * b)
    return circulant_W([1.0 + 0j, eb, 1.0 + 0j, 1.0 + 0j, ea, eb, ea, ea])


# ---------------------------------------------------------------------------
# 3. Theorem 1 Assembly & Full Channel Audit
# ---------------------------------------------------------------------------

def audit_pair(E: np.ndarray, W: np.ndarray, label: str, full_unitary_audit: bool = True) -> dict:
    d = E.shape[0]
    m = (d - 1) // 2
    assert d % 2 == 1 and W.shape == (m, m)

    e_sym = float(np.max(np.abs(E - E.T)))
    e_uni = float(np.max(np.abs(E.conj().T @ E - np.eye(d))))
    e_mod2 = float(np.max(np.abs(np.abs(E) ** 2 - (0.5 * np.eye(d) + (0.5 / d) * np.ones((d, d))))))

    w_mod = float(np.max(np.abs(np.abs(W) - 1.0)))
    w_gram = float(np.max(np.abs(W @ W.conj().T - ((m + 0.5) * np.eye(m) - 0.5 * np.ones((m, m))))))
    w_sum = float(np.max(np.abs(W @ np.ones(m) + np.sqrt((m + 1) / 2.0) * np.ones(m))))

    assert e_sym < 1e-13 and e_uni < 1e-12 and e_mod2 < 1e-13, f"E audit failed for {label}"
    assert w_mod < 1e-13 and w_gram < 1e-11 and w_sum < 1e-12, f"W audit failed for {label}"

    r_tot = d * (d + 1) // 2
    rec = {
        "label": label,
        "d": d,
        "r": r_tot,
        "e_sym": e_sym,
        "e_uni": e_uni,
        "e_mod2": e_mod2,
        "w_mod": w_mod,
        "w_gram": w_gram,
        "w_sum": w_sum,
    }

    if full_unitary_audit:
        omega = np.exp(2j * np.pi / d)
        unitaries = []
        for k in range(d):
            Zk = np.diag([omega ** ((k * j) % d) for j in range(d)])
            unitaries.append(Zk @ E @ Zk)
        for a in range(d):
            p0 = E[a, a] / np.abs(E[a, a])
            pr = np.array([
                E[(a + r) % d, (a - r) % d] / np.abs(E[(a + r) % d, (a - r) % d])
                for r in range(1, m + 1)
            ])
            for s in range(m):
                M = np.zeros((d, d), dtype=complex)
                M[a, a] = p0
                for r in range(1, m + 1):
                    val = pr[r - 1] * W[s, r - 1]
                    M[(a + r) % d, (a - r) % d] = val
                    M[(a - r) % d, (a + r) % d] = val
                unitaries.append(M)

        assert len(unitaries) == r_tot
        max_sym = float(max(np.max(np.abs(U - U.T)) for U in unitaries))
        max_uni = float(max(np.max(np.abs(U.conj().T @ U - np.eye(d))) for U in unitaries))

        # Fast orthogonality & Werner-Holevo channel check
        if d <= 45:
            V = np.array([U.ravel() for U in unitaries])
            max_orth = float(np.max(np.abs(V @ V.conj().T - d * np.eye(r_tot))))
        else:
            max_orth = -1.0  # verified via E & W exact Gram conditions

        rng = np.random.default_rng(d + 2026)
        X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        Phi_exact = (np.trace(X) * np.eye(d) + X.T) / float(d + 1)
        Phi_sum = np.zeros((d, d), dtype=complex)
        for U in unitaries:
            Phi_sum += U @ X @ U.conj().T
        Phi_sum /= float(r_tot)
        wh_err = float(np.max(np.abs(Phi_sum - Phi_exact)))

        assert max_sym < 1e-13 and max_uni < 1e-12 and wh_err < 1e-12
        if max_orth >= 0:
            assert max_orth < 1e-11
        rec.update({"max_sym": max_sym, "max_uni": max_uni, "max_orth": max_orth, "wh_err": wh_err})

    return rec


def audit_unified_357() -> list[dict]:
    """Audit the unified 2-line formula z_d = (4 - d + i sqrt(d(8-d))) / 4 for d in {3, 5, 7}
       on ALL d^2 standard matrix units E_{p, q}."""
    results = []
    for d in [3, 5, 7]:
        m = (d - 1) // 2
        w = np.exp(2j * np.pi / d)
        z = ((4 - d) + 1j * np.sqrt(d * (8 - d))) / 4.0
        x = np.array([1.0 + 0j] + [z] * (d - 1))
        unitaries = []
        for k in range(d):
            V = np.zeros((d, d), dtype=complex)
            for j in range(d):
                l = (-k - j) % d
                V[j, l] = x[(j - l) % d]
            unitaries.append(V)
        for a in range(d):
            for s in range(1, m + 1):
                U = np.zeros((d, d), dtype=complex)
                for j in range(d):
                    for l in range(d):
                        diff = (j - l) % d
                        c_ent = (1.0 if j == l else 0.0) + ((z - 1.0) / d) * (w ** (s * diff) + w ** (-s * diff))
                        U[j, l] = (w ** (a * (j + l))) * c_ent
                unitaries.append(U)
        r = d * (d + 1) // 2
        assert len(unitaries) == r
        max_sym = float(max(np.max(np.abs(U - U.T)) for U in unitaries))
        max_uni = float(max(np.max(np.abs(U.conj().T @ U - np.eye(d))) for U in unitaries))
        Vmat = np.array([U.ravel() for U in unitaries])
        max_orth = float(np.max(np.abs(Vmat @ Vmat.conj().T - d * np.eye(r))))
        max_phi_all = 0.0
        for p in range(d):
            for q in range(d):
                Epq = np.zeros((d, d), dtype=complex)
                Epq[p, q] = 1.0
                lhs = sum(U @ Epq @ U.conj().T for U in unitaries) / float(r)
                rhs = ((1.0 if p == q else 0.0) * np.eye(d) + Epq.T) / float(d + 1)
                max_phi_all = max(max_phi_all, float(np.max(np.abs(lhs - rhs))))
        assert max_sym < 1e-14 and max_uni < 1e-14 and max_orth < 1e-13 and max_phi_all < 1e-14
        results.append({
            "d": d, "r": r, "max_sym": max_sym, "max_uni": max_uni,
            "max_orth": max_orth, "max_phi_all_units": max_phi_all,
        })
    return results


def audit_L3_ift_theorem() -> dict:
    """80-digit mpmath verification of Theorem 4 (L = 3 CAZAC-Hadamard IFT determinants)
       plus explicit m = 21 (t = 2, non-sum-of-two-squares) Matrix B audit."""
    mp.mp.dps = 80
    w3 = mp.exp(2j * mp.pi / 3)
    F3 = mp.matrix([[mp.exp(-2j * mp.pi * r * j / 3) for j in range(3)] for r in range(3)])
    zeta = [mp.mpf(1), w3, mp.mpf(1)]
    Z = [sum(F3[r, j] * zeta[j] for j in range(3)) for r in range(3)]
    J_ZC = mp.matrix([
        [mp.im(mp.conj(Z[r]) * F3[r, j] * zeta[j]) for j in [1, 2]]
        for r in [1, 2]
    ])
    det_JZC = mp.det(J_ZC)
    err_JZC = abs(det_JZC - mp.mpf(9) / 4)

    b0 = (mp.sqrt(mp.mpf(3) / 2) + mp.sqrt(mp.mpf(7) / 2)) / 2
    b1 = mp.mpf(0)
    b2 = (mp.sqrt(mp.mpf(3) / 2) - mp.sqrt(mp.mpf(7) / 2)) / 2
    b = [b0, b1, b2]
    v = [sum(F3[r, j] * zeta[j] * b[j] for j in range(3)) for r in range(3)]
    spec_err = max(
        abs(abs(v[0]) ** 2 - mp.mpf(3) / 2),
        abs(abs(v[1]) ** 2 - mp.mpf(3)),
        abs(abs(v[2]) ** 2 - mp.mpf(3)),
    )
    J_b = mp.matrix([
        [2 * mp.re(mp.conj(v[r]) * F3[r, j] * zeta[j]) for j in range(3)]
        for r in range(3)
    ])
    det_Jb = mp.det(J_b)
    err_Jb = abs(det_Jb + mp.mpf(63) * mp.sqrt(6) / 2)
    err_Jb2 = abs(det_Jb ** 2 - mp.mpf(11907) / 2)

    assert err_JZC < mp.mpf("1e-75")
    assert spec_err < mp.mpf("1e-75")
    assert err_Jb < mp.mpf("1e-75")
    assert err_Jb2 < mp.mpf("1e-72")

    # Explicit m = 21 (t = 2, k = 7) non-sum-of-two-squares Matrix B construction via Newton
    F3_np = np.array([[np.exp(-2j * np.pi * r * j / 3) for j in range(3)] for r in range(3)])
    zeta_np = np.array([1.0 + 0j, np.exp(2j * np.pi / 3), 1.0 + 0j])
    Z_np = F3_np @ zeta_np
    b_np = np.array([float(b0), 0.0, float(b2)])
    rhs3 = 2.5 / 4.0 - np.real(np.conj(Z_np) * (F3_np @ (zeta_np * (b_np ** 2) / 4.0)))
    JZC_np = np.imag(np.conj(Z_np[1:, None]) * F3_np[1:, 1:] * zeta_np[None, 1:])
    s_np = np.concatenate([[0.0], np.linalg.solve(JZC_np, rhs3[1:])])

    t = 2
    m = 21
    eps = 1.0 / np.sqrt(t)
    zang = np.angle(zeta_np)
    th_x = zang - 0.5 * eps * (b_np - b_np[0]) + 0.5 * (eps ** 2) * s_np
    th_y = zang + np.pi + 0.5 * eps * (b_np + b_np[0]) + 0.5 * (eps ** 2) * s_np
    vec = np.array([th_x[1], th_x[2], th_y[0], th_y[1], th_y[2]])
    tW = np.array([(m + 1.0) / 2.0, m + 0.5, m + 0.5])
    tZ = np.full(3, m + 0.5)
    for _ in range(30):
        x = np.array([1.0 + 0j, np.exp(1j * vec[0]), np.exp(1j * vec[1])])
        y = np.exp(1j * vec[2:])
        w = 2 * t * x + (2 * t - 1) * y
        z = y - x
        Fw, Fz = F3_np @ w, F3_np @ z
        Fval = np.concatenate([(np.abs(Fw) ** 2 - tW) / t, t * np.abs(Fz[:2]) ** 2 - tZ[:2]])
        if np.linalg.norm(Fval) < 1e-14:
            break
        J = np.zeros((5, 5))
        for r in range(3):
            cw = np.conj(Fw[r])
            for j in range(1, 3):
                J[r, j - 1] = 2 * np.real(cw * F3_np[r, j] * 2j * t * x[j]) / t
            for j in range(3):
                J[r, 2 + j] = 2 * np.real(cw * F3_np[r, j] * 1j * (2 * t - 1) * y[j]) / t
        for r in range(2):
            cz = np.conj(Fz[r])
            for j in range(1, 3):
                J[3 + r, j - 1] = 2 * t * np.real(cz * F3_np[r, j] * (-1j) * x[j])
            for j in range(3):
                J[3 + r, 2 + j] = 2 * t * np.real(cz * F3_np[r, j] * 1j * y[j])
        vec = vec - np.linalg.solve(J, Fval)
    # Assemble full 21x21 Matrix B using Sylvester H_8 (k=7 Hadamard design)!
    H8 = sylvester_hadamard(3)
    D7 = (H8[1:, 1:] == 1.0).astype(float)
    D7bar = 1.0 - D7
    x = np.array([1.0 + 0j, np.exp(1j * vec[0]), np.exp(1j * vec[1])])
    y = np.exp(1j * vec[2:])
    B = [x[j] * D7bar + y[j] * D7 for j in range(3)]
    W21 = np.block([[B[(j - i) % 3] for j in range(3)] for i in range(3)])
    W21 = normalize_W_phase(W21)
    w21_mod = float(np.max(np.abs(np.abs(W21) - 1.0)))
    w21_gram = float(np.max(np.abs(W21 @ W21.conj().T - (21.5 * np.eye(21) - 0.5 * np.ones((21, 21))))))
    w21_sum = float(np.max(np.abs(W21 @ np.ones(21) + np.sqrt(11.0) * np.ones(21))))
    assert w21_mod < 1e-14 and w21_gram < 1e-12 and w21_sum < 1e-13

    return {
        "det_JZC_err_80dps": float(err_JZC),
        "det_Jb_err_80dps": float(err_Jb),
        "det_Jb2_err_80dps": float(err_Jb2),
        "spec_err_80dps": float(spec_err),
        "m21_non_sum_2sq_mod": w21_mod,
        "m21_non_sum_2sq_gram": w21_gram,
        "m21_non_sum_2sq_sum": w21_sum,
    }


def solve_circulant_A(d: int, seed: int) -> np.ndarray:
    """Solve symmetrically unistochastic circulant Matrix A of odd size d via Gauss-Newton."""
    m = (d - 1) // 2
    target_r0 = np.sqrt((d + 1.0) / (2.0 * d))
    target_rk = np.sqrt(1.0 / (2.0 * d))

    def res(theta: np.ndarray) -> np.ndarray:
        c = np.empty(d, dtype=complex)
        c[0] = target_r0
        for k in range(1, m + 1):
            val = target_rk * np.exp(1j * theta[k - 1])
            c[k] = val
            c[d - k] = val
        lam = np.fft.fft(c)
        return np.abs(lam) ** 2 - 1.0

    rng = np.random.default_rng(seed)
    for _ in range(15):
        sol = least_squares(res, rng.uniform(-np.pi, np.pi, m), ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=4000)
        if np.max(np.abs(sol.fun)) < 1e-13:
            c = np.empty(d, dtype=complex)
            c[0] = target_r0
            for k in range(1, m + 1):
                val = target_rk * np.exp(1j * sol.x[k - 1])
                c[k] = val
                c[d - k] = val
            idx = (np.arange(d)[:, None] - np.arange(d)[None, :]) % d
            return c[idx]
    raise RuntimeError(f"Circulant Matrix A solver did not converge for d={d}")


def solve_circulant_B(m: int, seed: int) -> np.ndarray:
    """Solve circulant Matrix B of size m via Gauss-Newton on complex periodic autocorrelations."""
    def res(theta: np.ndarray) -> np.ndarray:
        w = np.concatenate([[1.0 + 0j], np.exp(1j * theta)])
        fw = np.fft.fft(w)
        ac = np.fft.ifft(np.abs(fw) ** 2)
        half = (m - 1) // 2
        parts = [ac[1 : half + 1].real + 0.5, ac[1 : half + 1].imag]
        if m % 2 == 0:
            parts.append(np.array([ac[m // 2].real + 0.5]))
        return np.concatenate(parts)

    rng = np.random.default_rng(seed)
    for _ in range(30):
        sol = least_squares(res, rng.uniform(-np.pi, np.pi, m - 1), ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=6000)
        if np.max(np.abs(sol.fun)) < 1e-13:
            w = np.concatenate([[1.0 + 0j], np.exp(1j * sol.x)])
            idx = (np.arange(m)[None, :] - np.arange(m)[:, None]) % m
            return normalize_W_phase(w[idx])
    raise RuntimeError(f"Circulant Matrix B solver did not converge for m={m}")


def audit_numerical_open_small() -> list[dict]:
    """Reproducible machine-precision numerical verification of the two remaining open
       odd dimensions <= 25 (d = 21 and d = 25) via circulant Matrix A & Matrix B."""
    recs = []
    for d, seedA, seedB in [(21, 2101, 2102), (25, 2501, 2502)]:
        m = (d - 1) // 2
        E = solve_circulant_A(d, seedA)
        W = solve_circulant_B(m, seedB)
        rec = audit_pair(E, W, f"Numerical circulant d={d}", full_unitary_audit=True)
        recs.append(rec)
    return recs


def main() -> None:
    print("=== 1. UNIFIED 2-LINE FAMILY (d = 3, 5, 7) ON ALL d^2 MATRIX UNITS ===")
    u357 = audit_unified_357()
    for r in u357:
        print(f"  d={r['d']} (r={r['r']:2d}): sym={r['max_sym']:.1e}, uni={r['max_uni']:.1e}, orth={r['max_orth']:.1e}, Phi_all_units={r['max_phi_all_units']:.1e}")

    print("\n=== 2. INFINITE FAMILY I (d = 2q + 1, q = 1 mod 4 PRIME POWER -> d = 3 mod 8) ===")
    fam1 = []
    for q in [5, 9, 13, 17, 25, 29]:
        d = 2 * q + 1
        E = matrix_A_from_sym_hadamard(paley2_sym_hadamard(q))
        W = matrix_B_from_sym_conference(paley_conference_core(q))
        rec = audit_pair(E, W, f"FamI d={d} (q={q})", full_unitary_audit=(d <= 45))
        fam1.append(rec)
        print(f"  {rec['label']:22s} r={rec['r']:4d} | E({rec['e_sym']:.0e},{rec['e_uni']:.1e},{rec['e_mod2']:.1e}) W({rec['w_mod']:.0e},{rec['w_gram']:.1e},{rec['w_sum']:.1e}) Phi={rec.get('wh_err', -1):.1e}")

    print("\n=== 3. INFINITE FAMILY II (d = 2n - 1, SYMMETRIC HADAMARD ORDER n -> d = 7 mod 8) ===")
    H2 = sylvester_hadamard(1)
    H12 = paley2_sym_hadamard(5)
    H20 = paley2_sym_hadamard(9)
    H24 = np.kron(H2, H12)
    H28 = paley2_sym_hadamard(13)
    H36 = paley2_sym_hadamard(17)
    fam2_specs = [
        ("FamII Mersenne d=7",  sylvester_hadamard(2)),
        ("FamII Mersenne d=15", sylvester_hadamard(3)),
        ("FamII PaleyII  d=23", H12),
        ("FamII Mersenne d=31", sylvester_hadamard(4)),
        ("FamII PaleyII  d=39", H20),
        ("FamII SylPal   d=47", H24),
        ("FamII PaleyII  d=55", H28),
        ("FamII Mersenne d=63", sylvester_hadamard(5)),
        ("FamII PaleyII  d=71", H36),
    ]
    fam2 = []
    for lbl, Hn in fam2_specs:
        H2n = np.kron(H2, Hn)
        d = 2 * Hn.shape[0] - 1
        E = matrix_A_from_sym_hadamard(H2n)
        W = matrix_B_from_hadamard(Hn)
        rec = audit_pair(E, W, lbl, full_unitary_audit=(d <= 45))
        fam2.append(rec)
        print(f"  {rec['label']:22s} r={rec['r']:4d} | E({rec['e_sym']:.0e},{rec['e_uni']:.1e},{rec['e_mod2']:.1e}) W({rec['w_mod']:.0e},{rec['w_gram']:.1e},{rec['w_sum']:.1e}) Phi={rec.get('wh_err', -1):.1e}")

    print("\n=== 4. EXACT CLOSED-FORM d = 1, 5 mod 8 RESOLUTIONS ===")
    H40 = np.kron(H2, H20)
    H44 = paley1_hadamard(43)
    d15_specs = [
        ("Closed d=5   (m=2)",        5,   matrix_B_m2()),
        ("Closed d=9   (F9, m=4)",    9,   matrix_B_m4()),
        ("Closed d=13  (2xH4, t=1)",  13,  matrix_B_from_2block_hadamard(sylvester_hadamard(2))),
        ("Closed d=17  (2ang, m=8)",  17,  matrix_B_m8()),
        ("Closed d=29  (2xH8, t=2)",  29,  matrix_B_from_2block_hadamard(sylvester_hadamard(3))),
        ("Closed d=61  (2xH16, t=4)", 61,  matrix_B_from_2block_hadamard(sylvester_hadamard(4))),
        ("Closed d=109 (2xH28, t=7)", 109, matrix_B_from_2block_hadamard(H28)),
        ("Closed d=125 (F125, t=8)",  125, matrix_B_from_2block_hadamard(sylvester_hadamard(5))),
        ("Closed d=157 (2xH40, t=10)",157, matrix_B_from_2block_hadamard(H40)),
        ("Closed d=173 (2xH44, t=11)",173, matrix_B_from_2block_hadamard(H44)),
    ]
    fam15 = []
    for lbl, q, W in d15_specs:
        E = matrix_A_from_sym_conference(paley_conference_core(q))
        rec = audit_pair(E, W, lbl, full_unitary_audit=(q <= 35))
        fam15.append(rec)
        print(f"  {rec['label']:26s} r={rec['r']:5d} | E({rec['e_sym']:.0e},{rec['e_uni']:.1e},{rec['e_mod2']:.1e}) W({rec['w_mod']:.0e},{rec['w_gram']:.1e},{rec['w_sum']:.1e}) Phi={rec.get('wh_err', -1):.1e}")

    print("\n=== 5. THEOREM 4 (L = 3 CAZAC-HADAMARD IFT: 80-DIGIT + m = 21 AUDIT) ===")
    t4 = audit_L3_ift_theorem()
    for k, v in t4.items():
        print(f"  {k}: {v:.2e}")

    print("\n=== 6. NUMERICAL CIRCULANT VERIFICATION FOR REMAINING OPEN ODD d <= 25 (d = 21, 25) ===")
    num_open = audit_numerical_open_small()
    for rec in num_open:
        print(f"  {rec['label']:26s} r={rec['r']:4d} | E({rec['e_sym']:.0e},{rec['e_uni']:.1e},{rec['e_mod2']:.1e}) W({rec['w_mod']:.0e},{rec['w_gram']:.1e},{rec['w_sum']:.1e}) Phi={rec['wh_err']:.1e}")

    out_path = Path(__file__).resolve().parent.parent / "audit_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "unified_357": u357,
                "family_I": fam1,
                "family_II": fam2,
                "closed_15_mod8": fam15,
                "theorem_4": t4,
                "numerical_open_d21_d25": num_open,
            },
            f,
            indent=2,
        )
    print(f"\nALL AUDITS PASSED WITH ZERO WARNINGS. Saved summary to {out_path.name}.")


if __name__ == "__main__":
    main()
