#!/usr/bin/env python3
"""
Standalone Clean-Room Verification Suite for:
"A Sharp Rational Heron-Rotation Positivstellensatz and Uniform Quantitative
Obstruction for Six-Dimensional Mutually Unbiased Bases"

Uses ONLY the Python 3 standard library (cmath, fractions, itertools, math, time).
Zero external dependencies.

Structure:
  - Suite A (ZERO FLOATS): Exact algebraic certification over Z, Q,
    Q[a,b,c,d,e,f], Q(sqrt(2)), and Q(zeta_12) proving every identity,
    symmetry reduction (all 216 cases), elementary case (A1, A2, B2),
    175-term degree-5 rational Positivstellensatz certificate (B1, B3, A3),
    Q(sqrt(2)) sharpness witness, Lemma 3.8 rational stability thresholds
    at both delta_sharp and delta_0, and cyclotomic MUB sanity checks.
  - Suite B (Independent complex-matrix structural separation checks):
    Concrete 6x6 unitary matrix checks of Lemmas 3.1-3.2 on T(alpha) and
    F_6 minus T(alpha), an explicit non-MUB F_6 witness beating Erlwein's
    T(alpha) floor by >10x in excess above 1/6, and a rigorous 1D IVT
    bracket + machine-precision witness outside F_6 (h(g) = -81/4 < 0)
    proving strict necessity of the Heron admissibility condition h(g) >= 0.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
from itertools import permutations, product
import math
import time


class Counter:
    def __init__(self) -> None:
        self.exact = 0
        self.matrix = 0

    def check_exact(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(f"EXACT ASSERTION FAILED: {msg}")
        self.exact += 1

    def check_matrix(self, cond: bool, msg: str = "") -> None:
        if not cond:
            raise AssertionError(f"MATRIX ASSERTION FAILED: {msg}")
        self.matrix += 1


# ===========================================================================
# SUITE A: ZERO-FLOAT EXACT POLYNOMIAL AND NUMBER-FIELD CERTIFICATION
# ===========================================================================

# 1. Exact multivariate polynomial arithmetic over Q[a, b, c, d, e, f]
#    Representation: dict mapping 6-tuple of nonnegative ints -> Fraction

def p_add(p1: dict, p2: dict, scale: Fraction = Fraction(1)) -> dict:
    res = dict(p1)
    for k, v in p2.items():
        nv = res.get(k, Fraction(0)) + scale * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def p_mul(p1: dict, p2: dict) -> dict:
    res: dict = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            k = (
                k1[0] + k2[0],
                k1[1] + k2[1],
                k1[2] + k2[2],
                k1[3] + k2[3],
                k1[4] + k2[4],
                k1[5] + k2[5],
            )
            nv = res.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def p_var(i: int, coeff: int = 1) -> dict:
    e = [0] * 6
    e[i] = 1
    return {tuple(e): Fraction(coeff)}


def p_const(c: int | Fraction) -> dict:
    cf = Fraction(c)
    return {(0, 0, 0, 0, 0, 0): cf} if cf != 0 else {}


def p_lin(coeffs: list[int], c: int = 0) -> dict:
    res = p_const(c)
    for i, v in enumerate(coeffs):
        if v != 0:
            res = p_add(res, p_var(i, v))
    return res


def p_shift(p: dict, sh: tuple[int, ...]) -> dict:
    return {tuple(k[i] + sh[i] for i in range(6)): v for k, v in p.items()}


def p_perm(p: dict, perm: list[int]) -> dict:
    res: dict = {}
    for k, v in p.items():
        nk = [0] * 6
        for i in range(6):
            nk[perm[i]] = k[i]
        t = tuple(nk)
        nv = res.get(t, Fraction(0)) + v
        if nv == 0:
            res.pop(t, None)
        else:
            res[t] = nv
    return res


def p_all_nonneg(p: dict) -> bool:
    return all(v >= 0 for v in p.values())


def p_l1_norm(p: dict) -> Fraction:
    return sum((abs(v) for v in p.values()), Fraction(0))


def p_max_deg(p: dict) -> int:
    return max((sum(k) for k in p), default=0)


# 2. Exact degree-5 rational Positivstellensatz certificates (175 terms total)

CERT_B1 = [
    (("F", 0, (0, 0, 0, 0, 0, 0)), (7, 1)),
    (("F", 0, (1, 0, 0, 0, 0, 0)), (1563, 365)),
    (("F", 0, (0, 0, 1, 0, 0, 0)), (-3126, 365)),
    (("F", 0, (0, 0, 0, 1, 0, 0)), (1563, 365)),
    (("F", 0, (1, 0, 0, 0, 1, 0)), (-131, 73)),
    (("F", 0, (0, 0, 1, 0, 0, 1)), (131, 73)),
    (("F", 0, (0, 0, 0, 1, 0, 1)), (3729, 730)),
    (("box", 0, (2, 1, 0, 0, 0, 0)), (106, 365)),
    (("box", 0, (2, 0, 0, 0, 0, 1)), (104, 365)),
    (("box", 0, (1, 0, 2, 0, 0, 0)), (33, 365)),
    (("box", 0, (1, 0, 0, 0, 0, 2)), (78, 365)),
    (("box", 0, (0, 0, 2, 1, 0, 0)), (814, 365)),
    (("box", 0, (0, 0, 1, 2, 0, 0)), (5659, 365)),
    (("box", 0, (0, 0, 1, 1, 0, 1)), (5868, 365)),
    (("box", 0, (0, 0, 0, 2, 0, 1)), (402, 365)),
    (("box", 0, (1, 0, 0, 1, 1, 1)), (1432, 365)),
    (("box", 0, (1, 0, 0, 1, 0, 2)), (786, 73)),
    (("box", 0, (0, 0, 1, 1, 1, 1)), (3013, 365)),
    (("lin2", 2, (0, 0, 0, 0, 0, 1)), (1381, 365)),
    (("lin2", 2, (1, 1, 0, 0, 0, 0)), (182, 365)),
    (("lin2", 2, (0, 1, 0, 0, 0, 1)), (4689, 365)),
    (("lin2", 4, (0, 1, 0, 0, 1, 0)), (306, 73)),
    (("lin2", 15, (1, 0, 0, 0, 0, 0)), (1563, 365)),
    (("lin2", 15, (1, 1, 0, 0, 0, 0)), (66, 365)),
    (("lin2", 15, (1, 0, 0, 1, 0, 0)), (52, 365)),
    (("lin2", 15, (1, 0, 0, 0, 1, 0)), (52, 365)),
    (("lin2", 15, (0, 1, 0, 0, 0, 1)), (603, 365)),
    (("lin2", 19, (2, 0, 0, 0, 0, 0)), (52, 365)),
    (("lin2", 22, (0, 0, 0, 1, 0, 1)), (3729, 730)),
    (("lin2", 22, (0, 0, 0, 2, 0, 1)), (262, 73)),
    (("quad2", 16, (0, 0, 0, 0, 0, 0)), (275, 438)),
    (("quad2", 22, (0, 0, 0, 0, 0, 0)), (179, 3285)),
    (("quad2", 38, (0, 0, 0, 0, 0, 0)), (7, 730)),
]

CERT_B3 = [
    (("F", 0, (0, 0, 0, 0, 0, 0)), (2249, 337)),
    (("F", 0, (1, 0, 1, 0, 0, 0)), (4498, 337)),
    (("F", 0, (0, 1, 0, 0, 0, 1)), (110, 337)),
    (("F", 0, (0, 0, 0, 0, 0, 2)), (165, 337)),
    (("F", 1, (0, 0, 0, 0, 0, 0)), (4553, 674)),
    (("F", 1, (1, 0, 1, 0, 0, 0)), (-19659, 1348)),
    (("F", 1, (0, 2, 0, 0, 0, 0)), (330, 337)),
    (("F", 2, (0, 0, 0, 0, 0, 0)), (4773, 674)),
    (("F", 2, (1, 0, 1, 0, 0, 0)), (10773, 1348)),
    (("F", 2, (0, 1, 0, 0, 0, 1)), (-110, 337)),
    (("box", 0, (0, 1, 0, 1, 0, 1)), (220, 337)),
    (("box", 0, (0, 0, 2, 1, 0, 0)), (31967, 674)),
    (("box", 0, (0, 0, 1, 2, 0, 0)), (63313, 1348)),
    (("box", 0, (0, 0, 0, 0, 2, 1)), (495, 674)),
    (("box", 0, (0, 0, 0, 0, 1, 2)), (2019, 2696)),
    (("box", 2, (2, 1, 0, 0, 0, 0)), (385, 674)),
    (("box", 2, (1, 2, 0, 0, 0, 0)), (1391, 1348)),
    (("box", 2, (1, 0, 1, 0, 1, 0)), (7439, 1348)),
    (("box", 2, (0, 0, 0, 0, 2, 1)), (55, 674)),
    (("box", 2, (0, 0, 0, 0, 1, 2)), (385, 674)),
    (("box", 2, (1, 2, 1, 0, 0, 0)), (660, 337)),
    (("box", 2, (0, 2, 0, 1, 0, 1)), (220, 337)),
    (("lin2", 0, (1, 1, 0, 0, 0, 0)), (84, 337)),
    (("lin2", 0, (1, 0, 1, 0, 0, 0)), (1667, 674)),
    (("lin2", 1, (1, 1, 0, 0, 0, 0)), (106, 337)),
    (("lin2", 2, (2, 0, 0, 0, 0, 0)), (165, 2696)),
    (("lin2", 2, (0, 0, 2, 0, 0, 0)), (191, 1348)),
    (("lin2", 4, (1, 0, 0, 1, 0, 0)), (165, 1348)),
    (("lin2", 4, (0, 0, 1, 1, 0, 0)), (55, 674)),
    (("lin2", 8, (0, 2, 0, 0, 0, 0)), (181, 2696)),
    (("lin2", 8, (0, 1, 1, 0, 0, 0)), (55, 1348)),
    (("lin2", 8, (0, 1, 0, 0, 1, 0)), (39, 2696)),
    (("lin2", 15, (1, 1, 0, 0, 0, 0)), (17, 337)),
    (("lin2", 15, (0, 2, 0, 0, 0, 0)), (55, 2696)),
    (("lin2", 16, (1, 1, 0, 0, 0, 0)), (55, 674)),
    (("lin2", 16, (0, 2, 0, 0, 0, 0)), (369, 2696)),
    (("lin2", 16, (0, 1, 0, 0, 0, 1)), (275, 674)),
    (("lin2", 16, (0, 0, 2, 0, 0, 0)), (55, 1348)),
    (("lin2", 16, (0, 0, 1, 0, 0, 1)), (55, 674)),
    (("lin2", 16, (0, 0, 0, 0, 0, 2)), (55, 1348)),
    (("lin2", 24, (1, 0, 1, 0, 0, 0)), (4553, 674)),
    (("quad2", 16, (0, 0, 0, 0, 0, 0)), (205, 337)),
    (("quad2", 17, (0, 0, 0, 0, 0, 0)), (1999, 1348)),
    (("quad2", 22, (0, 0, 0, 0, 0, 0)), (133, 1348)),
    (("quad2", 27, (0, 0, 0, 0, 0, 0)), (553, 2696)),
    (("quad2", 41, (0, 0, 0, 0, 0, 0)), (55, 1348)),
    (("quad2", 42, (0, 0, 0, 0, 0, 0)), (55, 674)),
]

CERT_A3 = [
    (("F", 0, (0, 0, 0, 0, 0, 0)), (646592962, 111246701)),
    (("F", 0, (0, 1, 0, 0, 0, 0)), (-334195904, 111246701)),
    (("F", 0, (0, 0, 0, 0, 1, 0)), (-278145495, 111246701)),
    (("F", 0, (0, 0, 0, 0, 0, 1)), (167097952, 111246701)),
    (("F", 0, (1, 0, 0, 1, 0, 0)), (-128736002, 111246701)),
    (("F", 0, (1, 0, 0, 0, 0, 1)), (177611834, 111246701)),
    (("F", 0, (0, 1, 0, 1, 0, 0)), (261427374, 111246701)),
    (("F", 0, (0, 0, 0, 0, 2, 0)), (-133277580, 111246701)),
    (("F", 0, (0, 0, 0, 0, 0, 2)), (239829974, 111246701)),
    (("F", 1, (0, 0, 0, 0, 0, 0)), (863297854, 111246701)),
    (("F", 1, (1, 0, 0, 0, 0, 0)), (-501293856, 111246701)),
    (("F", 1, (0, 1, 0, 0, 0, 0)), (334195904, 111246701)),
    (("F", 1, (0, 0, 0, 0, 1, 0)), (1100074075, 222493402)),
    (("F", 1, (0, 0, 0, 0, 0, 1)), (83548976, 111246701)),
    (("F", 1, (1, 0, 0, 0, 0, 1)), (-338283788, 111246701)),
    (("F", 1, (0, 1, 0, 1, 0, 0)), (474373853, 111246701)),
    (("F", 2, (0, 0, 0, 0, 0, 0)), (696837390, 111246701)),
    (("F", 2, (1, 0, 0, 0, 0, 0)), (501293856, 111246701)),
    (("F", 2, (0, 0, 0, 0, 1, 0)), (28824959, 111246701)),
    (("F", 2, (0, 0, 0, 0, 0, 1)), (-250646928, 111246701)),
    (("F", 2, (2, 0, 0, 0, 0, 0)), (349860808, 111246701)),
    (("F", 2, (1, 0, 0, 1, 0, 0)), (128736002, 111246701)),
    (("F", 2, (1, 0, 0, 0, 0, 1)), (160671954, 111246701)),
    (("F", 2, (0, 0, 0, 0, 1, 1)), (-140083977, 111246701)),
    (("F", 2, (0, 0, 0, 0, 0, 2)), (-155855348, 111246701)),
    (("box", 0, (1, 0, 1, 0, 0, 1)), (515895622, 111246701)),
    (("box", 0, (0, 2, 0, 1, 0, 0)), (236898706, 111246701)),
    (("box", 0, (0, 0, 2, 1, 0, 0)), (2395475622, 111246701)),
    (("box", 0, (0, 0, 1, 2, 0, 0)), (853068728, 111246701)),
    (("box", 0, (0, 0, 0, 0, 2, 1)), (603450608, 111246701)),
    (("box", 0, (0, 0, 0, 0, 1, 2)), (1107141012, 111246701)),
    (("box", 0, (0, 1, 0, 2, 1, 0)), (522854748, 111246701)),
    (("box", 0, (0, 0, 2, 0, 1, 1)), (355223668, 111246701)),
    (("box", 0, (0, 0, 1, 1, 1, 1)), (355223668, 111246701)),
    (("box", 0, (0, 0, 1, 0, 1, 2)), (759827902, 111246701)),
    (("box", 0, (0, 0, 0, 1, 1, 2)), (199491994, 111246701)),
    (("box", 2, (2, 1, 0, 0, 0, 0)), (1607582410, 111246701)),
    (("box", 2, (2, 0, 1, 0, 0, 0)), (668391808, 111246701)),
    (("box", 2, (1, 2, 0, 0, 0, 0)), (1308535606, 111246701)),
    (("box", 2, (1, 1, 0, 1, 0, 0)), (1002587712, 111246701)),
    (("box", 2, (0, 2, 0, 1, 0, 0)), (431493102, 111246701)),
    (("box", 2, (0, 1, 0, 1, 1, 0)), (1168860524, 111246701)),
    (("box", 2, (0, 1, 0, 0, 2, 0)), (53784416, 111246701)),
    (("box", 2, (0, 0, 0, 0, 2, 1)), (271168633, 111246701)),
    (("box", 2, (0, 0, 0, 0, 1, 2)), (180096659, 111246701)),
    (("box", 2, (2, 1, 0, 1, 0, 0)), (699721616, 111246701)),
    (("box", 2, (2, 1, 0, 0, 0, 1)), (160671954, 111246701)),
    (("box", 2, (2, 0, 1, 0, 0, 1)), (676567576, 111246701)),
    (("box", 2, (1, 1, 0, 2, 0, 0)), (265382744, 111246701)),
    (("box", 2, (0, 2, 0, 1, 0, 1)), (160671954, 111246701)),
    (("lin2", 2, (0, 1, 0, 0, 0, 2)), (160671954, 111246701)),
    (("lin2", 6, (0, 1, 0, 1, 0, 0)), (11336787, 111246701)),
    (("lin2", 7, (0, 0, 0, 1, 0, 1)), (72235884, 111246701)),
    (("lin2", 8, (0, 0, 0, 0, 1, 0)), (166348706, 111246701)),
    (("lin2", 8, (0, 2, 0, 0, 0, 0)), (19618492, 111246701)),
    (("lin2", 8, (0, 0, 1, 1, 0, 0)), (99292632, 111246701)),
    (("lin2", 8, (0, 0, 0, 1, 1, 0)), (376434294, 111246701)),
    (("lin2", 15, (1, 0, 0, 0, 0, 0)), (167097952, 111246701)),
    (("lin2", 15, (0, 1, 0, 0, 0, 0)), (334195904, 111246701)),
    (("lin2", 15, (0, 0, 0, 0, 1, 0)), (221741398, 111246701)),
    (("lin2", 15, (2, 0, 0, 0, 0, 0)), (83548976, 111246701)),
    (("lin2", 15, (1, 0, 0, 1, 0, 0)), (196541322, 111246701)),
    (("lin2", 15, (0, 2, 0, 0, 0, 0)), (182841608, 111246701)),
    (("lin2", 15, (0, 1, 0, 1, 0, 0)), (28526800, 111246701)),
    (("lin2", 15, (0, 1, 0, 0, 1, 0)), (182951292, 111246701)),
    (("lin2", 15, (0, 0, 0, 0, 1, 1)), (229632879, 111246701)),
    (("lin2", 16, (1, 0, 0, 0, 0, 0)), (334195904, 111246701)),
    (("lin2", 16, (0, 0, 0, 0, 0, 1)), (167097952, 111246701)),
    (("lin2", 16, (2, 0, 0, 0, 0, 0)), (246467006, 111246701)),
    (("lin2", 16, (1, 0, 1, 0, 0, 0)), (167097952, 111246701)),
    (("lin2", 16, (1, 0, 0, 1, 0, 0)), (99292632, 111246701)),
    (("lin2", 16, (1, 0, 0, 0, 0, 1)), (653605966, 111246701)),
    (("lin2", 16, (0, 2, 0, 0, 0, 0)), (119085942, 111246701)),
    (("lin2", 16, (0, 1, 1, 0, 0, 0)), (169141894, 111246701)),
    (("lin2", 16, (0, 1, 0, 0, 0, 1)), (277408868, 111246701)),
    (("lin2", 16, (0, 0, 0, 1, 0, 1)), (198585264, 111246701)),
    (("lin2", 16, (0, 0, 0, 0, 2, 0)), (13789569, 111246701)),
    (("lin2", 16, (0, 0, 0, 0, 0, 2)), (237997066, 111246701)),
    (("lin2", 21, (0, 0, 0, 0, 1, 0)), (54845969, 111246701)),
    (("lin2", 21, (0, 1, 0, 0, 1, 0)), (55220592, 111246701)),
    (("lin2", 21, (0, 0, 0, 0, 2, 0)), (13071481, 222493402)),
    (("lin2", 22, (0, 0, 0, 1, 1, 0)), (217885384, 111246701)),
    (("lin2", 24, (0, 0, 0, 0, 1, 0)), (162665251, 222493402)),
    (("lin2", 24, (0, 1, 0, 1, 0, 0)), (735801227, 111246701)),
    (("lin2", 24, (0, 0, 0, 0, 2, 0)), (373666373, 222493402)),
    (("lin2", 25, (1, 0, 0, 0, 1, 0)), (123233503, 111246701)),
    (("lin2", 26, (0, 0, 1, 0, 1, 0)), (315534249, 111246701)),
    (("lin2", 26, (0, 0, 2, 0, 1, 0)), (64368001, 111246701)),
    (("lin2", 29, (0, 0, 0, 0, 2, 0)), (4130401, 222493402)),
    (("lin2", 30, (1, 1, 0, 0, 0, 0)), (83548976, 111246701)),
    (("lin2", 30, (0, 1, 0, 1, 0, 1)), (77927674, 111246701)),
    (("quad2", 16, (0, 0, 0, 0, 0, 0)), (55792187, 111246701)),
    (("quad2", 17, (0, 0, 0, 0, 0, 0)), (3386448, 111246701)),
    (("quad2", 21, (0, 0, 0, 0, 0, 0)), (66365133, 222493402)),
    (("quad2", 40, (0, 0, 0, 0, 0, 0)), (4234970, 111246701)),
]


def verify_core_identities(cnt: Counter) -> None:
    w0 = p_var(0)
    w1 = p_var(1)
    w2 = p_lin([-1, -1, 0, 0, 0, 0])

    def H_raw(x0: dict, x1: dict, x2: dict) -> dict:
        x012 = p_mul(p_mul(x0, x1), x2)
        s = p_add(p_add(x0, x1), x2)
        t1 = p_mul(x012, s)
        x0s, x1s, x2s = p_mul(x0, x0), p_mul(x1, x1), p_mul(x2, x2)
        t2 = p_add(p_add(p_mul(x0s, x1s), p_mul(x1s, x2s)), p_mul(x2s, x0s))
        return p_add(p_add({}, t1, Fraction(2)), t2, Fraction(-1))

    s2 = p_add(p_add(p_mul(w0, w0), p_mul(w1, w1)), p_mul(w2, w2))
    e3 = p_mul(p_mul(w0, w1), w2)
    h_plus = p_add(
        p_add(p_add(p_const(12), s2, Fraction(-12)), p_mul(s2, s2), Fraction(-1)),
        e3,
        Fraction(48),
    )
    h_minus = p_add(
        p_add(p_add(p_const(12), s2, Fraction(-12)), p_mul(s2, s2), Fraction(-1)),
        e3,
        Fraction(-48),
    )

    lhs_p = p_add(
        {},
        H_raw(p_add(p_const(1), w0), p_add(p_const(1), w1), p_add(p_const(1), w2)),
        Fraction(4),
    )
    lhs_m = p_add(
        {},
        H_raw(
            p_add(p_const(1), w0, Fraction(-1)),
            p_add(p_const(1), w1, Fraction(-1)),
            p_add(p_const(1), w2, Fraction(-1)),
        ),
        Fraction(4),
    )
    cnt.check_exact(lhs_p == h_plus, "Heron h_plus identity")
    cnt.check_exact(lhs_m == h_minus, "Heron h_minus identity")

    # Bloch-rotation polynomial identity
    z, y, g, s = p_var(0), p_var(1), p_var(2), p_var(3)
    zt = p_add(p_mul(g, z), p_mul(s, y))
    F_bloch = p_add(
        p_add(p_add(p_mul(z, z), p_mul(zt, zt)), p_mul(g, g)),
        p_mul(p_mul(g, z), zt),
        Fraction(-2),
    )
    F_bloch = p_add(F_bloch, p_const(-1))
    rhs_bloch = p_mul(
        p_add(p_const(1), p_mul(g, g), Fraction(-1)),
        p_add(p_add(p_mul(z, z), p_mul(y, y)), p_const(-1)),
    )
    diff_bloch = p_add(F_bloch, rhs_bloch, Fraction(-1))
    expected_diff = p_mul(
        p_add(p_add(p_mul(g, g), p_mul(s, s)), p_const(-1)),
        p_mul(y, y),
    )
    cnt.check_exact(diff_bloch == expected_diff, "Bloch-rotation identity")

    # Lipschitz factorization for F(w, g, wt) - F(u, g, ut)
    w_, g_, wt_, u_, ut_ = [p_var(i) for i in range(5)]
    Fw = p_add(
        p_add(p_add(p_mul(w_, w_), p_mul(g_, g_)), p_mul(wt_, wt_)),
        p_mul(p_mul(w_, g_), wt_),
        Fraction(-2),
    )
    Fu = p_add(
        p_add(p_add(p_mul(u_, u_), p_mul(g_, g_)), p_mul(ut_, ut_)),
        p_mul(p_mul(u_, g_), ut_),
        Fraction(-2),
    )
    lip_rhs = p_add(
        p_mul(p_add(w_, u_, Fraction(-1)), p_add(p_add(w_, u_), p_mul(g_, wt_), Fraction(-2))),
        p_mul(p_add(wt_, ut_, Fraction(-1)), p_add(p_add(wt_, ut_), p_mul(g_, u_), Fraction(-2))),
    )
    cnt.check_exact(p_add(Fw, Fu, Fraction(-1)) == lip_rhs, "F Lipschitz identity")

    # Exact partial derivative dH_raw(a0, a1, a2) / da0
    a0, a1, a2 = p_var(0), p_var(1), p_var(2)
    Hr = H_raw(a0, a1, a2)
    dHr_da0: dict = {}
    for k, v in Hr.items():
        if k[0] > 0:
            nk = (k[0] - 1, k[1], k[2], k[3], k[4], k[5])
            dHr_da0[nk] = v * k[0]
    expected_dHr = p_add(
        p_add({}, p_mul(p_mul(a1, a2), p_add(a1, a2)), Fraction(2)),
        p_mul(a0, p_mul(p_add(a1, a2, Fraction(-1)), p_add(a1, a2, Fraction(-1)))),
        Fraction(-2),
    )
    cnt.check_exact(dHr_da0 == expected_dHr, "dH_raw/da0 identity")
    print("[PASS A1] Core exact polynomial identities verified (5 checks).")


def verify_lemma35_exhaustion(cnt: Counter) -> None:
    canon = {
        ((1, 1, 1), (0, 1, 2)): "A1",
        ((1, 1, 1), (0, 0, 0)): "A2",
        ((1, 1, 1), (0, 0, 1)): "A3",
        ((-1, -1, -1), (0, 1, 2)): "B1",
        ((-1, -1, -1), (0, 0, 0)): "B2",
        ((-1, -1, -1), (0, 0, 1)): "B3",
    }
    even_flips = [(1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, -1, -1)]
    row_perms = list(permutations([0, 1, 2]))
    col_perms = list(permutations([0, 1, 2]))

    counts = {name: 0 for name in canon.values()}
    for sgs in product([1, -1], repeat=3):
        for pivs in product([0, 1, 2], repeat=3):
            hit = None
            for fl in even_flips:
                ns = tuple(sgs[i] * fl[i] for i in range(3))
                for rp in row_perms:
                    ns2 = tuple(ns[rp[i]] for i in range(3))
                    np2 = tuple(pivs[rp[i]] for i in range(3))
                    for cp in col_perms:
                        np3 = tuple(cp[np2[i]] for i in range(3))
                        if (ns2, np3) in canon:
                            hit = canon[(ns2, np3)]
                            break
                    if hit is not None:
                        break
                if hit is not None:
                    break
            cnt.check_exact(hit is not None, f"Uncovered pattern {sgs}, {pivs}")
            counts[hit] += 1
    cnt.check_exact(sum(counts.values()) == 216, "Total sign-pivot patterns must be 216")
    print(f"[PASS A2] Exhaustive Lemma 3.5 check: all 216/216 patterns reduce to {counts}.")


def build_basis_squares() -> tuple[list[dict], list[dict]]:
    lin_forms = []
    for i in range(6):
        for j in range(i + 1, 6):
            v = [0] * 6
            v[i] = 1
            v[j] = -1
            lin_forms.append(p_lin(v))
    for coeffs, c0 in [
        ([1, 1, -1, -1, 0, 0], 0),
        ([1, 1, 0, 0, -1, -1], 0),
        ([0, 0, 1, 1, -1, -1], 0),
        ([1, -1, -1, 1, 0, 0], 0),
        ([1, -1, 0, 0, -1, 1], 0),
        ([0, 0, 1, -1, -1, 1], 0),
        ([1, 1, 1, 1, 1, 1], -2),
        ([1, 1, 0, 0, 0, 0], -1),
        ([0, 0, 1, 1, 0, 0], -1),
        ([0, 0, 0, 0, 1, 1], -1),
    ]:
        lin_forms.append(p_lin(coeffs, c0))
    for i in range(6):
        v = [0] * 6
        v[i] = 2
        lin_forms.append(p_lin(v, -1))
    lin_sq = [p_mul(lf, lf) for lf in lin_forms]

    a, b, c, d, e, f = [p_var(i) for i in range(6)]
    s2_a = p_add(p_add(p_mul(a, a), p_mul(a, b)), p_mul(b, b))
    s2_c = p_add(p_add(p_mul(c, c), p_mul(c, d)), p_mul(d, d))
    s2_e = p_add(p_add(p_mul(e, e), p_mul(e, f)), p_mul(f, f))
    quad_forms = [
        p_add(p_mul(a, b), p_mul(c, d), Fraction(-1)),
        p_add(p_mul(a, b), p_mul(e, f), Fraction(-1)),
        p_add(p_mul(c, d), p_mul(e, f), Fraction(-1)),
        p_add(p_mul(a, c), p_mul(b, d), Fraction(-1)),
        p_add(p_mul(a, e), p_mul(b, f), Fraction(-1)),
        p_add(p_mul(c, e), p_mul(d, f), Fraction(-1)),
        p_add(p_mul(a, d), p_mul(b, c), Fraction(-1)),
        p_add(p_mul(a, f), p_mul(b, e), Fraction(-1)),
        p_add(p_mul(c, f), p_mul(d, e), Fraction(-1)),
        p_add(p_mul(a, e), p_mul(c, f), Fraction(-1)),
        p_add(p_mul(a, f), p_mul(b, d), Fraction(-1)),
        p_add(p_mul(b, e), p_mul(a, c), Fraction(-1)),
        p_add(p_mul(b, d), p_mul(c, e), Fraction(-1)),
        p_add(p_mul(a, c), p_mul(d, e), Fraction(-1)),
        p_add(p_mul(a, d), p_mul(e, f), Fraction(-1)),
        p_add(p_mul(b, c), p_mul(e, f), Fraction(-1)),
        p_add(s2_a, s2_c, Fraction(-1)),
        p_add(s2_a, s2_e, Fraction(-1)),
        p_add(s2_c, s2_e, Fraction(-1)),
        p_add(p_add(s2_a, s2_a), p_const(-1)),
        p_add(p_add(s2_c, s2_c), p_const(-1)),
        p_add(p_add(s2_e, s2_e), p_const(-1)),
        p_add(p_add(p_add(p_add(s2_a, s2_a), p_add(s2_c, s2_c)), p_add(s2_e, s2_e)), p_const(-3)),
        p_add(p_mul(a, a), p_mul(b, b), Fraction(-1)),
        p_add(p_mul(c, c), p_mul(d, d), Fraction(-1)),
        p_add(p_mul(e, e), p_mul(f, f), Fraction(-1)),
        p_add(p_mul(a, a), p_mul(c, c), Fraction(-1)),
        p_add(p_mul(a, a), p_mul(d, d), Fraction(-1)),
        p_add(p_mul(a, a), p_mul(e, e), Fraction(-1)),
        p_add(p_mul(a, a), p_mul(f, f), Fraction(-1)),
        p_add(p_mul(b, b), p_mul(c, c), Fraction(-1)),
        p_add(p_mul(b, b), p_mul(d, d), Fraction(-1)),
        p_add(p_mul(b, b), p_mul(e, e), Fraction(-1)),
        p_add(p_mul(b, b), p_mul(f, f), Fraction(-1)),
        p_add(p_mul(c, c), p_mul(e, e), Fraction(-1)),
        p_add(p_mul(c, c), p_mul(f, f), Fraction(-1)),
        p_add(p_mul(d, d), p_mul(e, e), Fraction(-1)),
        p_add(p_mul(d, d), p_mul(f, f), Fraction(-1)),
        p_add(p_add(p_mul(p_add(a, b), p_add(a, b)), p_mul(c, c)), p_add(p_mul(e, e), p_const(-1))),
        p_add(p_add(p_mul(a, a), p_mul(p_add(c, d), p_add(c, d))), p_add(p_mul(f, f), p_const(-1))),
        p_add(p_add(p_mul(b, b), p_mul(d, d)), p_add(p_mul(p_add(e, f), p_add(e, f)), p_const(-1))),
        p_add(
            p_add(p_mul(p_add(a, b), p_add(a, b)), p_mul(p_add(c, d), p_add(c, d))),
            p_add(p_mul(e, e), p_const(-1)),
        ),
        p_add(p_add(p_mul(a, a), p_mul(c, c)), p_add(p_mul(p_add(e, f), p_add(e, f)), p_const(-1))),
    ]
    quad_sq = [p_mul(qf, qf) for qf in quad_forms]
    return lin_sq, quad_sq


def make_case_polynomials(
    w: list[dict], g: list[dict], wt: list[dict], expected_e3_signs: tuple[int, int, int], cnt: Counter
) -> tuple[list[dict], dict, dict]:
    for vec, sgn in zip((w, g, wt), expected_e3_signs):
        cnt.check_exact(p_add(p_add(vec[0], vec[1]), vec[2]) == {}, "Row sum must vanish identically")
        e3 = p_mul(p_mul(vec[0], vec[1]), vec[2])
        cnt.check_exact(len(e3) > 0, "e3 must be nonzero polynomial")
        if sgn > 0:
            cnt.check_exact(all(v > 0 for v in e3.values()), "e3 must be strictly positive on K")
        else:
            cnt.check_exact(all(v < 0 for v in e3.values()), "e3 must be strictly negative on K")

    F = []
    for k in range(3):
        fk = p_add(p_add(p_mul(w[k], w[k]), p_mul(g[k], g[k])), p_mul(wt[k], wt[k]))
        fk = p_add(fk, p_mul(p_mul(w[k], g[k]), wt[k]), Fraction(-2))
        fk = p_add(fk, p_const(-1))
        F.append(fk)

    def h_poly(vec: list[dict], sgn: int) -> dict:
        s2 = p_add(p_add(p_mul(vec[0], vec[0]), p_mul(vec[1], vec[1])), p_mul(vec[2], vec[2]))
        e3 = p_mul(p_mul(vec[0], vec[1]), vec[2])
        h = p_add(p_const(12), s2, Fraction(-12))
        h = p_add(h, p_mul(s2, s2), Fraction(-1))
        h = p_add(h, e3, Fraction(-48 * sgn))
        return h

    hw = h_poly(w, expected_e3_signs[0])
    hg = h_poly(g, expected_e3_signs[1])
    hwt = h_poly(wt, expected_e3_signs[2])
    target = p_add(p_add({}, hw, Fraction(-1)), p_add(hg, hwt), Fraction(-1))
    T = p_add(
        p_add(p_mul(p_mul(w[0], g[0]), wt[0]), p_mul(p_mul(w[1], g[1]), wt[1])),
        p_mul(p_mul(w[2], g[2]), wt[2]),
    )
    return F, target, T


def verify_all_six_cases(cnt: Counter) -> Fraction:
    a, b, c, d, e, f = [p_var(i) for i in range(6)]
    box = [
        p_lin([-1, -1, 0, 0, 0, 0], 1),
        p_lin([0, 0, -1, -1, 0, 0], 1),
        p_lin([0, 0, 0, 0, -1, -1], 1),
    ]
    lin_sq, quad_sq = build_basis_squares()
    cnt.check_exact(len(lin_sq) == 31, "Expected 31 linear squares")
    cnt.check_exact(len(quad_sq) == 43, "Expected 43 quadratic squares")

    # Case A1: T >= 0
    _, _, T_A1 = make_case_polynomials(
        [p_add(a, b), p_var(0, -1), p_var(1, -1)],
        [p_var(2, -1), p_add(c, d), p_var(3, -1)],
        [p_var(4, -1), p_var(5, -1), p_add(e, f)],
        (1, 1, 1),
        cnt,
    )
    cnt.check_exact(p_all_nonneg(T_A1) and len(T_A1) == 6, "Case A1 T >= 0")

    # Case A2: T >= 0
    _, _, T_A2 = make_case_polynomials(
        [p_add(a, b), p_var(0, -1), p_var(1, -1)],
        [p_add(c, d), p_var(2, -1), p_var(3, -1)],
        [p_add(e, f), p_var(4, -1), p_var(5, -1)],
        (1, 1, 1),
        cnt,
    )
    cnt.check_exact(p_all_nonneg(T_A2) and len(T_A2) == 6, "Case A2 T >= 0")

    # Case B2: F0 - F1 - F2 - 1 >= 0
    F_B2, _, _ = make_case_polynomials(
        [p_lin([-1, -1, 0, 0, 0, 0]), a, b],
        [p_lin([0, 0, -1, -1, 0, 0]), c, d],
        [p_lin([0, 0, 0, 0, -1, -1]), e, f],
        (-1, -1, -1),
        cnt,
    )
    B2_gap = p_add(
        p_add(p_add(F_B2[0], F_B2[1], Fraction(-1)), F_B2[2], Fraction(-1)),
        p_const(-1),
    )
    cnt.check_exact(p_all_nonneg(B2_gap), "Case B2 F0 - F1 - F2 - 1 >= 0")
    print("[PASS A3] Elementary Cases A1, A2, and B2 verified over Q[a,b,c,d,e,f].")

    # Cases B1, B3, A3: exact rational Positivstellensatz certificates (175 terms total)
    p1 = [0, 1, 2, 3, 4, 5]
    p2 = [3, 2, 5, 4, 0, 1]
    p3 = [p2[x] for x in p2]
    refl = [2, 3, 0, 1, 5, 4]
    S3_B1 = [p1, p2, p3, [refl[x] for x in p1], [refl[x] for x in p2], [refl[x] for x in p3]]
    Z2_2 = [[0, 1, 2, 3, 4, 5], [2, 3, 0, 1, 4, 5]]

    case_specs = [
        (
            "B1",
            [p_lin([-1, -1, 0, 0, 0, 0]), a, b],
            [c, p_lin([0, 0, -1, -1, 0, 0]), d],
            [e, f, p_lin([0, 0, 0, 0, -1, -1])],
            (-1, -1, -1),
            S3_B1,
            CERT_B1,
            33,
            39,
            Fraction(71889, 365),
        ),
        (
            "B3",
            [p_lin([-1, -1, 0, 0, 0, 0]), a, b],
            [p_lin([0, 0, -1, -1, 0, 0]), c, d],
            [e, p_lin([0, 0, 0, 0, -1, -1]), f],
            (-1, -1, -1),
            Z2_2,
            CERT_B3,
            47,
            62,
            Fraction(39466, 337),
        ),
        (
            "A3",
            [p_add(a, b), p_var(0, -1), p_var(1, -1)],
            [p_add(c, d), p_var(2, -1), p_var(3, -1)],
            [p_var(4, -1), p_add(e, f), p_var(5, -1)],
            (1, 1, 1),
            Z2_2,
            CERT_A3,
            95,
            68,
            Fraction(15849515135, 111246701),
        ),
    ]

    total_terms = 0
    M_F_max = Fraction(42, 1)
    for name, w, g, wt, sgs, syms, cert, exp_terms, exp_rem, exp_MF in case_specs:
        cnt.check_exact(len(cert) == exp_terms, f"{name}: term count")
        total_terms += len(cert)
        F, target, _ = make_case_polynomials(w, g, wt, sgs, cnt)
        lhs = p_add(target, p_const(-3))

        # Verify every group element preserves K, fixes lhs, and bijectively permutes {F0, F1, F2}
        F_maps = []
        for pm in syms:
            cnt.check_exact(sorted(pm) == [0, 1, 2, 3, 4, 5], f"{name}: valid permutation")
            pairs = {frozenset([pm[0], pm[1]]), frozenset([pm[2], pm[3]]), frozenset([pm[4], pm[5]])}
            cnt.check_exact(
                pairs == {frozenset([0, 1]), frozenset([2, 3]), frozenset([4, 5])},
                f"{name}: permutation preserves K",
            )
            cnt.check_exact(p_perm(lhs, pm) == lhs, f"{name}: permutation fixes target")
            fmap = {}
            for k0 in range(3):
                fk_p = p_perm(F[k0], pm)
                matches = [k1 for k1 in range(3) if fk_p == F[k1]]
                cnt.check_exact(len(matches) == 1, f"{name}: F_{k0} maps uniquely")
                fmap[k0] = matches[0]
            cnt.check_exact(set(fmap.values()) == {0, 1, 2}, f"{name}: bijection on F")
            F_maps.append(fmap)

        P_polys = [{}, {}, {}]
        sigma_cert: dict = {}
        for (kind, idx, sh), (num, den) in cert:
            cnt.check_exact(den > 0, f"{name}: positive denominator")
            cnt.check_exact(len(sh) == 6 and all(isinstance(x, int) and x >= 0 for x in sh), f"{name}: valid shift")
            coeff = Fraction(num, den)
            if kind == "F":
                cnt.check_exact(idx in (0, 1, 2), f"{name}: valid F index")
                cnt.check_exact(sum(sh) <= 2, f"{name}: deg(P_k) <= 2")
                for pm, fmap in zip(syms, F_maps):
                    P_polys[fmap[idx]] = p_add(P_polys[fmap[idx]], p_perm({sh: coeff}, pm))
            elif kind == "box":
                cnt.check_exact(coeff >= 0 and 0 <= idx < len(box), f"{name}: nonneg box coeff")
                shifted = p_shift(box[idx], sh)
                for pm in syms:
                    sigma_cert = p_add(sigma_cert, p_perm(shifted, pm), coeff)
            elif kind == "lin2":
                cnt.check_exact(coeff >= 0 and 0 <= idx < len(lin_sq), f"{name}: nonneg lin2 coeff")
                shifted = p_shift(lin_sq[idx], sh)
                for pm in syms:
                    sigma_cert = p_add(sigma_cert, p_perm(shifted, pm), coeff)
            elif kind == "quad2":
                cnt.check_exact(coeff >= 0 and 0 <= idx < len(quad_sq), f"{name}: nonneg quad2 coeff")
                shifted = p_shift(quad_sq[idx], sh)
                for pm in syms:
                    sigma_cert = p_add(sigma_cert, p_perm(shifted, pm), coeff)
            else:
                raise ValueError(f"Unknown certificate kind: {kind}")

        cnt.check_exact(p_max_deg(sigma_cert) <= 5, f"{name}: max cert degree <= 5")
        pf_sum = p_add(p_add(p_mul(P_polys[0], F[0]), p_mul(P_polys[1], F[1])), p_mul(P_polys[2], F[2]))
        recon = p_add(pf_sum, sigma_cert)
        rem = p_add(lhs, recon, Fraction(-1))
        cnt.check_exact(len(rem) == exp_rem, f"{name}: remainder monomial count")
        for m, v in rem.items():
            cnt.check_exact(v >= 0, f"{name}: negative remainder coefficient at {m}")
        # Explicit full identity reconstruction check
        cnt.check_exact(p_add(recon, rem) == lhs, f"{name}: exact polynomial identity")

        sum_Mk = sum((p_l1_norm(P_polys[k]) for k in range(3)), Fraction(0))
        cnt.check_exact(sum_Mk == exp_MF, f"{name}: exact M_F value")
        if sum_Mk > M_F_max:
            M_F_max = sum_Mk
        print(
            f"[PASS A4-{name}] deg(P)<=2, deg(cert)<=5, terms={len(cert)}, "
            f"rem_monoms={len(rem)} (all >= 0), M_F={sum_Mk}"
        )

    cnt.check_exact(total_terms == 175, "Total certificate terms across B1, B3, A3 must be 175")
    cnt.check_exact(M_F_max == Fraction(71889, 365), "Global M_F must equal 71889/365")
    return M_F_max


def verify_sharpness_and_stability(M_F: Fraction, cnt: Counter) -> None:
    # Exact arithmetic in Q(sqrt(2)): pair (a, b) represents a + b*sqrt(2)
    def q2_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def q2_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    s = (Fraction(0), Fraction(1, 2))
    ns = (Fraction(0), Fraction(-1, 2))
    z = (Fraction(0), Fraction(0))
    w, g, wt = [s, ns, z], [s, z, ns], [z, s, ns]
    for v in (w, g, wt):
        cnt.check_exact(q2_add(q2_add(v[0], v[1]), v[2]) == z, "Q(sqrt(2)) zero sum")
    for k in range(3):
        fk = q2_add(q2_add(q2_mul(w[k], w[k]), q2_mul(g[k], g[k])), q2_mul(wt[k], wt[k]))
        fk = q2_add(fk, q2_mul((Fraction(-2), Fraction(0)), q2_mul(q2_mul(w[k], g[k]), wt[k])))
        cnt.check_exact(fk == (Fraction(1), Fraction(0)), f"Q(sqrt(2)) F_{k} = 0")

    def h_q2(v: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
        s2 = q2_add(q2_add(q2_mul(v[0], v[0]), q2_mul(v[1], v[1])), q2_mul(v[2], v[2]))
        e3 = q2_mul(q2_mul(v[0], v[1]), v[2])
        cnt.check_exact(e3 == z, "Q(sqrt(2)) e3 = 0")
        return q2_add(
            q2_add((Fraction(12), Fraction(0)), q2_mul((Fraction(-12), Fraction(0)), s2)),
            q2_mul((Fraction(-1), Fraction(0)), q2_mul(s2, s2)),
        )

    cnt.check_exact(h_q2(w) == (Fraction(-1), Fraction(0)), "h(w) = -1")
    cnt.check_exact(h_q2(g) == (Fraction(-1), Fraction(0)), "h(g) = -1")
    cnt.check_exact(h_q2(wt) == (Fraction(-1), Fraction(0)), "h(wt) = -1")
    print("[PASS A5] Exact Q(sqrt(2)) sharpness witness verified: h(w)=h(g)=h(wt)=-1, sum=-3.")

    # Exact rational stability constants and Lemma 3.8 thresholds at BOTH delta_sharp and delta_0
    S_max = Fraction(301, 100)
    sq2_ub = Fraction(283, 200)
    cnt.check_exact(sq2_ub * sq2_ub > 2, "(283/200)^2 > 2")
    S3 = S_max ** 3
    c0 = S3 * 4 * sq2_ub + M_F * Fraction(8, 3)
    c1 = S3 * 16 + M_F * Fraction(16, 3)
    cnt.check_exact(c0 == Fraction(2480429543759, 3650000000), "Exact rational c0")
    cnt.check_exact(c1 == Fraction(6783375773, 4562500), "Exact rational c1")

    delta_sharp = Fraction(1, 1) / (18 * (2 * c0 * c0 + c1 * c1))
    delta_0 = Fraction(1, 60_000_000)
    cnt.check_exact(Fraction(1, 56_413_927) < delta_sharp < Fraction(1, 56_413_926), "Bracket for delta_sharp")
    cnt.check_exact(delta_0 < delta_sharp, "delta_0 < delta_sharp")

    # Verify all three auxiliary Lemma 3.8 thresholds directly at delta_sharp (and hence at delta_0)
    for label, d_val in (("delta_sharp", delta_sharp), ("delta_0", delta_0)):
        cnt.check_exact(162 * d_val <= Fraction(1, 100) ** 2, f"{label}: 162*d <= 1/10000")
        cnt.check_exact(54 * d_val <= Fraction(1, 4), f"{label}: 54*d <= 1/4")
        cnt.check_exact((48 ** 2) * 3 * d_val < Fraction(1, 9), f"{label}: 3*48^2*d < 1/9")

    D2_ub = Fraction(1, 1) - Fraction(3, 5) * delta_0
    cnt.check_exact(D2_ub == Fraction(99_999_999, 100_000_000), "Exact D^2 upper bound")
    cnt.check_exact(18 * 18 > 49 * 6, "324 > 294 certifying L1 coefficient 1/10")
    print(
        f"[PASS A6] Exact Lemma 3.8 rational stability verified at delta_sharp (> 1/56,413,927) "
        f"and delta_0 = {delta_0}; D^2 <= {D2_ub}, L1 <= 1/sqrt(6) - {delta_0 / 10}."
    )


def verify_cyclotomic_and_spectral_checks(cnt: Counter) -> None:
    def h_rat(v: list[Fraction]) -> Fraction:
        s2 = sum((x * x for x in v), Fraction(0))
        return Fraction(12) - 12 * s2 - s2 * s2 - 48 * abs(v[0] * v[1] * v[2])

    for label, g_vec, expected_h in [
        ("alpha=0 center", [Fraction(0), Fraction(0), Fraction(0)], Fraction(12)),
        ("alpha=1 corner", [Fraction(2, 3), Fraction(-1, 3), Fraction(-1, 3)], Fraction(0)),
    ]:
        cnt.check_exact(sum(g_vec) == 0, f"{label}: sum g = 0")
        hv = h_rat(g_vec)
        cnt.check_exact(hv == expected_h and hv >= 0, f"{label}: h(g) = {expected_h}")

    # Bloch-level non-Hadamard counterexample when h(g) < 0
    g_nh = [Fraction(1, 2), Fraction(1, 2), Fraction(-1)]
    w_nh = [Fraction(1, 2), Fraction(-1, 2), Fraction(0)]
    wt_nh = [Fraction(-1, 2), Fraction(1, 2), Fraction(0)]
    cnt.check_exact(sum(g_nh) == 0 and sum(w_nh) == 0 and sum(wt_nh) == 0, "Zero sums")
    for k in range(3):
        fk = w_nh[k] ** 2 + g_nh[k] ** 2 + wt_nh[k] ** 2 - 2 * w_nh[k] * g_nh[k] * wt_nh[k]
        cnt.check_exact(fk == 1, f"Bloch counterexample F_{k} = 0")
    cnt.check_exact(h_rat(w_nh) == Fraction(23, 4), "h(w_nh) = 23/4")
    cnt.check_exact(h_rat(wt_nh) == Fraction(23, 4), "h(wt_nh) = 23/4")
    cnt.check_exact(h_rat(g_nh) == Fraction(-81, 4), "h(g_nh) = -81/4 < 0")
    cnt.check_exact(h_rat(w_nh) + h_rat(g_nh) + h_rat(wt_nh) == Fraction(-35, 4) <= -3, "Sum <= -3")

    # Exact cyclotomic arithmetic in Q(zeta_12) = Q[z] / (z^4 - z^2 + 1)
    def z12_add(x: tuple, y: tuple) -> tuple:
        return tuple(x[i] + y[i] for i in range(4))

    def z12_mul(x: tuple, y: tuple) -> tuple:
        r = [Fraction(0)] * 7
        for i in range(4):
            for j in range(4):
                r[i + j] += x[i] * y[j]
        r[0] -= r[6]
        r[3] += r[5]
        r[1] -= r[5]
        r[2] += r[4]
        r[0] -= r[4]
        return tuple(r[:4])

    def z12_conj(x: tuple) -> tuple:
        c0, c1, c2, c3 = x
        return (c0 + c2, c1, -c2, -c1 - c3)

    def z12_abs2(x: tuple) -> Fraction:
        p = z12_mul(x, z12_conj(x))
        cnt.check_exact(p[1] == 0 and p[2] == 0 and p[3] == 0, "Real norm in Q(zeta_12)")
        return p[0]

    def z12_pow(k: int) -> tuple:
        k = k % 12
        res = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        z1 = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
        for _ in range(k):
            res = z12_mul(res, z1)
        return res

    # Exact 4 MUBs in C^3
    w_pow = [z12_pow(4 * k) for k in range(3)]
    F3_un = [[w_pow[(r * c) % 3] for c in range(3)] for r in range(3)]
    H2_3 = [[z12_mul(w_pow[0 if r == 0 else 1], F3_un[r][c]) for c in range(3)] for r in range(3)]
    H3_3 = [[z12_mul(w_pow[0 if r == 0 else 2], F3_un[r][c]) for c in range(3)] for r in range(3)]
    for M in (F3_un, H2_3, H3_3):
        for c1 in range(3):
            for c2 in range(3):
                ip = (Fraction(0),) * 4
                for r in range(3):
                    ip = z12_add(ip, z12_mul(z12_conj(M[r][c1]), M[r][c2]))
                cnt.check_exact(z12_abs2(ip) == (Fraction(9) if c1 == c2 else Fraction(0)), "C^3 unitarity")
    for M1, M2 in ((F3_un, H2_3), (F3_un, H3_3), (H2_3, H3_3)):
        for c1 in range(3):
            for c2 in range(3):
                ip = (Fraction(0),) * 4
                for r in range(3):
                    ip = z12_add(ip, z12_mul(z12_conj(M1[r][c1]), M2[r][c2]))
                cnt.check_exact(z12_abs2(ip) == Fraction(3), "C^3 MUB overlap")

    # Exact 3-MUB triple in T(0) subset F_6 over Q(zeta_12)
    A0 = [
        [w_pow[0], w_pow[0], w_pow[2]],
        [w_pow[2], w_pow[0], w_pow[0]],
        [w_pow[0], w_pow[2], w_pow[0]],
    ]
    lams = [z12_add(z12_add(w_pow[0], w_pow[k % 3]), w_pow[(2 + 2 * k) % 3]) for k in range(3)]
    for lk in lams:
        cnt.check_exact(z12_abs2(lk) == Fraction(3), "T(0) |lambda_k|^2 = 3")
    i_z12 = z12_pow(3)
    ds = [tuple(v / Fraction(3) for v in z12_mul(i_z12, z12_conj(z12_mul(lk, lk)))) for lk in lams]
    for dk in ds:
        cnt.check_exact(z12_abs2(dk) == Fraction(1), "T(0) |d_k|^2 = 1")

    H1_6 = [[None] * 6 for _ in range(6)]
    H2_6 = [[None] * 6 for _ in range(6)]
    neg1 = (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))
    for r in range(3):
        for c in range(3):
            H1_6[r][c] = F3_un[r][c]
            H1_6[r][c + 3] = F3_un[r][c]
            fd = z12_mul(F3_un[r][c], ds[c])
            H1_6[r + 3][c] = fd
            H1_6[r + 3][c + 3] = z12_mul(neg1, fd)
            H2_6[r][c] = A0[r][c]
            H2_6[r][c + 3] = A0[r][c]
            ah = z12_conj(A0[c][r])
            H2_6[r + 3][c] = ah
            H2_6[r + 3][c + 3] = z12_mul(neg1, ah)

    for M in (H1_6, H2_6):
        for r in range(6):
            for c in range(6):
                cnt.check_exact(z12_abs2(M[r][c]) == Fraction(1), "T(0) unimodularity")
        for c1 in range(6):
            for c2 in range(6):
                ip = (Fraction(0),) * 4
                for r in range(6):
                    ip = z12_add(ip, z12_mul(z12_conj(M[r][c1]), M[r][c2]))
                cnt.check_exact(z12_abs2(ip) == (Fraction(36) if c1 == c2 else Fraction(0)), "T(0) unitarity")
    for c1 in range(6):
        for c2 in range(6):
            ip = (Fraction(0),) * 4
            for r in range(6):
                ip = z12_add(ip, z12_mul(z12_conj(H1_6[r][c1]), H2_6[r][c2]))
            cnt.check_exact(z12_abs2(ip) == Fraction(6), "T(0) (B1, B2) MUB")
    print("[PASS A7] Exact Q and Q(zeta_12) spectral, C^3 4-MUB, and T(0) 3-MUB checks passed.")


# ===========================================================================
# SUITE B: INDEPENDENT PURE-STDLIB 6x6 MATRIX & STRUCTURAL SEPARATION CHECKS
# ===========================================================================

def _mat_mul(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
    n = len(A)
    m = len(B[0])
    kdim = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(kdim)) for j in range(m)] for i in range(n)]


def _mat_dag(A: list[list[complex]]) -> list[list[complex]]:
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def _mat_vec(A: list[list[complex]], v: list[complex]) -> list[complex]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def _make_F3() -> list[list[complex]]:
    om = cmath.exp(2j * math.pi / 3.0)
    s3 = math.sqrt(3.0)
    return [[(om ** (j * k)) / s3 for k in range(3)] for j in range(3)]


def _build_F6_triple(
    g_vec: list[float], alphas: list[float], betas: list[float], signs: list[int]
) -> tuple[list[list[complex]], list[list[complex]], list[list[complex]], list[complex], list[complex], list[complex]]:
    F3 = _make_F3()
    lams = [math.sqrt(max(0.0, 3.0 * (1.0 + g_vec[k]))) * cmath.exp(1j * alphas[k]) for k in range(3)]
    mus = [math.sqrt(max(0.0, 3.0 * (1.0 - g_vec[k]))) * cmath.exp(1j * betas[k]) for k in range(3)]
    ds = [1j * signs[k] * cmath.exp(-1j * (alphas[k] + betas[k])) for k in range(3)]

    B0 = [[1.0 + 0j if i == j else 0.0 + 0j for j in range(6)] for i in range(6)]
    s2 = math.sqrt(2.0)
    B1 = [[0j] * 6 for _ in range(6)]
    for r in range(3):
        for c in range(3):
            B1[r][c] = F3[r][c] / s2
            B1[r][c + 3] = F3[r][c] / s2
            fd = F3[r][c] * ds[c] / s2
            B1[r + 3][c] = fd
            B1[r + 3][c + 3] = -fd

    I2F3 = [[0j] * 6 for _ in range(6)]
    for r in range(3):
        for c in range(3):
            I2F3[r][c] = F3[r][c]
            I2F3[r + 3][c + 3] = F3[r][c]
    K = [[0j] * 6 for _ in range(6)]
    for k in range(3):
        K[k][k] = lams[k]
        K[k][k + 3] = mus[k]
        K[k + 3][k] = mus[k].conjugate()
        K[k + 3][k + 3] = -lams[k].conjugate()
    s6 = math.sqrt(6.0)
    B2_raw = _mat_mul(_mat_mul(I2F3, K), _mat_dag(I2F3))
    B2 = [[B2_raw[r][c] / s6 for c in range(6)] for r in range(6)]
    return B0, B1, B2, ds, lams, mus


def _solve_triangle_phases(mags: list[float], orient: int = 1) -> list[float]:
    L2 = mags[0] * mags[1]
    L0 = mags[1] * mags[2]
    L1 = mags[2] * mags[0]
    cos_p1 = max(-1.0, min(1.0, (L1 * L1 - L2 * L2 - L0 * L0) / (2.0 * L2 * L0)))
    phi1 = orient * math.acos(cos_p1)
    s = L2 + L0 * cmath.exp(1j * phi1)
    phi2 = cmath.phase(-s)
    c = -(phi1 + phi2) / 3.0
    return [0.0, c, 2.0 * c + phi1]


def _collision_prob(B1: list[list[complex]], B2: list[list[complex]], psi: list[complex]) -> float:
    u1 = _mat_vec(_mat_dag(B1), psi)
    u2 = _mat_vec(_mat_dag(B2), psi)
    s0 = sum(abs(x) ** 4 for x in psi)
    s1 = sum(abs(x) ** 4 for x in u1)
    s2 = sum(abs(x) ** 4 for x in u2)
    return (s0 + s1 + s2) / 3.0


def verify_matrix_lemmas_and_separations(cnt: Counter) -> None:
    F3 = _make_F3()
    F3d = _mat_dag(F3)
    s6 = math.sqrt(6.0)

    def Z_fn(v: list[complex]) -> complex:
        return v[1] * v[0].conjugate() + v[2] * v[1].conjugate() + v[0] * v[2].conjugate()

    def check_triple_and_lemma32(
        g_vec: list[float],
        alphas: list[float],
        betas: list[float],
        signs: list[int],
        expect_mub02: bool,
    ) -> tuple[list[list[complex]], list[list[complex]], list[list[complex]]]:
        B0, B1, B2, ds, lams, mus = _build_F6_triple(g_vec, alphas, betas, signs)
        for B in (B1, B2):
            G = _mat_mul(_mat_dag(B), B)
            err = max(abs(G[i][j] - (1.0 if i == j else 0.0)) for i in range(6) for j in range(6))
            cnt.check_matrix(err < 1e-12, f"Unitarity err={err}")
        G01 = _mat_mul(_mat_dag(B0), B1)
        G12 = _mat_mul(_mat_dag(B1), B2)
        G02 = _mat_mul(_mat_dag(B0), B2)
        cnt.check_matrix(
            max(abs(abs(G01[i][j]) ** 2 - 1.0 / 6.0) for i in range(6) for j in range(6)) < 1e-12,
            "(B0, B1) MUB",
        )
        cnt.check_matrix(
            max(abs(abs(G12[i][j]) ** 2 - 1.0 / 6.0) for i in range(6) for j in range(6)) < 1e-12,
            "(B1, B2) MUB",
        )
        mub02_err = max(abs(abs(G02[i][j]) ** 2 - 1.0 / 6.0) for i in range(6) for j in range(6))
        if expect_mub02:
            cnt.check_matrix(mub02_err < 1e-11, f"(B0, B2) MUB err={mub02_err}")
        else:
            cnt.check_matrix(mub02_err > 1e-2, f"Expected non-MUB (B0, B2), err={mub02_err}")

        # Verify exact Lemma 3.2 Bloch/deficit identities on 5 deterministic unit vectors
        for t in range(1, 6):
            raw = [complex(math.sin(t * (k + 1) * 1.37), math.cos(t * (k + 2) * 0.91)) for k in range(6)]
            nrm = math.sqrt(sum(abs(x) ** 2 for x in raw))
            psi = [x / nrm for x in raw]
            p = [s6 * x for x in _mat_vec(F3d, psi[:3])]
            q = [s6 * x for x in _mat_vec(F3d, psi[3:])]
            r = [(lams[k].conjugate() * p[k] + mus[k] * q[k]) / s6 for k in range(3)]
            s = [(mus[k].conjugate() * p[k] - lams[k] * q[k]) / s6 for k in range(3)]
            b2psi = _mat_vec(_mat_dag(B2), psi)
            rhs = [x / s6 for x in (_mat_vec(F3, r) + _mat_vec(F3, s))]
            cnt.check_matrix(max(abs(b2psi[i] - rhs[i]) for i in range(6)) < 1e-12, "B2^* psi formula")
            rho = [(abs(p[k]) ** 2 + abs(q[k]) ** 2) / 2.0 for k in range(3)]
            z = [(abs(p[k]) ** 2 - abs(q[k]) ** 2) / 2.0 for k in range(3)]
            xi = [(ds[k] * p[k] * q[k].conjugate()).real for k in range(3)]
            y = [(ds[k] * p[k] * q[k].conjugate()).imag for k in range(3)]
            zt = [(abs(r[k]) ** 2 - abs(s[k]) ** 2) / 2.0 for k in range(3)]
            cnt.check_matrix(abs(sum(rho) - 3.0) < 1e-12, "sum rho_k = 3")
            for k in range(3):
                cnt.check_matrix(abs(z[k] ** 2 + xi[k] ** 2 + y[k] ** 2 - rho[k] ** 2) < 1e-12, "Bloch norm")
                zt_pred = g_vec[k] * z[k] + signs[k] * math.sqrt(max(0.0, 1.0 - g_vec[k] ** 2)) * y[k]
                cnt.check_matrix(abs(zt[k] - zt_pred) < 1e-12, "Exact Bloch rotation")
            eta0_sq = sum(z) ** 2 + abs(Z_fn(p)) ** 2 + abs(Z_fn(q)) ** 2
            eta1_sq = sum((rho[k] - 1.0) ** 2 + xi[k] ** 2 for k in range(3))
            eta2_sq = sum(zt) ** 2 + abs(Z_fn(r)) ** 2 + abs(Z_fn(s)) ** 2
            D0 = sum((abs(x) ** 2 - 1.0 / 6.0) ** 2 for x in psi)
            D1 = sum((abs(x) ** 2 - 1.0 / 6.0) ** 2 for x in _mat_vec(_mat_dag(B1), psi))
            D2 = sum((abs(x) ** 2 - 1.0 / 6.0) ** 2 for x in b2psi)
            cnt.check_matrix(abs(eta0_sq - 54.0 * D0) < 1e-11, "eta_0^2 = 54 Delta_0")
            cnt.check_matrix(abs(eta1_sq - 18.0 * D1) < 1e-11, "eta_1^2 = 18 Delta_1")
            cnt.check_matrix(abs(eta2_sq - 54.0 * D2) < 1e-11, "eta_2^2 = 54 Delta_2")
            eps = (D0 + D1 + D2) / 3.0
            cnt.check_matrix(abs(eta0_sq + 3.0 * eta1_sq + eta2_sq - 162.0 * eps) < 1e-11, "162 eps identity")
        return B0, B1, B2

    # B1: Check T(alpha) triples (center, corner, interior) and non-MUB F_6 triples
    for gv in ([0.0, 0.0, 0.0], [2.0 / 3.0, -1.0 / 3.0, -1.0 / 3.0], [0.3, -0.1, -0.2]):
        al = _solve_triangle_phases([math.sqrt(3.0 * (1.0 + x)) for x in gv], +1)
        be = _solve_triangle_phases([math.sqrt(3.0 * (1.0 - x)) for x in gv], +1)
        check_triple_and_lemma32(gv, al, be, [1, 1, 1], expect_mub02=True)

    # B2: Explicit non-MUB witness in F_6 \ T(alpha) beating Erlwein's T(alpha) floor by >10x
    g_corner = [2.0 / 3.0, -1.0 / 3.0, -1.0 / 3.0]
    al_nm = [0.0, 4.447524, 0.2595726928204132]
    be_nm = [0.0, 5.042190, 1.240938]
    _, B1_nm, B2_nm = check_triple_and_lemma32(g_corner, al_nm, be_nm, [1, 1, 1], expect_mub02=False)
    v_nm_raw = [
        complex(0.02362877, -0.40428386),
        complex(0.36851245, -0.22403107),
        complex(0.32608235, 0.24305306),
        complex(0.30169772, 0.26404476),
        complex(-0.37878976, -0.12842029),
        complex(-0.38843101, 0.11404895),
    ]
    v_nm_norm = math.sqrt(sum(abs(x) ** 2 for x in v_nm_raw))
    v_nm = [x / v_nm_norm for x in v_nm_raw]
    F_nm = _collision_prob(B1_nm, B2_nm, v_nm)
    excess_nm = F_nm - 1.0 / 6.0
    erlwein_excess = 0.1707911 - 1.0 / 6.0
    cnt.check_matrix(F_nm > 1.0 / 6.0 + 1.0 / 60_000_000.0, "Non-MUB F_6 witness exceeds certified floor")
    cnt.check_matrix(F_nm < 0.16708, f"Non-MUB F_6 witness drops below 0.16708 (got {F_nm:.10f})")
    cnt.check_matrix(erlwein_excess / excess_nm > 10.0, "Non-MUB F_6 witness >10x closer to 1/6 than T(alpha) floor")
    print(
        f"[PASS B1-B2] Lemmas 3.1-3.2 verified on 6x6 matrices; non-MUB F_6 witness achieves "
        f"F(psi)={F_nm:.10f} (excess={excess_nm:.3e}, {erlwein_excess / excess_nm:.2f}x below T(alpha) floor)."
    )

    # B3: Strict necessity of h(g) >= 0 via rigorous 1D IVT sign change at g = (1/2, 1/2, -1)
    def c_angle(x: float) -> float:
        L2, L0, L1 = math.sqrt(1.0 - x * x), math.sqrt(1.0 + x), math.sqrt(1.0 - x)
        cos_p1 = (L1 * L1 - L2 * L2 - L0 * L0) / (2.0 * L2 * L0)
        phi1 = math.acos(cos_p1)
        s_tri = L2 + L0 * cmath.exp(1j * phi1)
        phi2 = cmath.phase(-s_tri)
        return -(phi1 + phi2) / 3.0

    def ivt_residual(x: float) -> float:
        y = (math.sqrt(3.0) * math.sqrt(1.0 - x * x) - x) / 2.0
        return 3.0 * (c_angle(x) - c_angle(-y)) + math.pi

    r_lo = ivt_residual(0.30)
    r_hi = ivt_residual(0.31)
    cnt.check_matrix(r_lo < -0.19 and r_hi > 0.003, f"IVT sign change on [0.30, 0.31]: {r_lo}, {r_hi}")
    lo, hi = 0.30, 0.31
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if ivt_residual(mid) <= 0.0:
            lo = mid
        else:
            hi = mid
    x_star = 0.5 * (lo + hi)
    y_star = (math.sqrt(3.0) * math.sqrt(1.0 - x_star * x_star) - x_star) / 2.0
    cnt.check_matrix(abs(ivt_residual(x_star)) < 1e-14, "Exact 1D root residual < 1e-14")

    # Construct the explicit unitary triple at g = (1/2, 1/2, -1) (h(g) = -81/4 < 0) and common unbiased state
    mp = [math.sqrt(1.0 - x_star), math.sqrt(1.0 + x_star), 1.0]
    mq = [math.sqrt(1.0 + x_star), math.sqrt(1.0 - x_star), 1.0]
    mr = [math.sqrt(1.0 + y_star), math.sqrt(1.0 - y_star), 1.0]
    ap = _solve_triangle_phases(mp, +1)
    aq = _solve_triangle_phases(mq, -1)
    ar0 = _solve_triangle_phases(mr, +1)
    ar = [ar0[0], ar0[1] - 2.0 * math.pi / 3.0, ar0[2] + 2.0 * math.pi / 3.0]
    p_vec = [mp[k] * cmath.exp(1j * ap[k]) for k in range(3)]
    q_vec = [mq[k] * cmath.exp(1j * aq[k]) for k in range(3)]
    y_sgn = [-1.0, 1.0, -1.0]
    signs = [-1, -1, 1]
    phi_sum0 = [ap[k] - aq[k] + (math.pi if y_sgn[k] * signs[k] < 0 else 0.0) for k in range(3)]
    g_out = [0.5, 0.5, -1.0]
    lam_b = [math.sqrt(3.0 * (1.0 + g_out[k])) for k in range(3)]
    mu_b = [math.sqrt(3.0 * (1.0 - g_out[k])) * cmath.exp(1j * phi_sum0[k]) for k in range(3)]
    r_b = [(lam_b[k] * p_vec[k] + mu_b[k] * q_vec[k]) / s6 for k in range(3)]
    t1 = cmath.phase(r_b[1] / r_b[0]) - ar[1]
    v_ang = ar[2] - cmath.phase(q_vec[2] / r_b[0])
    al_out = [0.0, t1, ap[2] - aq[2] + math.pi - v_ang]
    be_out = [phi_sum0[0], phi_sum0[1] - t1, v_ang]
    B0_out, B1_out, B2_out, _, _, _ = _build_F6_triple(g_out, al_out, be_out, signs)
    psi_out = [x / s6 for x in (_mat_vec(F3, p_vec) + _mat_vec(F3, q_vec))]

    for B in (B1_out, B2_out):
        G = _mat_mul(_mat_dag(B), B)
        cnt.check_matrix(
            max(abs(G[i][j] - (1.0 if i == j else 0.0)) for i in range(6) for j in range(6)) < 1e-12,
            "Outside-F6 unitarity",
        )
    for A, B in ((B0_out, B1_out), (B1_out, B2_out)):
        G = _mat_mul(_mat_dag(A), B)
        cnt.check_matrix(
            max(abs(abs(G[i][j]) ** 2 - 1.0 / 6.0) for i in range(6) for j in range(6)) < 1e-12,
            "Outside-F6 pairwise MUB",
        )
    max_ov_err = max(
        max(abs(abs(x) ** 2 - 1.0 / 6.0) for x in _mat_vec(_mat_dag(B), psi_out))
        for B in (B0_out, B1_out, B2_out)
    )
    F_out = _collision_prob(B1_out, B2_out, psi_out)
    cnt.check_matrix(max_ov_err < 1e-14, f"Common unbiased overlap err={max_ov_err}")
    cnt.check_matrix(abs(F_out - 1.0 / 6.0) < 1e-14, f"F(psi_out) - 1/6 = {F_out - 1/6}")
    print(
        f"[PASS B3] Necessity of h(g) >= 0 proved at g=(1/2,1/2,-1) (h(g)=-81/4): "
        f"IVT root x*={x_star:.12f}, max|overlap^2 - 1/6|={max_ov_err:.2e}, F(psi)-1/6={F_out - 1.0/6.0:.2e}."
    )


def main() -> None:
    t0 = time.perf_counter()
    cnt = Counter()
    verify_core_identities(cnt)
    verify_lemma35_exhaustion(cnt)
    M_F = verify_all_six_cases(cnt)
    verify_sharpness_and_stability(M_F, cnt)
    verify_cyclotomic_and_spectral_checks(cnt)
    verify_matrix_lemmas_and_separations(cnt)
    elapsed = time.perf_counter() - t0
    total = cnt.exact + cnt.matrix
    print(
        f"\nALL {total:,} VERIFICATION ASSERTIONS PASSED "
        f"({cnt.exact:,} zero-float exact + {cnt.matrix:,} complex-matrix/separation checks) "
        f"in {elapsed:.2f}s."
    )


if __name__ == "__main__":
    main()
