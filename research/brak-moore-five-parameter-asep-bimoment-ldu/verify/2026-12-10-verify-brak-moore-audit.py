#!/usr/bin/env python3
"""
Clean-room independent verification script for the blind referee audit of:
  "Unconditional LDU decomposition of the five-parameter ASEP bimoment matrix
   and resolution of the Brak-Moore conjecture" (paper.tex)
against the primary source:
  R. Brak and W. Moore, arXiv:1902.06373v1 (2019).

Written strictly from scratch using only the Python standard library (exact
arbitrary-precision integers, fractions.Fraction, exact multivariate Laurent
polynomial arithmetic over Z[q, q^-1, a, b, c, d, X], and exact finite-field
GF(p) arithmetic). Zero floating-point operations.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys
import time
from typing import Dict, List, Sequence, Tuple

# =============================================================================
# Part 1: Exact Multivariate Laurent Polynomial Ring Z[q, a, b, c, d, X, +-1]
# =============================================================================

# Exponent order: (q, a, b, c, d, X)
VARS = ("q", "a", "b", "c", "d", "X")
ZERO_EXP = (0, 0, 0, 0, 0, 0)


class LPoly:
    """Exact Laurent polynomial in Z[q^+-1, a^+-1, b^+-1, c^+-1, d^+-1, X^+-1]."""

    __slots__ = ("terms",)

    def __init__(self, terms: Dict[Tuple[int, ...], int] | None = None):
        if terms is None:
            self.terms: Dict[Tuple[int, ...], int] = {}
        else:
            self.terms = {e: c for e, c in terms.items() if c != 0}

    @staticmethod
    def const(n: int) -> "LPoly":
        return LPoly({ZERO_EXP: n}) if n != 0 else LPoly()

    @staticmethod
    def var(name: str, power: int = 1) -> "LPoly":
        idx = VARS.index(name)
        exp = [0] * len(VARS)
        exp[idx] = power
        return LPoly({tuple(exp): 1})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def nterms(self) -> int:
        return len(self.terms)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, int):
            other = LPoly.const(other)
        if not isinstance(other, LPoly):
            return NotImplemented
        return self.terms == other.terms

    def __neg__(self) -> "LPoly":
        return LPoly({e: -c for e, c in self.terms.items()})

    def __add__(self, other: "LPoly | int") -> "LPoly":
        if isinstance(other, int):
            other = LPoly.const(other)
        res = dict(self.terms)
        for e, c in other.terms.items():
            nc = res.get(e, 0) + c
            if nc == 0:
                res.pop(e, None)
            else:
                res[e] = nc
        return LPoly(res)

    def __radd__(self, other: int) -> "LPoly":
        return self + other

    def __sub__(self, other: "LPoly | int") -> "LPoly":
        if isinstance(other, int):
            other = LPoly.const(other)
        res = dict(self.terms)
        for e, c in other.terms.items():
            nc = res.get(e, 0) - c
            if nc == 0:
                res.pop(e, None)
            else:
                res[e] = nc
        return LPoly(res)

    def __rsub__(self, other: int) -> "LPoly":
        return LPoly.const(other) - self

    def __mul__(self, other: "LPoly | int") -> "LPoly":
        if isinstance(other, int):
            if other == 0:
                return LPoly()
            return LPoly({e: c * other for e, c in self.terms.items()})
        if not self.terms or not other.terms:
            return LPoly()
        res: Dict[Tuple[int, ...], int] = {}
        for e1, c1 in self.terms.items():
            q1, a1, b1, cc1, d1, x1 = e1
            for e2, c2 in other.terms.items():
                e = (
                    q1 + e2[0],
                    a1 + e2[1],
                    b1 + e2[2],
                    cc1 + e2[3],
                    d1 + e2[4],
                    x1 + e2[5],
                )
                res[e] = res.get(e, 0) + c1 * c2
        return LPoly(res)

    def __rmul__(self, other: int) -> "LPoly":
        return self * other

    def __pow__(self, n: int) -> "LPoly":
        if n < 0:
            if len(self.terms) != 1:
                raise ValueError("Negative power only supported for monomials")
            (e, c), = self.terms.items()
            if c not in (1, -1):
                raise ValueError("Cannot invert non-unit integer coefficient")
            ne = tuple(v * n for v in e)
            nc = c if (n % 2 == 0 or c == 1) else -1
            return LPoly({ne: nc})
        res = LPoly.const(1)
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            base = base * base
            k >>= 1
        return res

    def subs_X_monomial(self, q_shift: int = 0, invert_X: bool = False,
                        p_pow: int = 0) -> "LPoly":
        """Substitute X -> q^{q_shift} * P^{p_pow} * X^{-1 if invert_X else 1}."""
        res: Dict[Tuple[int, ...], int] = {}
        for (eq, ea, eb, ec, ed, ex), c in self.terms.items():
            nx = -ex if invert_X else ex
            ne = (
                eq + q_shift * ex,
                ea + p_pow * ex,
                eb + p_pow * ex,
                ec + p_pow * ex,
                ed + p_pow * ex,
                nx,
            )
            res[ne] = res.get(ne, 0) + c
        return LPoly(res)

    def subs_X_const_1(self) -> "LPoly":
        """Substitute X = 1."""
        res: Dict[Tuple[int, ...], int] = {}
        for (eq, ea, eb, ec, ed, ex), c in self.terms.items():
            ne = (eq, ea, eb, ec, ed, 0)
            res[ne] = res.get(ne, 0) + c
        return LPoly(res)

    def swap_ac_bd(self) -> "LPoly":
        """Swap (a, c) <-> (b, d)."""
        res: Dict[Tuple[int, ...], int] = {}
        for (eq, ea, eb, ec, ed, ex), c in self.terms.items():
            ne = (eq, eb, ea, ed, ec, ex)
            res[ne] = res.get(ne, 0) + c
        return LPoly(res)

    def deg_X(self) -> int:
        if not self.terms:
            return -1
        return max(e[5] for e in self.terms)

    def min_deg_X(self) -> int:
        if not self.terms:
            return 0
        return min(e[5] for e in self.terms)

    def coeff_X(self, k: int) -> "LPoly":
        """Coefficient of X^k as an LPoly in (q, a, b, c, d)."""
        res = {}
        for e, c in self.terms.items():
            if e[5] == k:
                res[(e[0], e[1], e[2], e[3], e[4], 0)] = c
        return LPoly(res)


def poly_divmod_X_by_f0(num: LPoly, f_poly: LPoly) -> Tuple[LPoly, LPoly]:
    """
    Divide num (polynomial in X >= 0 over Z[q^+-1, a, b, c, d]) by a divisor
    f_poly of the form 1 + alpha * X^2 (or (1 - P X^2)^2) from the LOWEST X
    degree upward? No, even cleaner: f_poly = 1 - P X^2 has unit constant term
    1, wait: for polynomial divisibility in F[X], divide from the HIGHEST X
    degree downward if leading coeff is a monomial (-P)^r!
    Check: for f_m(X) = 1 - P q^m X^2, the leading X-coeff is -P q^m, which is
    a MONOMIAL in Z[q^+-1, a^+-1, b^+-1, c^+-1, d^+-1]! So exact division from
    the top X-degree works in Z[q^+-1, a^+-1, b^+-1, c^+-1, d^+-1][X]!
    """
    assert num.min_deg_X() >= 0 and f_poly.min_deg_X() >= 0
    df = f_poly.deg_X()
    assert df > 0
    lc_f = f_poly.coeff_X(df)
    assert lc_f.nterms() == 1, "Leading X-coeff must be a monomial"
    lc_f_inv = lc_f ** (-1)
    rem = num
    quot = LPoly()
    X = LPoly.var("X")
    while not rem.is_zero() and rem.deg_X() >= df:
        dr = rem.deg_X()
        lc_r = rem.coeff_X(dr)
        q_term = lc_r * lc_f_inv * (X ** (dr - df))
        quot = quot + q_term
        rem = rem - q_term * f_poly
    return quot, rem


# =============================================================================
# Part 2: Finite Field GF(p) Arithmetic
# =============================================================================


class GF:
    """Prime field GF(p) element for testing arbitrary characteristic fields."""

    __slots__ = ("val", "p")

    def __init__(self, val: int, p: int):
        self.p = p
        self.val = val % p

    def _coerce(self, other: "GF | int") -> "GF":
        if isinstance(other, int):
            return GF(other, self.p)
        if isinstance(other, GF):
            assert self.p == other.p
            return other
        return NotImplemented

    def __eq__(self, other: object) -> bool:
        if isinstance(other, int):
            return self.val == (other % self.p)
        if isinstance(other, GF):
            return self.p == other.p and self.val == other.val
        return False

    def __neg__(self) -> "GF":
        return GF(-self.val, self.p)

    def __add__(self, other: "GF | int") -> "GF":
        o = self._coerce(other)
        return GF(self.val + o.val, self.p)

    def __radd__(self, other: int) -> "GF":
        return GF(other + self.val, self.p)

    def __sub__(self, other: "GF | int") -> "GF":
        o = self._coerce(other)
        return GF(self.val - o.val, self.p)

    def __rsub__(self, other: int) -> "GF":
        return GF(other - self.val, self.p)

    def __mul__(self, other: "GF | int") -> "GF":
        o = self._coerce(other)
        return GF(self.val * o.val, self.p)

    def __rmul__(self, other: int) -> "GF":
        return GF(other * self.val, self.p)

    def __truediv__(self, other: "GF | int") -> "GF":
        o = self._coerce(other)
        if o.val == 0:
            raise ZeroDivisionError(f"Division by zero in GF({self.p})")
        return GF(self.val * pow(o.val, self.p - 2, self.p), self.p)

    def __rtruediv__(self, other: int) -> "GF":
        return GF(other, self.p) / self

    def __pow__(self, n: int) -> "GF":
        if n == 0:
            return GF(1, self.p)
        if n < 0:
            if self.val == 0:
                raise ZeroDivisionError("0 to negative power in GF(p)")
            inv = pow(self.val, self.p - 2, self.p)
            return GF(pow(inv, -n, self.p), self.p)
        return GF(pow(self.val, n, self.p), self.p)

    def __repr__(self) -> str:
        return f"GF({self.val} mod {self.p})"


# =============================================================================
# Part 3: Core Algebraic Formulas from arXiv:1902.06373v1
# =============================================================================


class PassCounter:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.log: List[str] = []

    def check(self, cond: bool, name: str) -> None:
        if cond:
            self.passed += 1
        else:
            self.failed += 1
            self.log.append(f"FAIL: {name}")
            print(f"  [FAIL] {name}")

    def section(self, title: str) -> None:
        print(f"\n=== {title} ===")


def run_symbolic_suite(pc: PassCounter) -> None:
    pc.section("Suite 1: Exact Symbolic Ring Z[q^+-1, a, b, c, d, X] Certificates")

    q = LPoly.var("q")
    qi = LPoly.var("q", -1)
    a = LPoly.var("a")
    b = LPoly.var("b")
    c = LPoly.var("c")
    d = LPoly.var("d")
    X = LPoly.var("X")
    P = a * b * c * d

    def f_m(m: int, arg_q_shift: int = 0) -> LPoly:
        # f_m(q^{arg_q_shift} X) = 1 - P q^{m + 2*arg_q_shift} X^2
        return 1 - P * (q ** (m + 2 * arg_q_shift)) * (X ** 2)

    # Raw BM19 Eqs. (1.17b) and (1.17c) numerators (q^{n-1} * bracket, q^n -> X)
    N_d_raw = qi * X * (
        b * d * (a + c)
        + (b + d) * q
        - P * (b + d) * qi * X
        - (b * d * (a + c) + P * (b + d)) * X
        - b * d * (a + c) * q * X
        + a * (b ** 2) * c * (d ** 2) * (a + c) * qi * (X ** 2)
        + P * (b + d) * (X ** 2)
    )
    N_e_raw = qi * X * (
        a * c * (b + d)
        + (a + c) * q
        - P * (a + c) * qi * X
        - (a * c * (b + d) + P * (a + c)) * X
        - a * c * (b + d) * q * X
        + (a ** 2) * b * (c ** 2) * d * (b + d) * qi * (X ** 2)
        + P * (a + c) * (X ** 2)
    )

    # Paper Eqs. (3.4)-(3.6) compact forms
    N_d = (
        X * ((b + d) + qi * b * d * (a + c)) * (1 + qi * P * (X ** 2))
        - (1 + qi) * (b * d * (a + c) + qi * P * (b + d)) * (X ** 2)
    )
    N_e = (
        X * ((a + c) + qi * a * c * (b + d)) * (1 + qi * P * (X ** 2))
        - (1 + qi) * (a * c * (b + d) + qi * P * (a + c)) * (X ** 2)
    )
    N_g = (
        (1 - P * qi * X)
        * (1 - q * X)
        * (1 - a * b * X)
        * (1 - b * c * X)
        * (1 - a * d * X)
        * (1 - c * d * X)
    )

    pc.check(N_d == N_d_raw, "N_d compact Eq.(3.4) == BM19 Eq.(1.17b) raw numerator")
    pc.check(N_e == N_e_raw, "N_e compact Eq.(3.5) == BM19 Eq.(1.17c) raw numerator")
    pc.check(N_d.swap_ac_bd() == N_e, "Symmetry (a,c)<->(b,d) swaps N_d and N_e")
    pc.check(N_g.swap_ac_bd() == N_g, "Symmetry (a,c)<->(b,d) preserves N_g")

    # Check term counts claimed in paper.tex Section 6.1 line 1185
    M_poly = N_g * (f_m(-2) ** 2) + (1 - q) * N_d * N_e * f_m(-1)
    print(
        f"  Term counts: |N_d|={N_d.nterms()}, |N_e|={N_e.nterms()}, "
        f"|N_g|={N_g.nterms()}, |M|={M_poly.nterms()}"
    )
    pc.check(N_d.nterms() == 16, "Claimed term count |N_d| == 16")
    pc.check(N_e.nterms() == 16, "Claimed term count |N_e| == 16")
    pc.check(N_g.nterms() == 54, "Claimed term count |N_g| == 54")
    pc.check(M_poly.nterms() == 168, "Claimed term count |M| == 168")

    # Lemma 2.2: k = 0 values and g_{-1} = 0
    N_d_at_1 = N_d.subs_X_const_1()
    N_e_at_1 = N_e.subs_X_const_1()
    f_m2_at_1 = f_m(-2).subs_X_const_1()
    pc.check(
        N_d_at_1 == f_m2_at_1 * ((b + d) - b * d * (a + c)),
        "Lemma 2.2: N_d(1) == (1 - P q^-2) * ((b+d) - bd(a+c))",
    )
    pc.check(
        N_e_at_1 == f_m2_at_1 * ((a + c) - a * c * (b + d)),
        "Lemma 2.2: N_e(1) == (1 - P q^-2) * ((a+c) - ac(b+d))",
    )
    N_g_shift_m1 = N_g.subs_X_monomial(q_shift=-1)
    pc.check(
        N_g_shift_m1.subs_X_const_1().is_zero(),
        "Lemma 2.2: N_g(q^-1) == 0 identically (automatic boundary vanishing)",
    )

    # Prop 3.1(a): Linear-combination factorizations
    rhs_lin_I = (
        f_m(0)
        * X
        * ((a + c) * (1 - P * (qi ** 2) * X) + qi * a * c * (b + d) * (1 - X))
    )
    rhs_lin_II = (
        f_m(-2)
        * X
        * ((a + c) * (1 - P * qi * X) + qi * a * c * (b + d) * (1 - q * X))
    )
    pc.check(
        N_e + a * c * X * N_d == rhs_lin_I,
        "Prop 3.1(a) Eq.(3.11): N_e + ac X N_d factorization",
    )
    pc.check(
        N_e + a * c * qi * X * N_d == rhs_lin_II,
        "Prop 3.1(a) Eq.(3.12): N_e + ac q^-1 X N_d factorization",
    )
    pc.check(
        N_d + b * d * X * N_e == rhs_lin_I.swap_ac_bd(),
        "Prop 3.1(a) companion: N_d + bd X N_e factorization",
    )
    pc.check(
        N_d + b * d * qi * X * N_e == rhs_lin_II.swap_ac_bd(),
        "Prop 3.1(a) companion: N_d + bd q^-1 X N_e factorization",
    )

    # Prop 3.1(b): sigma(X) = q / (P X) involution
    N_d_sig = N_d.subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)
    N_e_sig = N_e.subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)
    N_g_sig = N_g.subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)
    f0_sig = f_m(0).subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)
    fm2_sig = f_m(-2).subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)
    fm1_sig = f_m(-1).subs_X_monomial(q_shift=1, invert_X=True, p_pow=-1)

    pc.check(
        (P ** 2) * (X ** 4) * N_d_sig == (q ** 2) * N_d,
        "Prop 3.1(b): N_d(sigma(X)) == q^2/(P^2 X^4) N_d(X)",
    )
    pc.check(
        (P ** 2) * (X ** 4) * N_e_sig == (q ** 2) * N_e,
        "Prop 3.1(b): N_e(sigma(X)) == q^2/(P^2 X^4) N_e(X)",
    )
    pc.check(
        (P ** 3) * (X ** 6) * N_g_sig == (q ** 6) * N_g_shift_m1,
        "Prop 3.1(b): N_g(sigma(X)) == q^6/(P^3 X^6) N_g(q^-1 X)",
    )
    pc.check(
        P * (X ** 2) * f0_sig == -(q ** 2) * f_m(-2),
        "Prop 3.1(b): f_0(sigma(X)) == -q^2/(P X^2) f_{-2}(X)",
    )
    pc.check(
        P * (X ** 2) * fm2_sig == -f_m(0),
        "Prop 3.1(b): f_{-2}(sigma(X)) == -1/(P X^2) f_0(X)",
    )
    pc.check(
        P * (X ** 2) * fm1_sig == -q * f_m(-1),
        "Prop 3.1(b): f_{-1}(sigma(X)) == -q/(P X^2) f_{-1}(X)",
    )

    # Prop 3.2: All 5 diagonals directly in Z[q^+-1, a, b, c, d, X]
    # Diagonal +2
    C_p2 = (1 * (-a * c * q * X)) - q * (-a * c * X) * 1
    pc.check(C_p2.is_zero(), "Prop 3.2 Diagonal +2 identically 0")

    # Diagonal -2 (cleared of g denominators)
    N_g_shift_m2 = N_g.subs_X_monomial(q_shift=-2)
    C_m2 = (-b * d * qi * X * N_g_shift_m1) * N_g_shift_m2 - q * N_g_shift_m1 * (
        -b * d * (qi ** 2) * X * N_g_shift_m2
    )
    pc.check(C_m2.is_zero(), "Prop 3.2 Diagonal -2 identically 0")

    # Diagonal +1: (e'(qX) + ac qX d'(qX)) - q(e'(X) + ac q^-1 X d'(X))
    # Denominators: e'(qX), d'(qX) have f_0(X) f_2(X); e'(X), d'(X) have f_{-2}(X) f_0(X).
    # Common denom: f_{-2}(X) f_0(X) f_2(X).
    N_d_qX = N_d.subs_X_monomial(q_shift=1)
    N_e_qX = N_e.subs_X_monomial(q_shift=1)
    C_p1_num = (N_e_qX + a * c * q * X * N_d_qX) * f_m(-2) - q * (
        N_e + a * c * qi * X * N_d
    ) * f_m(2)
    pc.check(C_p1_num.is_zero(), "Prop 3.2 Diagonal +1 cleared numerator identically 0")

    # Diagonal -1: (d'(X) + bd X e'(X)) - q(d'(q^-1 X) + bd q^-2 X e'(q^-1 X))
    # Denominators: f_{-2}(X) f_0(X) and f_{-4}(X) f_{-2}(X). Common: f_{-4} f_{-2} f_0.
    N_d_qiX = N_d.subs_X_monomial(q_shift=-1)
    N_e_qiX = N_e.subs_X_monomial(q_shift=-1)
    C_m1_num = (N_d + b * d * X * N_e) * f_m(-4) - q * (
        N_d_qiX + b * d * (qi ** 2) * X * N_e_qiX
    ) * f_m(0)
    pc.check(C_m1_num.is_zero(), "Prop 3.2 Diagonal -1 cleared numerator identically 0")

    # Diagonal 0: N_R(X) == 0 identically!
    N_R = (
        N_g * (f_m(-2) ** 2)
        - q * N_g_shift_m1 * (f_m(0) ** 2)
        + (1 - q) * N_d * N_e * f_m(-1)
        - (1 - q) * f_m(-1) * (f_m(0) ** 2) * (f_m(-2) ** 2)
    )
    pc.check(N_R.is_zero(), "Prop 3.2 Diagonal 0: N_R(X) == 0 identically in Z[q^+-1,a,b,c,d,X]")

    # Explicit k = 0 Diagonal 0 certificate (no f_{-3}(1) anywhere!)
    d0_num = (b + d) - b * d * (a + c)
    e0_num = (a + c) - a * c * (b + d)
    C00_cleared = (
        N_g.subs_X_const_1()
        + (1 - q) * d0_num * e0_num * f_m(-1).subs_X_const_1()
        - (1 - q) * f_m(-1).subs_X_const_1() * (f_m(0).subs_X_const_1() ** 2)
    )
    pc.check(
        C00_cleared.is_zero(),
        "Prop 3.2 Diagonal 0 explicit k=0 cleared certificate (independent of f_{-3}(1))",
    )

    # Step 3 hand-proof sub-identities
    u = f_m(0)
    S_d = (b + d) - b * d * (a + c) * X
    S_d_tilde = (b + d) - qi * b * d * (a + c) * X
    S_e = (a + c) - a * c * (b + d) * X
    S_e_tilde = (a + c) - qi * a * c * (b + d) * X
    M4 = (1 - a * b * X) * (1 - b * c * X) * (1 - a * d * X) * (1 - c * d * X)
    pc.check(M4 == (u ** 2) - X * S_d * S_e, "Step 3 Identity 1 Eq.(3.27): M_4 == u^2 - X S_d S_e")
    pc.check(
        X * (1 - P * qi * X) * (1 - q * X) == -(X - qi) * (q * X - 1 + u),
        "Step 3 Identity 2 Eq.(3.28): two-factor identity",
    )
    pc.check(
        S_d * S_e_tilde + S_e * S_d_tilde - (1 + qi) * S_d * S_e
        == (1 - qi) * (a + c) * (b + d) * u,
        "Step 3 Identity 3 Eq.(3.29): cross-product identity",
    )
    B_d = qi * (b + d) * (1 + qi - X) - (qi ** 2) * b * d * (a + c) * X
    pc.check(
        N_d == (1 + qi) * (X - qi) * S_d + u * B_d,
        "Step 3 decomposition: N_d == (1+q^-1)(X-q^-1) S_d + u B_d",
    )
    pc.check(
        (1 - qi) * B_d - (qi ** 2) * (X - qi) * S_d == qi * (1 - X) * S_d_tilde,
        "Step 3 simplification: (1-q^-1)B_d - q^-2(X-q^-1)S_d == q^-1(1-X) S_d_tilde",
    )

    # Exact polynomial divisibility u^2 | M(X) and f_{-1} | (N_g f_{-2}^2 - q N_g(q^-1 X) f_0^2)
    q_M, r_M = poly_divmod_X_by_f0(M_poly, u ** 2)
    pc.check(r_M.is_zero(), "Step 3 exact divisibility: f_0(X)^2 | M(X)")
    # Also verify q_M actually lies in Z[q^+-1, a, b, c, d, X] (no negative a,b,c,d powers!)
    no_neg_abcd = all(
        e[1] >= 0 and e[2] >= 0 and e[3] >= 0 and e[4] >= 0 for e in q_M.terms
    )
    pc.check(
        no_neg_abcd and (q_M * (u ** 2) == M_poly),
        "Step 3 quotient M(X)/f_0(X)^2 lies in Z[q^+-1, a, b, c, d, X]!",
    )

    step2_part = N_g * (f_m(-2) ** 2) - q * N_g_shift_m1 * (f_m(0) ** 2)
    q_s2, r_s2 = poly_divmod_X_by_f0(step2_part, f_m(-1))
    pc.check(
        r_s2.is_zero() and q_s2 * f_m(-1) == step2_part,
        "Step 2 exact divisibility: f_{-1}(X) | (N_g f_{-2}^2 - q N_g(q^-1 X) f_0^2)",
    )

    # Prop 3.3: Boundary equations symbolically at k = 0
    rb_k0 = d0_num + b * d * e0_num - (b + d) * (1 - P)
    lb_k0 = e0_num + a * c * d0_num - (a + c) * (1 - P)
    pc.check(rb_k0.is_zero(), "Prop 3.3 Right boundary k=0 cleared numerator == 0")
    pc.check(lb_k0.is_zero(), "Prop 3.3 Left boundary k=0 cleared numerator == 0")

    # Askey-Wilson recurrence compatibility: BM19 Eqs. (1.13)-(1.15) & (4.8)-(4.10)
    s = a + b + c + d
    T = b * d * (a + c) + a * c * (b + d)  # = P * (a^-1 + b^-1 + c^-1 + d^-1)
    B_n_num = qi * X * (
        (1 + qi * P * (X ** 2)) * (q * s + T) - qi * X * (1 + q) * (P * s + q * T)
    )
    pc.check(
        N_d + N_e == B_n_num,
        "Askey-Wilson middle coeff: d'_n + e'_n == B_n (BM19 Eq.(1.14))",
    )
    AC_num = (
        (1 - qi * P * X)
        * (1 - q * X)
        * (1 - a * b * X)
        * (1 - a * c * X)
        * (1 - a * d * X)
        * (1 - b * c * X)
        * (1 - b * d * X)
        * (1 - c * d * X)
    )
    pc.check(
        (1 - a * c * X) * (1 - b * d * X) * N_g == AC_num,
        "Askey-Wilson off-diag product: (1-ac q^n)(1-bd q^n) g_n == A_n C_{n+1}",
    )


# =============================================================================
# Part 4: Exact Generic-Field Engine (works for Fraction AND GF(p))
# =============================================================================


class FiveParamASEP:
    """Exact algebraic implementation over any field supporting +, -, *, /, **."""

    def __init__(self, q, a, b, c, d, one, zero):
        self.q = q
        self.a = a
        self.b = b
        self.c = c
        self.d = d
        self.P = a * b * c * d
        self.one = one
        self.zero = zero
        self.ac = a * c
        self.bd = b * d
        self.ap_c = a + c
        self.bp_d = b + d

    def check_nondeg(self, max_m: int) -> bool:
        if self.q == self.zero:
            return False
        for m in range(-2, max_m + 1):
            if self.one - self.P * (self.q ** m) == self.zero:
                return False
        return True

    def d_prime(self, n: int):
        assert n >= 0
        q, a, b, c, d, P = self.q, self.a, self.b, self.c, self.d, self.P
        denom = (self.one - P * (q ** (2 * n - 2))) * (self.one - P * (q ** (2 * n)))
        bracket = (
            self.bd * self.ap_c
            + self.bp_d * q
            - P * self.bp_d * (q ** (n - 1))
            - (self.bd * self.ap_c + P * self.bp_d) * (q ** n)
            - self.bd * self.ap_c * (q ** (n + 1))
            + a * b * b * c * d * d * self.ap_c * (q ** (2 * n - 1))
            + P * self.bp_d * (q ** (2 * n))
        )
        return (q ** (n - 1)) * bracket / denom

    def e_prime(self, n: int):
        assert n >= 0
        q, a, b, c, d, P = self.q, self.a, self.b, self.c, self.d, self.P
        denom = (self.one - P * (q ** (2 * n - 2))) * (self.one - P * (q ** (2 * n)))
        bracket = (
            self.ac * self.bp_d
            + self.ap_c * q
            - P * self.ap_c * (q ** (n - 1))
            - (self.ac * self.bp_d + P * self.ap_c) * (q ** n)
            - self.ac * self.bp_d * (q ** (n + 1))
            + a * a * b * c * c * d * self.bp_d * (q ** (2 * n - 1))
            + P * self.ap_c * (q ** (2 * n))
        )
        return (q ** (n - 1)) * bracket / denom

    def g(self, n: int):
        if n == -1:
            return self.zero
        assert n >= 0
        q, a, b, c, d, P = self.q, self.a, self.b, self.c, self.d, self.P
        qn = q ** n
        num = (
            (self.one - P * (q ** (n - 1)))
            * (self.one - q * qn)
            * (self.one - a * b * qn)
            * (self.one - b * c * qn)
            * (self.one - a * d * qn)
            * (self.one - c * d * qn)
        )
        den = (
            (self.one - P * (q ** (2 * n - 1)))
            * ((self.one - P * (q ** (2 * n))) ** 2)
            * (self.one - P * (q ** (2 * n + 1)))
        )
        return num / den

    def build_B(self, N: int, mode: str = "col"):
        """
        Build N x N bimoment matrix B_{i,j} (0 <= i, j < N) directly from
        BM19 Theorem 2 (Eqs. (3.3a)-(3.4b)).
        To compute B_{i,j} for 0 <= i,j < N via Eq.(3.3a) ("col"), we need
        B_{r,0} for r up to 2*N - 2. Via Eq.(3.3b) ("row"), we need B_{0,s} up to 2*N - 2.
        """
        M = 2 * N
        # Boundary column 0: B_{i,0}
        col0 = [self.zero] * M
        col0[0] = self.one
        for i in range(1, M):
            qi_m1 = self.q ** (i - 1)
            prev2 = col0[i - 2] if i >= 2 else self.zero
            num = (self.bp_d - self.bd * self.ap_c * qi_m1) * col0[i - 1] - self.bd * (
                self.one - qi_m1
            ) * prev2
            den = self.one - self.P * qi_m1
            col0[i] = num / den

        # Boundary row 0: B_{0,j}
        row0 = [self.zero] * M
        row0[0] = self.one
        for j in range(1, M):
            qj_m1 = self.q ** (j - 1)
            prev2 = row0[j - 2] if j >= 2 else self.zero
            num = (self.ap_c - self.ac * self.bp_d * qj_m1) * row0[j - 1] - self.ac * (
                self.one - qj_m1
            ) * prev2
            den = self.one - self.P * qj_m1
            row0[j] = num / den

        if mode == "col":
            # Generate column by column using Eq. (3.3a)
            cols = [col0]
            for j in range(1, N):
                prev = cols[j - 1]
                cur_len = len(prev) - 1
                cur = [self.zero] * cur_len
                cur[0] = row0[j]
                for i in range(1, cur_len):
                    qi = self.q ** i
                    cur[i] = (
                        (self.one - qi) * prev[i - 1]
                        + self.ap_c * qi * prev[i]
                        - self.ac * qi * prev[i + 1]
                    )
                cols.append(cur)
            return [[cols[j][i] for j in range(N)] for i in range(N)]
        else:
            # Generate row by row using Eq. (3.3b)
            rows = [row0]
            for i in range(1, N):
                prev = rows[i - 1]
                cur_len = len(prev) - 1
                cur = [self.zero] * cur_len
                cur[0] = col0[i]
                for j in range(1, cur_len):
                    qj = self.q ** j
                    cur[j] = (
                        (self.one - qj) * prev[j - 1]
                        + self.bp_d * qj * prev[j]
                        - self.bd * qj * prev[j + 1]
                    )
                rows.append(cur)
            return [rows[i][:N] for i in range(N)]

    def build_L_U_D(self, N: int, perturb_d1=None, perturb_g1=None):
        dp = [self.d_prime(k) for k in range(N + 2)]
        ep = [self.e_prime(k) for k in range(N + 2)]
        gv = [self.g(k) for k in range(N + 2)]
        if perturb_d1 is not None and len(dp) > 1:
            dp[1] = dp[1] + perturb_d1
        if perturb_g1 is not None and len(gv) > 1:
            gv[1] = gv[1] + perturb_g1

        L = [[self.zero] * N for _ in range(N)]
        L[0][0] = self.one
        for i in range(1, N):
            for j in range(0, i + 1):
                t1 = L[i - 1][j - 1] if j >= 1 else self.zero
                t2 = dp[j] * L[i - 1][j]
                t3 = (
                    -self.bd * (self.q ** j) * gv[j] * L[i - 1][j + 1]
                    if j + 1 < N
                    else self.zero
                )
                L[i][j] = t1 + t2 + t3

        U = [[self.zero] * N for _ in range(N)]
        U[0][0] = self.one
        for j in range(1, N):
            for i in range(0, j + 1):
                t1 = U[i - 1][j - 1] if i >= 1 else self.zero
                t2 = ep[i] * U[i][j - 1]
                t3 = (
                    -self.ac * (self.q ** i) * gv[i] * U[i + 1][j - 1]
                    if i + 1 < N
                    else self.zero
                )
                U[i][j] = t1 + t2 + t3

        D = [self.one] * N
        for n in range(1, N):
            D[n] = D[n - 1] * gv[n - 1]
        return L, D, U, dp, ep, gv

    def build_Linv_Uinv(self, N: int):
        dp = [self.d_prime(k) for k in range(N + 2)]
        ep = [self.e_prime(k) for k in range(N + 2)]
        gv = [self.g(k) for k in range(N + 2)]

        Linv = [[self.zero] * N for _ in range(N)]
        Linv[0][0] = self.one
        for i in range(1, N):
            for j in range(0, i + 1):
                t1 = Linv[i - 1][j - 1] if j >= 1 else self.zero
                t2 = -dp[i - 1] * Linv[i - 1][j]
                t3 = (
                    self.bd * (self.q ** (i - 2)) * gv[i - 2] * Linv[i - 2][j]
                    if i >= 2
                    else self.zero
                )
                Linv[i][j] = t1 + t2 + t3

        Uinv = [[self.zero] * N for _ in range(N)]
        Uinv[0][0] = self.one
        for j in range(1, N):
            for i in range(0, j + 1):
                t1 = Uinv[i - 1][j - 1] if i >= 1 else self.zero
                t2 = -ep[j - 1] * Uinv[i][j - 1]
                t3 = (
                    self.ac * (self.q ** (j - 2)) * gv[j - 2] * Uinv[i][j - 2]
                    if j >= 2
                    else self.zero
                )
                Uinv[i][j] = t1 + t2 + t3
        return Linv, Uinv

    def build_sd_se(self, M: int, flip_sd_sign: bool = False, flip_se_sign: bool = False,
                    perturb_d1=None, perturb_g1=None):
        dp = [self.d_prime(k) for k in range(M + 2)]
        ep = [self.e_prime(k) for k in range(M + 2)]
        gv = [self.g(k) for k in range(M + 2)]
        if perturb_d1 is not None and len(dp) > 1:
            dp[1] = dp[1] + perturb_d1
        if perturb_g1 is not None and len(gv) > 1:
            gv[1] = gv[1] + perturb_g1

        sd = [[self.zero] * M for _ in range(M)]
        se = [[self.zero] * M for _ in range(M)]
        sd_sub_sign = self.one if flip_sd_sign else -self.one
        se_sup_sign = self.one if flip_se_sign else -self.one
        for k in range(M):
            sd[k][k] = dp[k]
            se[k][k] = ep[k]
            if k + 1 < M:
                sd[k][k + 1] = self.one
                se[k][k + 1] = se_sup_sign * self.ac * (self.q ** k)
            if k >= 1:
                sd[k][k - 1] = sd_sub_sign * self.bd * (self.q ** (k - 1)) * gv[k - 1]
                se[k][k - 1] = gv[k - 1]
        return sd, se

    def aw_det_product(self, n: int):
        """Theorem 4 (BM19 Eq.(3.27)) Askey-Wilson q-Pochhammer product for det B^(n)."""
        q, a, b, c, d, P = self.q, self.a, self.b, self.c, self.d, self.P
        res = self.one
        for i in range(1, n + 1):
            num = self.one
            den = self.one
            for k in range(i):
                qk = q ** k
                q2k = q ** (2 * k)
                num = (
                    num
                    * (self.one - (P / q) * qk)
                    * (self.one - q * qk)
                    * (self.one - a * b * qk)
                    * (self.one - b * c * qk)
                    * (self.one - a * d * qk)
                    * (self.one - c * d * qk)
                )
                den = (
                    den
                    * (self.one - (P / q) * q2k)
                    * ((self.one - P * q2k) ** 2)
                    * (self.one - P * q * q2k)
                )
            res = res * (num / den)
        return res

    def eval_word_via_normal_ordering(self, word: str, B: List[List]):
        """
        Compute L(w) directly from Definition 1 using exact normal ordering:
          e*d -> q^-1 * d*e - q^-1 * (1 - q)
        until every term is d^i e^j, then substitute B_{i,j}.
        """
        # Represent linear combination of words as dict: word -> coeff
        expr = {word: self.one}
        qi = self.one / self.q
        c_const = -qi * (self.one - self.q)
        total = self.zero
        while expr:
            w, coeff = expr.popitem()
            if coeff == self.zero:
                continue
            idx = w.find("ed")
            if idx == -1:
                i = w.count("d")
                j = w.count("e")
                assert w == ("d" * i + "e" * j)
                total = total + coeff * B[i][j]
            else:
                w1 = w[:idx] + "de" + w[idx + 2 :]
                w2 = w[:idx] + w[idx + 2 :]
                expr[w1] = expr.get(w1, self.zero) + coeff * qi
                expr[w2] = expr.get(w2, self.zero) + coeff * c_const
        return total


def mat_mul(A, B, zero):
    n = len(A)
    m = len(B[0])
    p = len(B)
    out = [[zero] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(p):
            aik = Ai[k]
            if aik == zero:
                continue
            Bk = B[k]
            for j in range(m):
                out[i][j] = out[i][j] + aik * Bk[j]
    return out


def mat_vec(A, v, zero):
    out = [zero] * len(A)
    for i, row in enumerate(A):
        s = zero
        for a, x in zip(row, v):
            if a != zero and x != zero:
                s = s + a * x
        out[i] = s
    return out


def vec_mat(v, A, zero):
    m = len(A[0])
    out = [zero] * m
    for i, x in enumerate(v):
        if x == zero:
            continue
        row = A[i]
        for j in range(m):
            if row[j] != zero:
                out[j] = out[j] + x * row[j]
    return out


def bareiss_det_fraction(mat: List[List[Fraction]]) -> Fraction:
    """
    Exact fraction-free integer Bareiss determinant after clearing row
    denominators by row LCMs.
    """
    n = len(mat)
    row_lcms: List[int] = []
    int_mat: List[List[int]] = []
    for i in range(n):
        lcm_val = 1
        for x in mat[i]:
            lcm_val = math.lcm(lcm_val, x.denominator)
        row_lcms.append(lcm_val)
        int_mat.append([int(x * lcm_val) for x in mat[i]])

    # Exact Bareiss algorithm with row pivoting if pivot == 0
    M = [row[:] for row in int_mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_r = r
                    break
            if swap_r == -1:
                return Fraction(0)
            M[k], M[swap_r] = M[swap_r], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = piv * M[i][j] - M[i][k] * M[k][j]
                assert num % prev_pivot == 0
                M[i][j] = num // prev_pivot
            M[i][k] = 0
        prev_pivot = piv

    det_int = sign * M[n - 1][n - 1]
    denom_prod = 1
    for l in row_lcms:
        denom_prod *= l
    return Fraction(det_int, denom_prod)


def gauss_det_field(mat, one, zero):
    """Independent exact Gaussian elimination determinant over any field."""
    n = len(mat)
    M = [row[:] for row in mat]
    det = one
    for k in range(n):
        piv_r = -1
        for r in range(k, n):
            if M[r][k] != zero:
                piv_r = r
                break
        if piv_r == -1:
            return zero
        if piv_r != k:
            M[k], M[piv_r] = M[piv_r], M[k]
            det = -det
        piv = M[k][k]
        det = det * piv
        for i in range(k + 1, n):
            factor = M[i][k] / piv
            if factor == zero:
                continue
            for j in range(k + 1, n):
                M[i][j] = M[i][j] - factor * M[k][j]
    return det


def verify_tuple(
    pc: PassCounter,
    label: str,
    q,
    a,
    b,
    c,
    d,
    one,
    zero,
    N_mat: int = 8,
    N_det: int = 7,
    check_words_len: int = 5,
    is_fraction: bool = True,
    expect_gk_nonzero: bool = True,
    expected_326_fail_count: int | None = None,
) -> Dict[str, object]:
    eng = FiveParamASEP(q, a, b, c, d, one, zero)
    pc.check(eng.check_nondeg(2 * N_mat + 4), f"[{label}] standing non-degeneracy (1.2)")

    # 1. Mutual consistency of Theorem 2 Eqs. (3.3a) and (3.3b)
    B_col = eng.build_B(N_mat, mode="col")
    B_row = eng.build_B(N_mat, mode="row")
    pc.check(B_col == B_row, f"[{label}] Theorem 2 Eq.(3.3a) == Eq.(3.3b) ({N_mat}x{N_mat})")
    B = B_col

    # 2. L, D, U and LDU == B
    L, D, U, dp, ep, gv = eng.build_L_U_D(N_mat)
    DU = [[D[i] * U[i][j] for j in range(N_mat)] for i in range(N_mat)]
    LDU = mat_mul(L, DU, zero)
    pc.check(LDU == B, f"[{label}] Exact LDU == B ({N_mat}x{N_mat})")

    # 3. Operators sd, se: commutator on interior [0..N_mat-1] (pad by +3 so truncation is exact)
    M_op = N_mat + 4
    sd, se = eng.build_sd_se(M_op)
    sd_se = mat_mul(sd, se, zero)
    se_sd = mat_mul(se, sd, zero)
    comm_ok = True
    for i in range(N_mat):
        for j in range(N_mat):
            lhs = sd_se[i][j] - q * se_sd[i][j]
            rhs = (one - q) if i == j else zero
            if lhs != rhs:
                comm_ok = False
    pc.check(comm_ok, f"[{label}] Commutator sd*se - q*se*sd == (1-q)I on {N_mat}x{N_mat}")

    # 4. Boundary vector relations
    e0 = [one if k == 0 else zero for k in range(M_op)]
    sd_e0 = mat_vec(sd, e0, zero)
    se_e0 = mat_vec(se, e0, zero)
    rb_ok = all(
        sd_e0[k] + eng.bd * se_e0[k] - eng.bp_d * e0[k] == zero for k in range(N_mat)
    )
    e0_sd = vec_mat(e0, sd, zero)
    e0_se = vec_mat(e0, se, zero)
    lb_ok = all(
        e0_se[k] + eng.ac * e0_sd[k] - eng.ap_c * e0[k] == zero for k in range(N_mat)
    )
    pc.check(rb_ok, f"[{label}] Right boundary (sd + bd*se - (b+d)I)e0 == 0")
    pc.check(lb_ok, f"[{label}] Left boundary e0^T(se + ac*sd - (a+c)I) == 0")

    # 5. Lemma 2.1: e0^T sd^i == row i of L; se^j e0 == col j of D*U
    row_ok = True
    v_row = e0[:]
    for i in range(N_mat):
        for k in range(N_mat):
            if v_row[k] != L[i][k]:
                row_ok = False
        v_row = vec_mat(v_row, sd, zero)
    pc.check(row_ok, f"[{label}] Lemma 2.1(a): e0^T sd^i == row i of L (0..{N_mat-1})")

    col_ok = True
    v_col = e0[:]
    for j in range(N_mat):
        for k in range(N_mat):
            if v_col[k] != DU[k][j]:
                col_ok = False
        v_col = mat_vec(se, v_col, zero)
    pc.check(col_ok, f"[{label}] Lemma 2.1(b): se^j e0 == col j of D*U (0..{N_mat-1})")

    # 6. Corollary 2: L^-1 and U^-1
    Linv, Uinv = eng.build_Linv_Uinv(N_mat)
    I_N = [[one if i == j else zero for j in range(N_mat)] for i in range(N_mat)]
    pc.check(mat_mul(Linv, L, zero) == I_N, f"[{label}] Corollary 2: L^-1 * L == I")
    pc.check(mat_mul(L, Linv, zero) == I_N, f"[{label}] Corollary 2: L * L^-1 == I")
    pc.check(mat_mul(Uinv, U, zero) == I_N, f"[{label}] Corollary 2: U^-1 * U == I")
    pc.check(mat_mul(U, Uinv, zero) == I_N, f"[{label}] Corollary 2: U * U^-1 == I")

    # 7. Theorem 4: Determinants (Bareiss + Gauss + prod D_k + Askey-Wilson q-Pochhammer)
    max_bits = 0
    dets_out = []
    det_ok = True
    for n in range(N_det + 1):
        sub = [row[: n + 1] for row in B[: n + 1]]
        d_gauss = gauss_det_field(sub, one, zero)
        d_prod = one
        for k in range(n + 1):
            d_prod = d_prod * D[k]
        d_aw = eng.aw_det_product(n)
        if is_fraction:
            d_bar = bareiss_det_fraction(sub)
            if not (d_bar == d_gauss == d_prod == d_aw):
                det_ok = False
            max_bits = max(max_bits, d_bar.numerator.bit_length(), d_bar.denominator.bit_length())
            dets_out.append(d_bar)
        else:
            if not (d_gauss == d_prod == d_aw):
                det_ok = False
            dets_out.append(d_gauss)
    pc.check(det_ok, f"[{label}] Theorem 4: Bareiss == Gauss == prod(D_k) == AW product (n=0..{N_det})")

    # 8. Theorems 5, 6, 7, 8, 9 (Bi-orthogonality, recurrences, moments X, Y, similarity)
    # L^-1 B U^-1 == diag(D)
    biorth = mat_mul(mat_mul(Linv, B, zero), Uinv, zero)
    D_mat = [[D[i] if i == j else zero for j in range(N_mat)] for i in range(N_mat)]
    pc.check(biorth == D_mat, f"[{label}] Theorem 5/Cor 3: L(P_n Q_m) == D_n delta_{{n,m}}")

    # Theorem 7: d P_n(d) == P_{n+1}(d) + d'_n P_n(d) - bd q^{n-1} g_{n-1} P_{n-1}(d)
    # In coefficient space: row n of Linv shifted right by 1 equals row n+1 + d'_n row n - bd q^{n-1} g_{n-1} row n-1
    t7_p_ok = True
    for n in range(N_mat - 1):
        for r in range(n + 2):
            lhs = Linv[n][r - 1] if r >= 1 else zero
            rhs = Linv[n + 1][r] + dp[n] * Linv[n][r]
            if n >= 1:
                rhs = rhs - eng.bd * (q ** (n - 1)) * gv[n - 1] * Linv[n - 1][r]
            if lhs != rhs:
                t7_p_ok = False
    t7_q_ok = True
    for n in range(N_mat - 1):
        for r in range(n + 2):
            lhs = Uinv[r - 1][n] if r >= 1 else zero
            rhs = Uinv[r][n + 1] + ep[n] * Uinv[r][n]
            if n >= 1:
                rhs = rhs - eng.ac * (q ** (n - 1)) * gv[n - 1] * Uinv[r][n - 1]
            if lhs != rhs:
                t7_q_ok = False
    pc.check(t7_p_ok and t7_q_ok, f"[{label}] Theorem 7: 3-term recurrences for P_n(d) and Q_n(e)")

    # Theorem 8 & 9: X_{n,m} = L(P_n d Q_m) and Y_{n,m} = L(P_n e Q_m)
    # Since B_{k+1, l} = L(d^k d e^l) and B_{k, l+1} = L(d^k e e^l),
    # build (N_mat-1)x(N_mat-1) shifted matrices B_d and B_e
    N_xy = N_mat - 1
    B_d = [[B[k + 1][l] for l in range(N_xy)] for k in range(N_xy)]
    B_e = [[B[k][l + 1] for l in range(N_xy)] for k in range(N_xy)]
    Linv_sub = [row[:N_xy] for row in Linv[:N_xy]]
    Uinv_sub = [row[:N_xy] for row in Uinv[:N_xy]]
    X_direct = mat_mul(mat_mul(Linv_sub, B_d, zero), Uinv_sub, zero)
    Y_direct = mat_mul(mat_mul(Linv_sub, B_e, zero), Uinv_sub, zero)
    sd_sub = [row[:N_xy] for row in sd[:N_xy]]
    se_sub = [row[:N_xy] for row in se[:N_xy]]
    D_sub = [[D[i] if i == j else zero for j in range(N_xy)] for i in range(N_xy)]
    pc.check(
        X_direct == mat_mul(sd_sub, D_sub, zero),
        f"[{label}] Theorems 8 & 9: X == sd * D ({N_xy}x{N_xy})",
    )
    pc.check(
        Y_direct == mat_mul(se_sub, D_sub, zero),
        f"[{label}] Theorems 8 & 9: Y == se * D ({N_xy}x{N_xy})",
    )
    if expect_gk_nonzero:
        pc.check(all(gv[k] != zero for k in range(N_mat)), f"[{label}] g_k != 0 for k=0..{N_mat-1}")

    # 9. Word functional check: all binary words of length <= check_words_len
    words: List[str] = [""]
    for length in range(1, check_words_len + 1):
        for mask in range(1 << length):
            w = "".join("d" if (mask >> bit) & 1 == 0 else "e" for bit in range(length))
            words.append(w)
    words_ok = True
    for w in words:
        val_def1 = eng.eval_word_via_normal_ordering(w, B)
        # Compute e0^T w(sd, se) e0
        v = e0[:]
        for ch in reversed(w):
            v = mat_vec(sd if ch == "d" else se, v, zero)
        val_op = v[0]
        if val_def1 != val_op:
            words_ok = False
    pc.check(words_ok, f"[{label}] Word functional L(w) == e0^T w(sd,se) e0 ({len(words)}/{len(words)} words)")

    # 10. Remark 4.2: Corrected Eq. (4.4) vs Printed Eq. (3.26) (spurious g_m)
    # Need B up to N_mat + 1 so m+1 is in range for m = 0..N_mat-1
    B_ext = eng.build_B(N_mat + 1, mode="col")
    Linv_ext, _ = eng.build_Linv_Uinv(N_mat + 1)
    LB = mat_mul(Linv_ext, B_ext, zero)
    corr_ok = True
    printed_fail_count = 0
    printed_formula_match = True
    disc_2_0 = None
    for n in range(1, N_mat):
        for m in range(0, N_mat):
            lhs = LB[n][m]
            t1 = (one - (q ** m)) * (LB[n - 1][m - 1] if m >= 1 else zero)
            t2 = (eng.bp_d * (q ** m) - dp[n - 1]) * LB[n - 1][m]
            t3_corr = -eng.bd * (q ** m) * LB[n - 1][m + 1]
            t3_print = t3_corr * gv[m]  # spurious factor g_m in BM19 Eq.(3.26)
            t4 = (
                eng.bd * (q ** (n - 2)) * gv[n - 2] * LB[n - 2][m]
                if n >= 2
                else zero
            )
            if lhs != t1 + t2 + t3_corr + t4:
                corr_ok = False
            if n == m + 2:
                disc = lhs - (t1 + t2 + t3_print + t4)
                expected_disc = -eng.bd * (q ** m) * (one - gv[m]) * D[m + 1]
                if disc != expected_disc:
                    printed_formula_match = False
                if disc != zero:
                    printed_fail_count += 1
                if n == 2 and m == 0:
                    disc_2_0 = disc
    pc.check(
        corr_ok,
        f"[{label}] Corrected Eq.(4.4) exact on all {(N_mat-1)*N_mat} pairs (n=1..{N_mat-1}, m=0..{N_mat-1})",
    )
    pc.check(
        printed_formula_match,
        f"[{label}] Printed Eq.(3.26) discrepancy matches -bd q^m (1-g_m) D_{{m+1}} for all n=m+2",
    )
    if expected_326_fail_count is not None:
        pc.check(
            printed_fail_count == expected_326_fail_count,
            f"[{label}] Printed Eq.(3.26) fail count {printed_fail_count} == expected {expected_326_fail_count}",
        )

    return {
        "max_bits": max_bits,
        "dets": dets_out,
        "d0": dp[0],
        "e0": ep[0],
        "g0": gv[0],
        "disc_2_0": disc_2_0,
    }


def run_rational_and_benchmark_suite(pc: PassCounter) -> None:
    pc.section("Suite 2: Independent Rational Tuples & Paper Benchmark Cross-Checks")
    F = Fraction

    # 2A: All 6 tuples from Table 2 of paper.tex (for exact audit of reported values)
    paper_tuples = [
        ("Table2-1", (F(2, 3), F(1, 2), F(1, 3), F(1, 5), F(1, 7)), True, 1088),
        ("Table2-2", (F(3, 5), F(2, 7), F(-1, 3), F(4, 5), F(3, 11)), True, 1572),
        ("Table2-3", (F(5, 2), F(7, 3), F(11, 5), F(-2, 9), F(13, 7)), True, 1353),
        ("Table2-4-phys", (F(1, 2), F(2, 3), F(3, 4), F(-1, 5), F(-1, 7)), True, 578),
        ("Table2-5-negq", (F(-3, 4), F(5, 6), F(-2, 5), F(3, 7), F(-4, 9)), True, 845),
        ("Table2-6-3param", (F(2, 3), F(3, 5), F(4, 7), F(0), F(0)), False, 271),
    ]
    for label, (q, a, b, c, d), exp_326_fail, exp_bits in paper_tuples:
        info = verify_tuple(
            pc,
            label,
            q,
            a,
            b,
            c,
            d,
            F(1),
            F(0),
            N_mat=10,
            N_det=7,
            check_words_len=5,
            is_fraction=True,
            expect_gk_nonzero=True,
            expected_326_fail_count=(8 if exp_326_fail else 0),
        )
        pc.check(
            info["max_bits"] == exp_bits,
            f"[{label}] Reported max bits {info['max_bits']} == {exp_bits}",
        )
        if label == "Table2-4-phys":
            # Verify Vieta map from (alpha, beta, gamma, delta, q) = (3/8, 1/3, 1/20, 1/28, 1/2)
            al, be, ga, de = F(3, 8), F(1, 3), F(1, 20), F(1, 28)
            pc.check(a + c == (1 - q - al + ga) / al, "[phys] Vieta a+c match")
            pc.check(a * c == -ga / al, "[phys] Vieta ac match")
            pc.check(b + d == (1 - q - be + de) / be, "[phys] Vieta b+d match")
            pc.check(b * d == -de / be, "[phys] Vieta bd match")
            pc.check(info["d0"] == F(2, 3), "[phys] d'_0 == 2/3")
            pc.check(info["e0"] == F(5, 9), "[phys] e'_0 == 5/9")
            pc.check(info["g0"] == F(1190, 3753), "[phys] g_0 == 1190/3753")
            pc.check(info["dets"][0] == F(1), "[phys] det B^(0) == 1")
            pc.check(info["dets"][1] == F(1190, 3753), "[phys] det B^(1) == 1190/3753")
            pc.check(
                info["dets"][2] == F(4614560104000, 73376995271229),
                "[phys] det B^(2) == 4614560104000/73376995271229",
            )
            pc.check(
                info["disc_2_0"] == F(217855, 9390006),
                "[phys] Printed (3.26) discrepancy at (2,0) == 217855/9390006",
            )

    # 2B: Fresh independent rational tuples (completely distinct from Table 2)
    fresh_tuples = [
        ("Fresh-1", (F(4, 7), F(1, 4), F(2, 5), F(3, 8), F(5, 9)), True),
        ("Fresh-2", (F(-2, 5), F(7, 11), F(-3, 8), F(5, 13), F(-4, 7)), True),
        ("Fresh-3-qgt1", (F(7, 3), F(-1, 2), F(3, 4), F(-5, 6), F(2, 3)), True),
        ("Fresh-4-ac0", (F(3, 4), F(2, 5), F(3, 7), F(0), F(5, 11)), True),
        ("Fresh-5-bd0", (F(3, 4), F(2, 5), F(3, 7), F(5, 11), F(0)), False),
    ]
    for label, (q, a, b, c, d), exp_326_fail in fresh_tuples:
        verify_tuple(
            pc,
            label,
            q,
            a,
            b,
            c,
            d,
            F(1),
            F(0),
            N_mat=7,
            N_det=6,
            check_words_len=4,
            is_fraction=True,
            expect_gk_nonzero=True,
            expected_326_fail_count=(5 if exp_326_fail else 0),
        )


def run_adversarial_edge_case_suite(pc: PassCounter) -> None:
    pc.section("Suite 3: Adversarial Edge Cases (Poles, Roots of Unity, g_k=0, GF(p))")
    F = Fraction

    # Edge 1: 1 - P q^{-3} == 0 (ALLOWED by standing hypothesis (1.2), m >= -2!)
    # q = 1/2, P = 1/8 => 1 - P q^{-3} = 1 - (1/8)*8 = 0, while 1 - P q^m = 1 - 2^{-3-m} != 0 for m >= -2.
    q, a, b, c, d = F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1)
    pc.check(1 - (a * b * c * d) * (q ** (-3)) == 0, "[Edge-1] Confirm 1 - P q^-3 == 0")
    verify_tuple(
        pc,
        "Edge-1-pole-m-3",
        q,
        a,
        b,
        c,
        d,
        F(1),
        F(0),
        N_mat=7,
        N_det=6,
        check_words_len=4,
        is_fraction=True,
        expect_gk_nonzero=True,
        expected_326_fail_count=5,
    )

    # Edge 2: q = 1 (all g_k == 0, P != 1 => (1.2) holds!)
    verify_tuple(
        pc,
        "Edge-2-q=1",
        F(1),
        F(1, 2),
        F(1, 3),
        F(1, 5),
        F(1, 7),
        F(1),
        F(0),
        N_mat=7,
        N_det=6,
        check_words_len=4,
        is_fraction=True,
        expect_gk_nonzero=False,
        expected_326_fail_count=0,
    )

    # Edge 3: q = -1 (2nd root of unity; g_0 != 0, g_1 == 0, D_0=1, D_1=g_0, D_k=0 for k>=2)
    eng_qm1 = FiveParamASEP(F(-1), F(1, 2), F(1, 3), F(1, 5), F(1, 7), F(1), F(0))
    pc.check(eng_qm1.g(0) != 0 and eng_qm1.g(1) == 0, "[Edge-3-q=-1] Confirm g_0 != 0, g_1 == 0")
    verify_tuple(
        pc,
        "Edge-3-q=-1",
        F(-1),
        F(1, 2),
        F(1, 3),
        F(1, 5),
        F(1, 7),
        F(1),
        F(0),
        N_mat=7,
        N_det=6,
        check_words_len=4,
        is_fraction=True,
        expect_gk_nonzero=False,
        expected_326_fail_count=1,  # m=0 fails because bd != 0, g_0 != 0,1, D_1 != 0; m>=1 has D_{m+1}=0
    )

    # Edge 4: ab = 1 => g_0 == 0 while q = 2/3 generic; verify non-uniqueness of LDU!
    q4, a4, b4, c4, d4 = F(2, 3), F(2), F(1, 2), F(1, 3), F(1, 5)
    eng4 = FiveParamASEP(q4, a4, b4, c4, d4, F(1), F(0))
    pc.check(eng4.g(0) == 0, "[Edge-4-ab=1] Confirm g_0 == 0")
    verify_tuple(
        pc,
        "Edge-4-ab=1",
        q4,
        a4,
        b4,
        c4,
        d4,
        F(1),
        F(0),
        N_mat=6,
        N_det=5,
        check_words_len=4,
        is_fraction=True,
        expect_gk_nonzero=False,
        expected_326_fail_count=0,
    )
    # Confirm non-uniqueness of LDU when g_0 == 0: perturb U[1][2] -> U[1][2] + 7, LDU still == B!
    B4 = eng4.build_B(5)
    L4, D4, U4, _, _, _ = eng4.build_L_U_D(5)
    U4_alt = [row[:] for row in U4]
    U4_alt[1][2] = U4_alt[1][2] + F(7)
    DU4_alt = [[D4[i] * U4_alt[i][j] for j in range(5)] for i in range(5)]
    pc.check(
        U4_alt != U4 and mat_mul(L4, DU4_alt, F(0)) == B4,
        "[Edge-4-ab=1] Confirm unit-triangular LDU is NON-unique when g_0 == 0",
    )

    # Edge 5: a = b = c = d = 0 (all four boundary parameters 0, q = 3/5)
    verify_tuple(
        pc,
        "Edge-5-abcd-all-0",
        F(3, 5),
        F(0),
        F(0),
        F(0),
        F(0),
        F(1),
        F(0),
        N_mat=6,
        N_det=5,
        check_words_len=4,
        is_fraction=True,
        expect_gk_nonzero=True,
        expected_326_fail_count=0,
    )

    # Edge 6: Finite fields GF(2), GF(7), GF(13) (positive characteristic + roots of unity!)
    # GF(2): q=1, a=1, b=1, c=0, d=0 (P=0, 1 - P q^m = 1 != 0)
    verify_tuple(
        pc,
        "Edge-6-GF2",
        GF(1, 2),
        GF(1, 2),
        GF(1, 2),
        GF(0, 2),
        GF(0, 2),
        GF(1, 2),
        GF(0, 2),
        N_mat=6,
        N_det=5,
        check_words_len=4,
        is_fraction=False,
        expect_gk_nonzero=False,
        expected_326_fail_count=0,
    )
    # GF(7): q=2 (order 3: powers {1, 2, 4}), P=3 (never 1/q^m), g_0=0 because ab=1
    verify_tuple(
        pc,
        "Edge-7-GF7-ord3",
        GF(2, 7),
        GF(1, 7),
        GF(1, 7),
        GF(1, 7),
        GF(3, 7),
        GF(1, 7),
        GF(0, 7),
        N_mat=6,
        N_det=5,
        check_words_len=4,
        is_fraction=False,
        expect_gk_nonzero=False,
        expected_326_fail_count=0,
    )
    # GF(13): q=3 (order 3: powers {1, 3, 9}), a=2, b=2, c=2, d=1 => P=8 (never 1/q^m),
    # ab=bc=4, ad=cd=2 (never 1/q^k), so g_0 != 0, g_1 != 0, g_2 == 0 purely from q^3 = 1!
    eng13 = FiveParamASEP(
        GF(3, 13), GF(2, 13), GF(2, 13), GF(2, 13), GF(1, 13), GF(1, 13), GF(0, 13)
    )
    pc.check(
        eng13.g(0) != 0 and eng13.g(1) != 0 and eng13.g(2) == 0,
        "[Edge-8-GF13-ord3] Confirm g_0 != 0, g_1 != 0, g_2 == 0 from q^3=1",
    )
    verify_tuple(
        pc,
        "Edge-8-GF13-ord3",
        GF(3, 13),
        GF(2, 13),
        GF(2, 13),
        GF(2, 13),
        GF(1, 13),
        GF(1, 13),
        GF(0, 13),
        N_mat=6,
        N_det=5,
        check_words_len=4,
        is_fraction=False,
        expect_gk_nonzero=False,
        expected_326_fail_count=None,  # checked by formula match
    )


def run_negative_controls(pc: PassCounter) -> None:
    pc.section("Suite 4: Negative-Control Perturbations (Must Fail!)")
    F = Fraction
    q, a, b, c, d = F(2, 3), F(1, 2), F(1, 3), F(1, 5), F(1, 7)
    eng = FiveParamASEP(q, a, b, c, d, F(1), F(0))
    N = 6
    B = eng.build_B(N)

    # Control 1: Perturb d'_1 -> d'_1 + 1/100
    L1, D1, U1, _, _, _ = eng.build_L_U_D(N, perturb_d1=F(1, 100))
    DU1 = [[D1[i] * U1[i][j] for j in range(N)] for i in range(N)]
    sd1, se1 = eng.build_sd_se(N + 2, perturb_d1=F(1, 100))
    c1 = mat_mul(sd1, se1, F(0))
    c2 = mat_mul(se1, sd1, F(0))
    comm1_fail = any(
        c1[i][j] - q * c2[i][j] != ((F(1) - q) if i == j else F(0))
        for i in range(N)
        for j in range(N)
    )
    pc.check(mat_mul(L1, DU1, F(0)) != B and comm1_fail, "NegControl 1: perturb d'_1 breaks LDU and commutator")

    # Control 2: Perturb g_1 -> g_1 + 1/100
    L2, D2, U2, _, _, _ = eng.build_L_U_D(N, perturb_g1=F(1, 100))
    DU2 = [[D2[i] * U2[i][j] for j in range(N)] for i in range(N)]
    sd2, se2 = eng.build_sd_se(N + 2, perturb_g1=F(1, 100))
    c1 = mat_mul(sd2, se2, F(0))
    c2 = mat_mul(se2, sd2, F(0))
    comm2_fail = any(
        c1[i][j] - q * c2[i][j] != ((F(1) - q) if i == j else F(0))
        for i in range(N)
        for j in range(N)
    )
    pc.check(
        mat_mul(L2, DU2, F(0)) != B and comm2_fail and (D2[0] * D2[1] * D2[2] != eng.aw_det_product(2)),
        "NegControl 2: perturb g_1 breaks LDU, commutator, and det B^(2)",
    )

    # Control 3: Flip sign of sd_{k,k-1} (+bd instead of -bd)
    sd3, se3 = eng.build_sd_se(N + 2, flip_sd_sign=True)
    e0 = [F(1) if k == 0 else F(0) for k in range(N + 2)]
    rb3 = [
        mat_vec(sd3, e0, F(0))[k] + eng.bd * mat_vec(se3, e0, F(0))[k] - eng.bp_d * e0[k]
        for k in range(N)
    ]
    pc.check(any(x != 0 for x in rb3), "NegControl 3: flipping sd subdiagonal sign breaks right boundary")

    # Control 4: Flip sign of se_{k,k+1} (+ac instead of -ac)
    sd4, se4 = eng.build_sd_se(N + 2, flip_se_sign=True)
    lb4 = [
        vec_mat(e0, se4, F(0))[k] + eng.ac * vec_mat(e0, sd4, F(0))[k] - eng.ap_c * e0[k]
        for k in range(N)
    ]
    pc.check(any(x != 0 for x in lb4), "NegControl 4: flipping se superdiagonal sign breaks left boundary")

    # Control 5: Perturb single entry B_{2,2} -> B_{2,2} + 1
    B_bad = [row[:] for row in B]
    B_bad[2][2] = B_bad[2][2] + F(1)
    pc.check(
        bareiss_det_fraction([row[:3] for row in B_bad[:3]]) != eng.aw_det_product(2),
        "NegControl 5: perturbing B_{2,2} breaks Bareiss det B^(2)",
    )


def main() -> int:
    t0 = time.perf_counter()
    pc = PassCounter()
    run_symbolic_suite(pc)
    run_rational_and_benchmark_suite(pc)
    run_adversarial_edge_case_suite(pc)
    run_negative_controls(pc)
    dt = time.perf_counter() - t0

    print("\n============================================================")
    print(f"CLEAN-ROOM AUDIT SUMMARY: {pc.passed} PASSED, {pc.failed} FAILED ({dt:.2f}s)")
    print("============================================================")
    if pc.failed > 0:
        for line in pc.log:
            print(" ", line)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
