# Exact Computational Verification Report

**Scripts:** `verify/verify_brak_moore.py` and `verify/2026-12-10-verify-brak-moore-audit.py`
**Dependencies:** Python 3 standard library only (`fractions.Fraction`, `math`, `collections`).
**Arithmetic:** 100% exact multivariate Laurent polynomial arithmetic over $\mathbb{Z}[q^{\pm 1}, a, b, c, d, X]$, exact rational arithmetic over $\mathbb{Q}$, and exact finite-field $\mathbb{F}_p$ arithmetic (zero floating-point operations).
**Exit Status:** `0` (`477 / 477` clean-room audit checks passed, `0` failures; full symbolic & rational suite passed 100%).

## Certified Verification Suite Summary

| Suite | Script | Certified Scope | Status |
|---|---|---|---|
| `CHECK 1` | `verify/verify_brak_moore.py` | Exact symbolic ring $\mathbb{Z}[q, q^{-1}, a, b, c, d, X]$ certificates for all 5 commutator diagonals (`+2, +1, 0, -1, -2`), `k = 0` boundary vanishing, right/left boundary equations, and Askey-Wilson compatibility | `PASS` |
| `CHECK 2` | `verify/verify_brak_moore.py` | Exact rational $\mathbf{B} = \mathbf{L}\mathbf{D}\mathbf{U}$ ($10 \times 10$), two-sided inverses, Bareiss fraction-free $\det \mathbf{B}^{(0..7)}$ vs. Theorem 4 Askey-Wilson $q$-Pochhammer product, and Theorems 5-9 across 5 generic 5-parameter tuples (including physical ASEP rates) plus the 3-parameter limit ($c = d = 0$) | `PASS` |
| `CHECK 3` | `verify/verify_brak_moore.py` | Corrected Eq. (3.26) recursion (`540/540` pairs with exact `0` residual) and exact printed discrepancy $-bd q^m (1 - g_m) D_{m+1} \ne 0$ (`40/40` generic instances) | `PASS` |
| `Suites 1-4` | `verify/2026-12-10-verify-brak-moore-audit.py` | Clean-room independent audit across symbolic ring certificates, independent rational tuples & paper benchmarks, adversarial edge cases (poles, roots of unity, $g_k = 0$, $\mathbb{F}_p$), and negative-control perturbations | `477/477 PASS` |

## Exact Raw Console Output (`verify/verify_brak_moore.py`)

```text
=== CHECK 1: Exact Symbolic Ring Z[q, q^{-1}, a, b, c, d, X] ===
  Polynomial sizes: |Nd|=16, |Ne|=16, |Ng|=54, |M_diag0|=168
  PASS: Structural hand-proof identities (I), (II), (I'), (II'), #1, #2, #3, linear-in-u Nd == 0.
  PASS: Diag +2, Diag +1, Diag 0 (exact & mod f_0^2), Diag -1, Diag -2 == 0 identically.
  PASS: Automatic g_{-1}(q^{-1}) == 0 and explicit k=0 Diag 0 == 0 identically.
  PASS: Right boundary (rows 0, 1, >=2) & Left boundary (cols 0, 1, >=2) == 0 identically.
  PASS: Askey-Wilson recurrence compatibility d'_k + e'_k == B_k and (1-ac q^k)(1-bd q^k) g_k == A_k C_{k+1}.
=== CHECK 2: Exact Rational B = LDU (10x10), Inverses, Bareiss det B^(0..7), & Thms 5-9 ===
  PASS: All 5 generic 5-parameter tuples + 3-parameter control (c=d=0) certified.
=== CHECK 3: Eq. (3.26) Printed Typo (g_m) Summary ===
  PASS: Corrected Eq. (3.26) verified (540/540 pairs); printed typo confirmed (40/40 instances).
ALL CHECKS PASSED 100% (exit code 0): Brak and Moore Conjecture 1 and all 10 dependent results (Corollaries 1-3, Theorems 3-9) certified unconditionally.
```

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex`: clean compilation, `18` pages (`740,566` bytes, SHA-256 `cd30f72987d65274ecc9f81fbea103d74e21445fa2093b869b0005a13741223f`), `0` Overfull `\hbox`, `0` undefined references or citations, `0` warnings in `paper.log`.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
