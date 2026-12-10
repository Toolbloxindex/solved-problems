# Exact Computational Verification Report

**Script:** `verify/verify_matsui_asep.py`
**Dependencies:** Python 3 standard library only (`fractions.Fraction`, `math`).
**Arithmetic:** 100% exact rational arithmetic over $\mathbb{Q}$ (`fractions.Fraction`) for all algebraic and positivity assertions (zero floating-point approximations).
**Run Command:** `python3 verify/verify_matsui_asep.py`
**Exit Status:** `0` (`47,147 / 47,147` exact checks passed, `0` failures).

## Certified Verification Suite Summary

| Suite | Target Results | Certified Scope over Exact $\mathbb{Q}$ | Exact Checks |
|---|---|---|---|
| `[PASS 1]` | Prop. 2.2, Jones-Wenzl $Y^{(\ell)}$, $U_q(\mathfrak{sl}_2)$ | Diamond equals nested arches on all $2^{2r}$ states ($r = 1..4$), $Y^{(\ell)}$ idempotence and annihilation ($\ell = 1..4$), exact $U_q(\mathfrak{sl}_2)$ commutation $[e_i^{(\ell;r)}, \Delta(X)] = 0$ | `1,492/1,492` |
| `[PASS 2]` | Prop. 2.3, Rem. 2.5 | Closed-form matrix elements vs. full $2^{2\ell}$-space ($\ell = 1..3$), Matsui Eqs. (24)-(36) and (116)-(118), and Proposition 1 zero column sums ($\ell = 1..6$) | `5,066/5,066` |
| `[PASS 3]` | Cor. 2.4 | Exact $q \leftrightarrow q^{-1}$ site-swap symmetry across $\ell = 1..6$ and five distinct $q$ values | `13,160/13,160` |
| `[PASS 4]` | Theorem 1 | Exact boundary rate formula ($\ell = 2..6$) and `90` explicit geometric counterexamples disproving Conjecture 1 ($\ell = 2..6$, six $q \in (0, 1)$) | `1,680/1,680` |
| `[PASS 5]` | Lemma 5.1 | Exact triangular $q$-binomial inversion and closed-form $L_{s, i}(c^{(m)})$ across $\ell = 1..8$ and five $q$ values | `3,750/3,750` |
| `[PASS 6]` | Theorem 2, Lem. 4.2, Lem. 4.3 | Hecke braid relation $T_1 T_2 T_1 = T_2 T_1 T_2$, Single-Path Braid Action Lemma, upper-triangular basis, and full-space Exact Braid-Fusion Identity ($q \in \{1/2, 2/3, 3/4, 1, 3/2\}$, $\ell = 1..4$) | `1,464/1,464` |
| `[PASS 7]` | Theorem 3, Cor. 5.2 | Simplicial cone extreme-ray nonnegativity, strict interior positivity, facet sharpness ($q < 1$, $q = 1$, $q > 1$, $\ell = 1..6$), and $q = 1$ hypergeometric block-swap formula ($\ell = 1..5$) | `16,816/16,816` |
| `[PASS 8]` | Theorem 4, Cor. 6.2 | Exact $q \to 0^+$ valuation formula ($\ell = 1..6$), $O(q^2)$ TASEP limits ($q = 10^{-3}, 10^{-4}, 10^3$; max error `8.57e-07` at $q=10^{-3}$, `8.57e-09` at $q=10^{-4}$, ratio `100.00`), batch-hopping extreme rays, and independent controllability refutation | `3,719/3,719` |
| **Total** | **All Theorems & Corollaries** | **Complete exact-rational audit** | **`47,147/47,147`** |

## Exact Raw Console Output

```text
=== EXACT RATIONAL VERIFICATION: MATSUI (J. STAT. PHYS. 2015) CONJECTURES 1 & 2 ===
[PASS 1] Diamond==nested arches, Jones-Wenzl Y^(l), and U_q(sl_2) commutation: 1492/1492
[PASS 2] Closed-form formula vs fullspace, Eqs. (24)-(36)/(116)-(118), & Prop. 1 column sums: 5066/5066
[PASS 3] Exact q <-> q^(-1) site-swap symmetry across l=1..6: 13160/13160
[PASS 4] Exact boundary formula & Conjecture 1 disproof (90 counterexamples): 1680/1680
[PASS 5] Exact triangular q-binomial inversion & closed-form L_{s,i}(c^(m)) (l=1..8): 3750/3750
[PASS 6] Hecke braid relations, Single-Path Lemma, & Exact Braid-Fusion Identity: 1464/1464
[PASS 7] Simplicial cone (q<1, q=1, q>1), strict interior, facet sharpness, & q=1 hypergeometric: 16816/16816
[PASS 8] Conjecture 2 exact valuation, TASEP limits (q->0 & q->inf), batch rays, & controllability refutation: 3719/3719 (max_err@1e-3=8.57e-07, @1e-4=8.57e-09, ratio=100.00)
ALL VERIFICATION SUITES PASSED 100% (47147/47147 exact checks, 0 failures).
```

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex`: clean compilation, `19` pages (`734,765` bytes, SHA-256 `6c4dd5145f8160313ee5d0d2e2d9900e0633657a5812436ef5abaedf0ec26e87`), `0` Overfull `\hbox`, `0` undefined references or citations, `0` uncited bibliography entries, `0` warnings in `paper.log`.
- Pre-submission LaTeX typesetting, style, and citation hygiene check on `paper.tex`: passed with `0` errors and `0` warnings.
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
