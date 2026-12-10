# Exact Computational Verification Report

**Scripts:** `verify/verify_readdy_moduli.py` and `verify/2026-12-10-verify-readdy-moduli-audit.py`
**Dependencies:** Python 3 standard library only (`fractions.Fraction`, `math`).
**Arithmetic:** 100% exact rational arithmetic over $\mathbb{Q}$ for Keel recursions, exponential polynomials, PDE/implicit-curve series, Lagrange inversion, overdetermined RREF polynomial interpolation, and pole-line non-vanishing (zero floating-point operations).
**Exit Status:** `0` (all 4 suites in `verify_readdy_moduli.py` and all 8 independent suites A-H in `2026-12-10-verify-readdy-moduli-audit.py` passed with `0` errors).

## Certified Verification Suite Summary

| Suite | Script | Certified Scope | Status |
|---|---|---|---|
| `Suite 1` | `verify/verify_readdy_moduli.py` | Published controls: Readdy Table 1 (`28/28` $\alpha_{i,j}$, $\sigma_0..\sigma_6 = [1, 2, 7, 34, 213, 1630, 14747]$), Table 2 (`32/32` monomials in $f_0..f_3$), Taylor cross-check (`28/28`), and $[e^{0x}] g_j = 0$ ($j = 1..9$) | `PASS` |
| `Suite 2` | `verify/verify_readdy_moduli.py` | Quasilinear PDE ($u^0..u^9$, `10/10`), implicit curve (`110/110` monomials), $u \to 1$ Lambert $W$ limit (`11/11` terms), and Lagrange inversion vs. ODE across `54/54` blocks for $f_1..f_9$ (`55/55` including $f_0$) | `PASS` |
| `Suite 3` | `verify/verify_readdy_moduli.py` | Positive Replacement Theorem: $Q_0/R_0$ (`55` pts), $Q_1/R_1$ (`45` pts), $R_2$ (`45` pts) & $Q_2$ (`28` pts), exact deg-9 $R_3$ (`100/100` pts, `45` overdetermined RREF checks), exact deg-12 $R_4$ (`30/30` pts), and degree/top-part/divisibility identities ($k = 0..4$) | `PASS` |
| `Suite 4` | `verify/verify_readdy_moduli.py` | Disproof of Conjecture 4.1: $Q_2(s, 2)$ ($s = 2..20$, `19/19`), $Q_3(s, 3)$ ($s = 3..14$, `12/12`), all `10/10` irreducible pole lines for $k = 2, 3, 4$, and explicit prime-pole witnesses | `PASS` |
| `Suites A-H` | `verify/2026-12-10-verify-readdy-moduli-audit.py` | Independent clean-room audit across Keel recursion (`13x13`), ODE $g_0..g_{10}$ (`88` Taylor checks), PDE & implicit curve (`143` coeffs) + Manin Eq. (0.7), Lagrange inversion (`66` blocks), symbolic $R_k$ ($k = 0..5$, `302` ODE cross-checks), every printed formula & table cell, all `16/16` pole lines ($k = 2..5$), and `23`-prime negative controls | `8/8 PASS` |

## Exact Raw Console Output (`verify/verify_readdy_moduli.py`)

```text
[PASS] Suite 1 (Published Controls): Table 1 (28/28 alpha_{i,j}, sigma_0..6 = [1, 2, 7, 34, 213, 1630, 14747]), Table 2 (32/32 monomials in f_0..f_3), Taylor cross-check (28/28), and [e^0]g_j=0 (j=1..9) matched over Q.
[PASS] Suite 2 (PDE + Implicit Curve + Lagrange Inversion): PDE verified u^0..u^9 (10/10), implicit curve verified (110/110 monomials), u->1 Lambert W limit verified (11/11 terms), and Lagrange inversion matched ODE across 54/54 blocks for f_1..f_9 (55/55 including f_0).
[PASS] Suite 3 (Positive Replacement Theorem): Q_0/R_0 (55 pts), Q_1/R_1 (45 pts), R_2 (45 pts) & Q_2 (28 pts), exact deg-9 R_3 (100/100 pts, 45 overdetermined RREF checks), exact deg-12 R_4 (30/30 pts), and all degree/top-part/divisibility identities (k=0..4).
[PASS] Suite 4 (Disproof of Conjecture 4.1): Q_2(s, 2) verified s=2..20 (19/19), Q_3(s, 3) verified s=3..14 (12/12), and all 10/10 irreducible pole lines certified for k=2,3,4.
       Prime-pole witnesses Q_2(s, 2): {6: '2758/15', 8: '5941/21', 14: '27866/39', 18: '18932/17', 20: '25585/19'}
       Prime-pole witnesses Q_3(s, 3): {7: '74321/15', 9: '824779/105', 13: '187622/11'}

ALL 4 CLEAN-ROOM VERIFICATION SUITES PASSED (0 ERRORS).
```

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex`: clean compilation, `16` pages (`643,640` bytes, SHA-256 `cd08d5e4236d252771773e7e0ceb80a3a641d9b8bcf52a46726f7614ca10933f`), `0` Overfull `\hbox`, `0` undefined references or citations, `0` warnings in `paper.log`.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
