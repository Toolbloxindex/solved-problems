# Exact Computational Verification Report

**Scripts:** `verify/verify_ahmed_shiu.py` and `verify/2026-12-10-verify-ahmed-shiu-audit.py`
**Dependencies:** `verify_ahmed_shiu.py` uses Python 3 standard library only (`fractions.Fraction`); `2026-12-10-verify-ahmed-shiu-audit.py` uses SymPy exact symbolic algebra over $\mathbb{Z}/\mathbb{Q}$.
**Arithmetic:** 100% exact rational arithmetic over $\mathbb{Q}$ and exact symbolic multivariate polynomial arithmetic (exact `DomainMatrix` determinants, factorizations, and Groebner saturation; zero floating-point operations).
**Exit Status:** `0` (`1,158` exact rational checks passed in `verify_ahmed_shiu.py` plus all 7 symbolic & Groebner saturation audit suites passed with `0` failures).

## Certified Verification Suite Summary

| Suite | Script | Certified Scope | Status |
|---|---|---|---|
| `Test 1` | `verify/verify_ahmed_shiu.py` | Direct ODE Lemma 3.10 checks (`6/6`) and published primary-source controls (Ex. 4.2: `3/3`, Ex. 4.4: `3/3`, Thm 4.5: `40/40`) | `PASS` |
| `Test 2` | `verify/verify_ahmed_shiu.py` | Complete disproof for $\mathrm{Leak} = \{p\}$ ($n = 3..6$): `(3, 2)` global inverse (`4/4`), `(3, 3)` square det (`5/5`), global signed minor (`14/14`, including 4 square $p = n$), and $H_{a,p}$ Vandermonde core + full minor + full rank (`34/34`) | `PASS` |
| `Test 3` | `verify/verify_ahmed_shiu.py` | Leak-interlacing classification lemma (`632/632` subsets) and positive-regime nullvectors (`142` 3-column + `30` 4-column = `172` total, plus `172/172` boundary $k_{a+1,a} = 0$ checks) | `PASS` |
| `Test 4` | `verify/verify_ahmed_shiu.py` | Boundary hyperplane $H_{p,\ell}$ ($a = p \notin \mathrm{Leak}$, $\ell < p$, $n = 3..6$): 2-leak 4-column nullvectors (`35/35`), 1-leak global signed minor (`34/34`), and 1-leak positive-integer full-rank witnesses (`34/34`) | `PASS` |
| `Suites 1-7` | `verify/2026-12-10-verify-ahmed-shiu-audit.py` | Clean-room symbolic audit over $\mathbb{Z}[\theta]$: exact signed minors ($n = 3, 4, 5$), irreducibility of $P_m$ ($m = 2..5$) and $Q_{n,\ell}$ ($n = 3..6$) with smooth positive real points, symbolic 3-col/4-col/boundary nullvectors, Theorem 1.3 checks, Groebner saturation certifying $\mathcal{S}_{\mathcal{M}}(4, 3, \{3\}) = \{k_{14} k_{21} k_{32} (k_{21} - k_{32}) = 0\}$, and adversarial mutation controls | `PASS` |

## Exact Raw Console Output (`verify/verify_ahmed_shiu.py`)

```text
[PASS] Test 1: Direct ODE Lemma 3.10 checks (6/6) + published controls (Ex 4.2: 3/3, Ex 4.4: 3/3, Thm 4.5: 40/40)
[PASS] Test 2: Complete disproof for Leak={p} (n=3..6): (3,2) global inverse 4/4, (3,3) square det 5/5, global signed minor 14/14 (incl. 4 square p=n), H_{a,p} Vandermonde core + full minor + full rank 34/34
[PASS] Test 3: Classification lemma (632/632 subsets) + positive theorem nullvectors (142 3-column + 30 4-column = 172 total, plus 172/172 boundary k_{a+1,a}=0 checks)
[PASS] Test 4: Boundary hyperplane H_{p,l} (a=p not in Leak, l<p, n=3..6): 2-leak 4-column nullvectors 35/35, 1-leak global signed minor 34/34, 1-leak positive-integer full-rank witnesses 34/34

ALL 4 CLEAN-ROOM VERIFICATION SUITES PASSED OVER EXACT RATIONAL ARITHMETIC (EXIT 0).
```

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex`: clean compilation, `18` pages (`788,315` bytes, SHA-256 `724b74dba2c814802f165fefe3cdf7b08d7473f43eaefc8820277fef0072d5dc`), `0` Overfull `\hbox`, `0` undefined references or citations, `0` warnings in `paper.log`.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
