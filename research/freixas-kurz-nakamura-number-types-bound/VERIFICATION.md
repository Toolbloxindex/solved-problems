# Exact Computational Verification Report

**Script:** `verify/verify_freixas_kurz_nakamura.py`
**Dependencies:** Python 3 standard library only (`itertools`, `math`, `random`, `typing`).
**Arithmetic:** 100% exact integer arithmetic (zero floating-point approximations in any algebraic or combinatorial assertion).
**Run Command:** `python3 verify/verify_freixas_kurz_nakamura.py`
**Exit Status:** `0` (all five verification suites pass 100%, 0 failures).

## Certified Verification Suite Summary

| Suite | Target Results | Certified Scope and Exact Pass Counts | Result |
|---|---|---|---|
| `[PASS 1]` | Controls, Prop. 4.3, Lem. 2.3 | Freixas-Kurz Proposition 6(a)-(d) published controls (`19/19`, $n = 4..8$); exhaustive census of all $1 + 8 + 113 = 122$ vetoer-free simple games for $n = 2, 3, 4$ confirming `0` complete games with $n = t \le 4$, exactly `12` non-complete games at $n = t = 4$ (all with $\nu = 2$), and Lemma 8 / Lemma 2.3 verified `122/122` | `141/141` |
| `[PASS 2]` | Lemma 2.1 (Bin-Packing Equivalence) | Direct Definition 1 Nakamura number $\nu(N, \mathcal{W})$ compared against exact branch-and-bound bin packing $\operatorname{BP}(w; \Delta)$ on `250` random vetoer-free weighted voting games ($n = 4..9$) | `250/250` |
| `[PASS 3]` | Theorem 1.1(b), Props. 3.3-3.4 | Explicit binary-weight family $W(n, t)$ certified across all $t = 5..40$ (3 values of $n \ge t$ each, including $n = t$): `108/108` instances verified vetoer-free, null-player-free, with all $\binom{t}{2}$ explicit separation witnesses, plus independent exact type count (`40/40`), exact bin packing (`38/38`), direct Definition 1 Nakamura number (`14/14`), and headline examples $W(5,5)$, $W(6,6)$, $W(7,7)$ | `108/108` |
| `[PASS 4]` | Theorem 1.1(a), Lems. 4.1-4.2 | Exhaustive enumeration of all ordered complete simple games with $\nu \ge n - 2$ for $n = 7, 8, 9, 10$ (`545/545`, confirming exact maximum $t = 6$); `2,000/2,000` random weighted voting games ($n = 4..12$); `1,000/1,000` random complete simple games (including non-weighted games, $n = 4..10$) verifying $t \le 2^r + r$ and Lemmas 4.1-4.2 | `3,545/3,545` |
| `[PASS 5]` | Theorems 1.2 & 1.3 | Exact Dedekind counts $D(r) - 1 + r = (3, 7, 22, 171)$ for $r = 1..4$ (`4/4`); explicit Dedekind family $G_{\mathcal{S}}(n, t, r)$ certified across `41/41` instances ($r = 2, 3$; `16/16` direct Definition 1 checks, strict separation at $t = 7$); `1,000/1,000` targeted random simple games with $\nu \ge n - 2$ confirming $t \le 7$; `1,000/1,000` general random simple games verifying Theorem 1.3(a) | `2,045/2,045` |

## Exact Raw Console Output

```text
=== EXACT VERIFICATION SUITE: FREIXAS & KURZ (SCW 2019, arXiv:1711.06611v3) ===
[PASS 1] Published controls (19/19) & exhaustive n=2..4 census (1+8+113=122 vetoer-free simple games; 0 complete games with n=t<=4; Lemma 8 verified 122/122).
[PASS 2] Lemma 2.1 (nu(N, W) == BP(w; Delta)) verified directly against Definition 1: 250/250.
[PASS 3] Theorem 1.1B family W(n, t) certified across t=5..40 (including n=t): 108/108 instances PASS (full type-count=40, exact BP=38, direct Def. 1=14; all vetoer-free & null-player-free).
[PASS 4] Theorem 1.1A (t <= 2^r + r for ALL complete simple games): exhaustive n=7..10 nu>=n-2 (545/545, max t=6 exact), random WVG (2000/2000), random complete simple games + Lemmas 4.1-4.2 (1000/1000).
[PASS 5] Theorems 1.2 & 1.3 (General Simple Games): Dedekind counts D(1..4)-1+r = (3,7,22,171), G_S(n,t,r) verified 41/41 (direct Def. 1=16; t=7 strict separation), nu>=n-2 random games t<=7 (1000/1000), general simple games Theorem 1.3(a) (1000/1000).
ALL VERIFICATION CHECKS PASSED 100%.
```

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex` (three passes): clean compilation, `17` pages (`691,733` bytes, SHA-256 `e9ce8638b7bbd2eff736d36f0faf914912f79d4a04ba343d57c1761017654e22`), `0` Overfull `\hbox`, `0` undefined references or citations, `0` uncited bibliography entries, `0` warnings in `paper.log`.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
