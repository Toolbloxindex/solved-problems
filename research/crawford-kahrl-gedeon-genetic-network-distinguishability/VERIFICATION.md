# Exact Computational Verification Report

**Script:** `verify/verify_gedeon_distinguishability.py`
**Dependencies:** Python 3 standard library only (`fractions`, `itertools`, `math`, `random`).
**Arithmetic:** 100% exact rational (`fractions.Fraction`) and exact integer combinatorics for every theorem, census, witness, threshold, and finite-$n$ certificate.
**Run Command:** `python3 verify/verify_gedeon_distinguishability.py`
**Exit Status:** `0` (all assertions pass 100%).

## Certified Verification Suite Summary

| Check | Description | Certified Result |
|---|---|---|
| `[PASS 1a]` | Primary source Figure 1 control (`arXiv:2107.12352v1`) | Directed looped 3-vertex graph and $D_2(G)$ reproduced verbatim ($\mathtt{D}(G) = \mathtt{D}(D_2(G)) = 2$, $2$ and $2'$ indistinguishable) |
| `[PASS 1b]` | Exact rational small-order censuses ($n = 2, 3, 4$, $q = 2$) | All 8 ensembles enumerated completely: Corollary 4.12 (`7,611/7,611`), fixed-probability Lemma B.1 (`7,611/7,611`), exact failure count $2^{M+1} - 1$, and exact unlabeled ratios $|\widetilde{\mathcal{U}}_n|/|\widetilde{\mathcal{G}}_n|$ |
| `[PASS 2a]` | Minimal variable-$p_G$ counterexamples (Theorem 1(a)) | 4-vertex paw graph (both undirected and directed): $215/128 \to 209/125$ (drop $-123/16000 = -0.0076875$); 3-vertex undirected looped witness: $7/4 \to 1093/625$ (drop $-3/2500$) |
| `[PASS 2b]` | Balanced-probability witness $K_6 \sqcup K_{1,45} \sqcup 30 K_2$ (Theorem 1(b)) | Exact sum over all $2^{15} = 32{,}768$ binary relabelings of $K_6$: $\langle \mathtt{D}(G) \rangle \ge 84{,}115 / 16{,}384 \approx 5.133972 > 2{,}636{,}516 / 531{,}441 \approx 4.961070 \ge \langle \mathtt{D}(D_h(G)) \rangle$ (a strict change of at most $-1{,}505{,}481{,}571 / 8{,}707{,}129{,}344 \approx -0.172902$, i.e., a drop of at least $0.172902$) |
| `[PASS 2c]` | Closed-form bipartite collapse family $G_{2^r, r} = K_{2^r, r} \sqcup K_{1, r 2^r}$ (Theorem 1(c)) | Closed-form $\mathbb{E}_p[D_A]$ matched identically against brute-force enumeration on $K_{4,3}$ and $K_{3,4}$ (undirected and directed); strict exact-rational collapse certified for $r \in \{6, 7, 8, 9, 10, 12\}$ (drops $-0.974$, $-27.111$, $-157.031$, $-753.985$ at $r = 6, 8, 10, 12$) |
| `[PASS 3]` | Edge-disjointness, duplication inclusions, and alteration bound (Lemmas 2 and 3) | Pairwise edge-disjointness (`12,312/12,312` vertex pairs) and common-neighbor inclusions (`12,312/12,312`) across all 4 models on $n = 18$ over all $18$ vertices $d$; deterministic alteration inequality $\mathtt{D}(H) \ge |V_H| - |F(H)|$ (`400/400`) across all 4 models |
| `[PASS 4]` | Exact rational thresholds and Burnside orbit deficits (Lemmas 1, 5, 6, 8; Remark 1; Prop. 2) | $\Delta_d^{\max}/M \le 2/(n-1)$ across $n = 2..500$ (`1,996/1,996`); $\gamma(D_d(G)) \le 29/49 < 3/5$ (`42/42`); $\binom{n+1}{2}(3/5)^{c_0(n, q)} < 1$ for $n = 74..300$, $q \in \{2, 3, 4, 5, 10\}$ (`1,135/1,135`) with Lemma 6 step ratio $(83/74)^2(3/5)^2 = 62{,}001/136{,}900 < 1$ and Remark 1 naive threshold certified exact at $n \ge 128$; exhaustive Burnside deficit $M - c(\pi) \ge s(n-2)/4$ across all non-identity $\pi \in S_n$ ($n = 2..7$) and all 4 models (`23,624/23,624`) |
| `[PASS 5]` | Direct random finite-$n$ pointwise certification (Proposition 1) | `160/160` uniformly sampled random $n = 60$, $q = 2$ graphs (`40` per model) certified over exact rationals to obey $\langle \mathtt{D}(D_d(G)) \rangle > 60 \ge \langle \mathtt{D}(G) \rangle$ for all `9,600/9,600` vertex duplications |

## Small-Order Census Details ($q = 2$)

- $n = 2$, undirected loopless ($M = 1$): $|\mathcal{U}_2|/|\mathcal{G}_2| = 0/3$, fail $= 3$, $|\widetilde{\mathcal{U}}_2|/|\widetilde{\mathcal{G}}_2| = 0/3$
- $n = 2$, undirected looped ($M = 3$): $|\mathcal{U}_2|/|\mathcal{G}_2| = 12/27$, fail $= 15$, $|\widetilde{\mathcal{U}}_2|/|\widetilde{\mathcal{G}}_2| = 7/18$
- $n = 2$, directed loopless ($M = 2$): $|\mathcal{U}_2|/|\mathcal{G}_2| = 2/9$, fail $= 7$, $|\widetilde{\mathcal{U}}_2|/|\widetilde{\mathcal{G}}_2| = 1/6$
- $n = 2$, directed looped ($M = 4$): $|\mathcal{U}_2|/|\mathcal{G}_2| = 50/81$, fail $= 31$, $|\widetilde{\mathcal{U}}_2|/|\widetilde{\mathcal{G}}_2| = 26/45$
- $n = 3$, undirected loopless ($M = 3$): $|\mathcal{U}_3|/|\mathcal{G}_3| = 12/27$, fail $= 15$, $|\widetilde{\mathcal{U}}_3|/|\widetilde{\mathcal{G}}_3| = 3/10$
- $n = 3$, undirected looped ($M = 6$): $|\mathcal{U}_3|/|\mathcal{G}_3| = 602/729$, fail $= 127$, $36$ graphs with a single-vertex drop, $|\widetilde{\mathcal{U}}_3|/|\widetilde{\mathcal{G}}_3| = 126/165$
- $n = 3$, directed loopless ($M = 6$): $|\mathcal{U}_3|/|\mathcal{G}_3| = 602/729$, fail $= 127$, $|\widetilde{\mathcal{U}}_3|/|\widetilde{\mathcal{G}}_3| = 107/138$
- $n = 4$, undirected loopless ($M = 6$): $|\mathcal{U}_4|/|\mathcal{G}_4| = 602/729$, fail $= 127$, $72$ graphs with a single-vertex drop, $|\widetilde{\mathcal{U}}_4|/|\widetilde{\mathcal{G}}_4| = 45/66$

## Manuscript Hygiene Verification (v2.0)

- `pdflatex paper.tex` (three passes): clean compilation, `17` pages (`711,764` bytes, SHA-256 `da28efb10dc1ccc14efee3a01d91187584ebfa665fcb76d06f530bf9a666ba26`), `0` Overfull `\hbox`, `0` Underfull `\hbox`, `0` undefined references/citations, `0` warnings in `paper.log`.
- Automated LaTeX typesetting, style, and citation hygiene check on `paper.tex`: `PASS` (`0` errors, `0` warnings).
- Unicode em-dash (`U+2014`) audit across all release files: `0` occurrences.
- End-to-end Lean 4.33.1 verification report: see [`verify/lean4/VERIFICATION.md`](verify/lean4/VERIFICATION.md) and [`verify/lean4/STATEMENT_CHECK.md`](verify/lean4/STATEMENT_CHECK.md).
