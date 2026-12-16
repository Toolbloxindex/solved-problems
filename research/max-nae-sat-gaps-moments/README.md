# Mixed MAX NAE-SAT: Basic SDP Integrality Gaps, Higher Gaussian Moment Non-Convexity, and Unconditional Rounding

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25297424`](https://doi.org/10.5281/zenodo.25297424) (Concept DOI: `10.5281/zenodo.25297423`)
- **Canonical Research Page:** [tomdco.com/research/max-nae-sat-gaps-moments](https://www.tomdco.com/research/max-nae-sat-gaps-moments)
- **Domain:** Computer Science (`68 Computer Science / 60 Probability Theory`, `cs.CC` / `cs.DS`)

## Summary

We resolve several open problems on mixed-arity not-all-equal satisfiability (MAX NAE-SAT) and equicorrelated higher Gaussian moment functionals, building on Brakensiek, Huang, Potechin, and Zwick (*SIAM J. Comput.* 53, 2024; `arXiv:2009.10677v2`) and their recent MAX 9-SAT hardness transfer (`ECCC TR26-356`; `arXiv:2611.38240`).

1. **Unconditional Basic SDP integrality gaps and UG-hardness (`< 0.83929` general, `< 0.87177` almost-satisfiable):** Matching the absolute pair correlation of two clause arities cancels the quadratic term in their Gaussian rounding objective, and a self-contained Gaussian isoperimetric concentration lemma ($|T_{\sqrt{r}} f(G)| \preceq_{\mathrm{st}} U_r(|Z|)$) controls the residual polynomial via exact rational Taylor integration. Finite spherical-net transfer proves $V/B < 83929/100000$ for general weighted signed MAX NAE-$\{2,14\}$-SAT (slashing $0.87386$ and the Nov 2026 MAX 9-SAT transfer $0.8734$ by more than $0.034$, ruling out $0.84$ under UGC) and $V/B < 87177/100000$ with $B \to 1$ for almost-satisfiable signed MAX NAE-$\{3,6\}$-SAT (slashing $3(\sqrt{21}-4)/2 \approx 0.8738635$ by more than $0.00209$).
2. **Disproof of higher Gaussian moment convexity for every even $p = 2\ell \ge 4$:** Via the backward heat equation $F_p''(t) = \binom{p}{2}\mathbb{E}[H_p(g, g_y, g_{yy})]$, we disprove the convexity question in Section 6 of Brakensiek et al. for every even exponent $p \ge 4$, even for one-dimensional odd nondecreasing (and strictly increasing) bounded functions, certifying an explicit interior witness with $F_4''(1 - 2^{-8192}) < 0$.
3. **Unconditional `0.86303`-approximation for almost-satisfiable MAX NAE-$\{3,5\}$-SAT and partial `0.774` deletion bound:** Using outward Gaussian rotation ($\beta = 704/1000$), crossing-pair elimination, conditional four-Gaussian correlation interpolation, derivative pruning, and an exact integer branch-and-bound certificate over `307,419` boxes, we prove an unconditional randomized polynomial-time expected `0.86303`-approximation for almost-satisfiable MAX NAE-$\{3,5\}$-SAT ($V \ge 1 - 10^{-6}$, ideal bound $86305/100000$), alongside a partial unconditional `0.774` deletion guarantee for unrestricted MAX NAE-SAT.

## Contents

- `paper.pdf`: Typeset standalone preprint (11 pages, `amsart`, SHA-256 `6ce834618abe60973b0e6a82d5b61bcdca9943d000cee39ff7ca2b8fb7837343`).
- `paper.tex`: Complete LaTeX source.
- `verify_max_nae_sat.py`: Standalone exact integer/rational Python verifier (482 lines, stdlib `fractions`/`itertools`/`math` only; 0 floats, 0 true-divisions, 0 asserts; SHA-256 `1bf425039450fb74a21d740d93fdce4296e126020b337e024e4dded3a2d30391`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
