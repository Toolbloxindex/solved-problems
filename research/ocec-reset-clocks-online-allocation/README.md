# Bernoulli Reset Clocks and History-Dependent Machine Prices for Online Resource Allocation

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25300780`](https://doi.org/10.5281/zenodo.25300780) (Concept DOI: `10.5281/zenodo.25300779`)
- **Canonical Research Page:** [tomdco.com/research/ocec-reset-clocks-online-allocation](https://www.tomdco.com/research/ocec-reset-clocks-online-allocation)
- **Domain:** Computer Science (`68W27 Online algorithms`, `cs.DS`)

## Summary

Simultaneously improves all three November 8, 2026 Online Correlated Exponential Clocks (OCEC) competitive guarantees of Huang, Patton, Yang, and Zhao (`arXiv:2611.11133v1`) against an oblivious adversary within a self-contained, exact-arithmetic framework:

1. **Unrelated-machine online squared-load balancing (`<= 457/100 = 4.57`):** Lowers the `4.69` guarantee (and prior `4.9843` / `5` bounds) by `0.12` relative to the offline integral optimum and convex relaxation, via an exact two-interval covariance separation ($-\operatorname{Cov}(X_I, X_J) = \int_I \int_J A_x(u - \inf I) H_y(w - u)\,dw\,du$), three job-to-price correlation thresholds ($X \in \{0.06, 0.12, 0.18\}$), exponentially discounted history machine pricing ($\ell = u \alpha + \int_0^\infty K(s) f(s)\,ds$), and an explicit switching-mass discontinuity certificate proved from $-K' \ge (7/2) K \implies C \ge 5 R$.
2. **General-bid AdWords (`>= 13291/25000 = 0.53164`):** Improves `0.530` (and `0.504`) relative to the standard LP without small-bid assumptions, via a new request-level Bernoulli reset clock generator ($v = (1 - x)^5$) proved negatively associated from a self-contained Reimer/BKR disjoint-occurrence proof, a cumulative surviving-state invariant $P_{\nu_0}(z) \le z^{7/10}\nu_0(1)$, a degree-$8$ Bernstein knot potential across 11 load knots, and a discrete dual integration certificate verified over 46 cubic mass panels.
3. **Display Ads / edge-weighted online bipartite matching with free disposal (`>= 55630187/10^8 = 0.55630187`):** Refines `0.5562978...` (and concurrent `0.556195`) via the Bernoulli reset clock tuned at rate $\lambda = 114/25$ (respecting the OCEC structural ceiling `< 0.578438` of Zenodo `25277037`), while an $O(x^2)$ coupling shows that replacing first age by largest age or total age at fixed Poisson rate leaves the first-order fresh-comparison kernel unchanged.

## Contents

- `paper.pdf`: Typeset standalone preprint (11 pages, `amsart`, SHA-256 `1045a2d95abf9e1ec39bcfbe3ae76c91563d95dbcee36b1ee20217aa5a7e4a33`).
- `paper.tex`: Complete LaTeX source.
- `verify_ocec_bounds.py`: Standalone exact integer/rational Python verifier (558 lines, stdlib only; 0 floats, 0 raw-integer true divisions, 0 asserts; SHA-256 `ae146bb9ea71be46d391aba87bf3c4bdb18e3049928eb84bc7c7186a3b8e6a86`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
