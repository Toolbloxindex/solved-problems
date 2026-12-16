# Improved Deterministic Approximation Algorithms for Unsplittable, Arc, and Multi-Depot Capacitated Vehicle Routing

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25305021`](https://doi.org/10.5281/zenodo.25305021) (Concept DOI: `10.5281/zenodo.25305020`)
- **Canonical Research Page:** [tomdco.com/research/cvrp-carp-mdcvrp-bounds](https://www.tomdco.com/research/cvrp-carp-mdcvrp-bounds)
- **Domain:** Computer Science (`68W25 Approximation algorithms`, `cs.DS`)

## Summary

Establishes three unconditional deterministic polynomial-time approximation improvements for general-metric capacitated routing problems with nonnegative rational distances and demands:

1. **Single-depot Unsplittable CVRP and general-demand undirected CARP (`5/2 - 10^{-19}`):** First deterministic polynomial-time constant-factor approximation strictly below `5/2`, breaking Wang (`arXiv:2610.28501v2`, Nov 2026, `5/2`). Combines a self-contained approximate quota-tree oracle with a strict-slack local-search baseline (`B_1 <= 2.5 O - alpha N_0`), a three-leg pair-and-small packing for high-radius two-item routes (`class M`), and a ten-round deterministic continuous-greedy selection of reserved-capacity walks powered by an exact directed prize out-tree oracle for near-balanced two-item routes (`class E`, achieving `B_3 <= 2.4 E + 15(M_0 + N_0)`).
2. **Fixed-destination Multi-Depot Unsplittable CVRP (`11/3 = 3.6666...`):** Improves the `3.792` record of Zhao and Xiao (`arXiv:2610.16802v1`, Oct 2026) by more than `0.125`, balancing the multi-depot tree partition (`2 O + 2 H_*`) against the multi-depot baseline (`4.5 O - H_*`).
3. **Fixed-destination Multi-Depot Splittable and Unit-Demand CVRP (`10/3 - 10^{-46}`):** Strictly improves Zhao and Xiao's `10/3` record via Toeplitz pairwise-independent clustered candidate discounting (`T - beta Z <= 2 O - D_0 - 0.07 beta O`) on $2n+1$ colocated copies in weighted graphic matroid parity, balanced across highest-mark omission on rich walks and maximum-weight bipartite matching of poor marker centers to good outside blocks.
4. **Explicit Single-Depot Sub-2 Obstructions:** Documents exact obstructions on even unit cycles ($m \ge 4$), single-point $1 + \varepsilon$ loads, and $k+1$ colocated demand-$1/k$ clients (unstrengthened route-covering LP gap $\to 2$).

## Contents

- `paper.pdf`: Typeset standalone preprint (9 pages, `amsart`, SHA-256 `a50f0cb996bdc2601be982954e2e7c70a7c4a165bc630263083a239db90aaa03`).
- `paper.tex`: Complete LaTeX source.
- `verify_cvrp_bounds.py`: Standalone exact rational Python verifier (1,333 lines, pure stdlib; 0 floats, 0 `ast.Div` true divisions, 0 asserts; SHA-256 `0b889ebffc8f37499c9e52c8758cb5d139b857f1434afb8de54644b8dc0992f4`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
