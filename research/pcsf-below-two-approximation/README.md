# A Deterministic 19999/10000-Approximation for Prize-Collecting Steiner Forest

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25303652`](https://doi.org/10.5281/zenodo.25303652) (Concept DOI: `10.5281/zenodo.25303651`)
- **Canonical Research Page:** [tomdco.com/research/pcsf-below-two-approximation](https://www.tomdco.com/research/pcsf-below-two-approximation)
- **Domain:** Computer Science (`68W25 Approximation algorithms`, `cs.DS`)

## Summary

Establishes the **first deterministic polynomial-time constant-factor approximation strictly below `2`** for the undirected **Prize-Collecting Steiner Forest (PCSF)** problem with arbitrary nonnegative rational edge costs and nonnegative rational penalties, achieving approximation ratio **`19999/10000 = 1.9999`** with no additive error term. This surpasses the `2 - 1/|V|` bound of Ahmadi, Gholami, Hajiaghayi, Jabbarzade, and Mahdavi (SODA 2024, `arXiv:2309.05172v2`) on a problem whose natural undirected cut LP has integrality gap at least `9/4` (Konemann et al., 2017), strictly generalizing better-than-2 Steiner Forest.

1. **Missing-Demand Steiner Forest Certificate (`r = 85/43`, mass `<= (9/5)C`):** On any feasible ordinary Steiner forest list, an adaptive moat-growth subroutine with bounded-size greedy tree comparisons ($K = 2^{232}+1$), exact chronological local-ratio packing of two- and three-part blocks, and a five-witness historical containment rule outputs a forest of cost $C$ and nonnegative rational charges $e_d$ satisfying $C - \sum_{d \notin I} e_d \le (85/43)\,c(O)$ simultaneously for *every* subset $I$ and *every* trimmed forest $O$ connecting $I$.
2. **Nested Threshold Averaging and Root-Free Single-Crossing:** Across score thresholds $L_q = \{d : z_d \ge q\}$ on $[q_0, 1]$ ($A = 199989/100000$, $q_0 = 99989/199989$), highest-score priority moat growth on $[q_0, 497/500)$ satisfies $Y_o + Y_{<t} + X(t) \le 2 X(q)$ without a common root. Integrating its reciprocal bound against the upper-threshold missing-demand certificate on $[497/500, 1]$ yields a strictly positive Fubini density of total mass $1 - 2873383/214976350000 < 1$, giving an affine surrogate $F_z(u)$ with $\min \text{candidate} \le F_z(z)$ and $F_z(o) \le A f(O)$ for every forest $O$.
3. **Deterministic Projected Gradient Updates:** Rounded projected gradient steps on $[0, 1]^m$ locate a forest of original value at most $(A + 2 \cdot 10^{-6})\,\mathrm{OPT} \le (19999/10000)\,\mathrm{OPT}$ in deterministic binary time $n^{O(K)}\operatorname{poly}(|E|, |\mathcal{D}|, \text{input bits})$ (theoretical fixed exponent governed by $K = 2^{232}+1$).

## Contents

- `paper.pdf`: Typeset standalone preprint (11 pages, `amsart`, SHA-256 `b334b53113d09f626a01821560985e02e6094566fb151e32d671cbb5dd64e301`).
- `paper.tex`: Complete LaTeX source.
- `verify_pcsf_below2.py`: Standalone exact rational Python verifier and executable algorithm (1,261 lines, stdlib only; 0 floats, 0 `ast.Div` true divisions, 0 asserts; SHA-256 `4d34bd9ca8618362cee2ea3e9eee9f5cf266b2c667f00e6006c2f757509f7d85`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
