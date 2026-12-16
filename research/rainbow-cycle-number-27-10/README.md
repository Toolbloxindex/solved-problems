# A 27/10 Linear Bound on the Rainbow Cycle Number, Approximate EFX Charity, and Exact Small Path Degrees

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25295044`](https://doi.org/10.5281/zenodo.25295044) (Concept DOI: `10.5281/zenodo.25295043`)
- **Canonical Research Page:** [tomdco.com/research/rainbow-cycle-number-27-10](https://www.tomdco.com/research/rainbow-cycle-number-27-10)
- **Domain:** Mathematics (`05 Combinatorics`, `math.CO` / `cs.GT`)

## Summary

We break Sivashankar's (`arXiv:2607.27455v1`, Jul 2026) Euler-constant barrier $R(d) < e d$ for the rainbow cycle number down to $d \le R(d) < (27/10) d = 2.7 d$ for every positive integer $d$, with no asymptotic error term. More generally, any rainbow-cycle-free $k$-partite digraph with positive class sizes $n_1, \dots, n_k$ and total size $S = \sum_i n_i$ in which every vertex has an in-neighbor in every other class satisfies $k^2 < (27/10) S$, and whenever $k^2 \ge (27/10) S$ a simple random path trial finds a rainbow cycle in at most $11$ expected trials.

The proof couples a uniform product transversal sequentially with a uniform Hamiltonian-path transversal, combines a deterministic sink-successor inequality with dual Hoeffding and tangent-logarithm Donsker-Varadhan relative entropy estimates, converts the coordinate sum into an explicit integral lower bound $D \ge k J(s) - 2 t$, and controls arbitrary nonuniform class sizes via uniform padding $m_i = \max(n_i, \lceil a/4 \rceil)$ for $k \ge 132$. Consequences include the sharpened rainbow path degree lower bound $H(\ell) > (10/27)(\ell - 1)^2$ for all $\ell \ge 2$ and an expected polynomial-time partial $(1 - \varepsilon)$-EFX allocation leaving fewer than $\sqrt{(27/10) n (\lceil 1/\varepsilon \rceil - 1)} \le \sqrt{27/10}\sqrt{n/\varepsilon}$ unallocated charity goods (nearly $3\times$ tighter constant than $2\sqrt{2e}\sqrt{n/\varepsilon}$) by placing all unallocated goods in a single group champion graph. Independently, exhaustive exact integer rooted-table certificates establish $H(5) = 12$, $H_p(5) = 13$, $H(6) \ge 18$, $5 \le R(5) \le 6$, and $6 \le R(6) \le 7$, refuting Conjectures 6.1 and 6.2 and correcting two experimental table entries in Chashm Jahan et al. (IJCAI 2023 / `arXiv:2212.09482v4`).

## Contents

- `paper.pdf`: Typeset standalone preprint (12 pages, `amsart`, SHA-256 `df5e770db02ec3fa9ebb3a5f889a37cee8762f3c4ab2b744fde4fb326c15a4c8`).
- `paper.tex`: Complete LaTeX source.
- `verify_rainbow_cycle.py`: Standalone exact rational/integer Python verifier (317 lines, stdlib `fractions`/`itertools`/`math` only; 0 floats, 0 true-divisions, 0 asserts; SHA-256 `4c97a2ce713f1cdb768f5b39fc3493f2176b41387e1f0b4d5fda56523ac5da9d`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
