# Priority Witnesses, Neighborhood Matchings, and Improved Bounds for Locally Sparse Coloring, Reed's Conjecture, and Vu's Conjecture

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25306287`](https://doi.org/10.5281/zenodo.25306287) (Concept DOI: `10.5281/zenodo.25306286`)
- **Canonical Research Page:** [tomdco.com/research/reed-local-density-vu-coloring](https://www.tomdco.com/research/reed-local-density-vu-coloring)
- **Domain:** Mathematics (`05C15 Coloring of graphs and hypergraphs`, `math.CO`)

## Summary

Unconditionally and self-containedly improves all three major local-sparsity graph coloring benchmarks of Hurley, de Joannis de Verclos, and Kang (*Adv. Combin.* 2022:7, `arXiv:2007.07874v3`), using two disjoint random-priority reuse witnesses (after private outside-blocker splitting) and a weighted complement-matching obstruction for critical subgraphs:

1. **Locally sparse graphs ($s$-sparse, Theorem 1):** If every neighborhood induces at most $(1-s)\binom{\Delta}{2}$ edges, then $\chi(G) \le (1 - \max\{A(s), P(s)\} + \iota)\Delta$ uniformly in $s \in [0, 1]$, strictly improving $s/2 - s^{3/2}/6$ on all $0 < s \le 1$, eliminating the negative $s^{3/2}$ term near $s = 0$ via $A_1(s) = s/2 - s^2/8 - 7 s^{5/2}/16$, reaching $A(1) = 13/36$ from the priority witnesses alone, and approaching full saving $P(s) \to 1$ ($P(1) = 1$) via an independent hard-core Gibbs proof. Also establishes unrestricted list-coloring saving $\max\{L(s), P(s)\}$ with $L(s) = s(315 - 82s)/1000$ and the full ordinary curves for list assignments of $\exp(o(\Delta))$ color-component multiplicity.
2. **Adjacent-pair codegree / Vu's conjecture regime (Theorem 1):** Requiring only $|N(u) \cap N(v)| \le (1-h)\Delta$ on edges $uv$, proves $\chi(G) \le (1 - \max\{C(h), A(h), P(h)\} + \iota)\Delta$ with $C(h) = \frac{h}{1+2h} + \frac{h^2(2h-1)_+}{36}$, completely removing the previous $(2h)^{3/2}$ penalty so $C(h) > h/2$ across the entire range $0 < h < 1/2$.
3. **Reed's conjecture and self-contained large-clique half bound (Theorem 2):** Proves completely unconditionally and self-containedly (without invoking any unpublished criticality theorem or external large-clique threshold) that $\chi(G) \le \lceil (1 - z)(\Delta + 1) + z \omega(G) \rceil$ with **$z = 3661/25000 = 0.14644$** for all sufficiently large $\Delta$ (surpassing the conditional `0.119` and unconditional `0.113` bounds of HJK 2022), together with the unrounded half bound $\chi(G) \le (\Delta + 1) - \lceil (\Delta + 1 - \omega(G))/2 \rceil$ whenever $\Delta + 1 - \omega(G) \le (\Delta + 1)/400000$ (including $\omega \ge (1 - 1/500000)\Delta$).

## Contents

- `paper.pdf`: Typeset standalone preprint (16 pages, `amsart`, SHA-256 `99963da6604e58ad12279e03dfb1f2a6a832effb91d1a381ce329431330881d2`).
- `paper.tex`: Complete LaTeX source.
- `verify_reed_local_density.py`: Standalone exact rational Python verifier (623 lines, pure stdlib; 0 floats, 0 `ast.Div` true divisions, 0 asserts; SHA-256 `58af1ede50a8913754de5d03a9df05f04c6ad2511dd9c7a554f1affcdc01855b`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
