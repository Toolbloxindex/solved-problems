# A Universal Tensorization Interval and Four-Level Counterexample for Fixed-Reference Quantum Chi-Square SDPI

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25295620`](https://doi.org/10.5281/zenodo.25295620) (Concept DOI: `10.5281/zenodo.25295619`)
- **Canonical Research Page:** [tomdco.com/research/quantum-sdpi-kappa-alpha-threshold](https://www.tomdco.com/research/quantum-sdpi-kappa-alpha-threshold)
- **Domain:** Physics (`81 Quantum Theory`, `quant-ph`)

## Summary

We resolve the central fixed-reference quantum chi-square strong data processing inequality (SDPI) tensorization dichotomy posed by Yu Cao (`arXiv:2608.13204v2`, Section 4) for the symmetric power (mean-$\alpha$) kernel $\kappa_\alpha(z) = (z^{-\alpha} + z^{\alpha - 1})/2$ ($0 \le \alpha \le 1/2$), proving that the supremal failure parameter satisfies $107667/1000000 < \alpha_* \le 1/3$.

In arbitrary finite dimensions, an elementary harmonic-mean recovery identity $P_\alpha^2 / W = 2(P_\alpha^{-1} + P_{3\alpha - 1}^{-1})^{-1}$ combined with quadratic operator interpolation proves universal fixed-reference tensorization across the entire closed interval $\alpha \in [1/3, 1/2]$ (showing the geometric kernel $\alpha = 1/2$ of Cao and Lu is not unique), alongside a multi-site restriction showing that any finite-product violation on $[1/4, 1/3)$ already occurs on pairs. Conversely, an explicit four-to-three-dimensional channel violates tensorization throughout $[0, 107667/1000000]$ (over $10\times$ above Cao's $0.01$ lower bound), certified over $157$ exact dyadic rational intervals with uniform gap exceeding $10^{-14}$ and extending to unequal channels and arbitrary tensor powers. We further determine the sharp transition $\alpha_{\mathrm{sep}} \approx 0.0762567$ for spectral-ratio-separating channels (including diagonal-reference amplitude damping), prove two fixed-product-reference Bogoliubov-Kubo-Mori (BKM) tensorization theorems (the second allowing arbitrary multi-ratio input mixing and covering the four-level counterexample via convex-order comparison and exponential quantile transport), and prove that optimizing over correlated references yields exact contraction $1 - 2^{-k}$ versus $1/2$ for $k$ half-erasure channels across every mean-$\alpha$, BKM, and Wigner-Yanase kernel (transparently crediting Mergen, Dec 2026, for prior Wigner-Yanase failure).

## Contents

- `paper.pdf`: Typeset standalone preprint (10 pages, `amsart`, SHA-256 `5666fc28eb7d6accfb18de39b22977b77dcf22a24675be30bd61b4eda651cb02`).
- `paper.tex`: Complete LaTeX source.
- `verify_quantum_sdpi.py`: Standalone exact integer/rational Python verifier (171 lines, stdlib `fractions`/`math` only; 0 floats, 0 true-divisions, 0 asserts; SHA-256 `c1c107ba5e4a0aa104ce8e63c4cdb83c010650693c80d99ef46428a0baa32e9f`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
