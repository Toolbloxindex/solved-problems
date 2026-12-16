# A Log-Free Quarter-Power Lower Bound and Quantitative Logarithmic Upper Bound for Chowla's Cosine Problem

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25299082`](https://doi.org/10.5281/zenodo.25299082) (Concept DOI: `10.5281/zenodo.25299081`)
- **Canonical Research Page:** [tomdco.com/research/chowla-cosine-quarter-log](https://www.tomdco.com/research/chowla-cosine-quarter-log)
- **Domain:** Mathematics (`42 Harmonic analysis` / `11 Number Theory`, `math.NT` / `math.CA`)

## Summary

For a nonempty finite set $S \subset \mathbb{N}$ of $n$ positive integers, let $D(S) = -\min_{t \in \mathbb{R}} \sum_{s \in S} \cos(st)$ and $\lambda(n) = \inf_{|S|=n} D(S)$. We establish two unconditional quantitative bounds on Chowla's 1965 cosine problem.

1. **Explicit log-free quarter-power lower bound (`lambda(n) >= (2n)^{1/4}/2048`):** Completely removes the $(\log(2n))^{1/4}$ loss from Shankar (`arXiv:2611.11144v1`, November 2026) with an explicit constant for every positive integer $n \ge 1$. Building on Shankar's reversible phase kernel, we draw two conditionally independent splittings of the same point and apply a symmetrized threshold test to both the original and reflected draws, controlling both tails of the height ratio with a constant number of thresholds independent of $n$ and obtaining a contradiction from reflection symmetry and connectedness of the circle, with no graph-theoretic decomposition, spectral lemma, density estimate, or doubling hypothesis.
2. **Quantitative logarithmic upper bound (`lambda(n) <= sqrt(n)/(log_2 n)^{2^{-35}}`):** Quantifies the November 26, 2026 qualitative prime-square counterexample to Chowla's $\sqrt{n}$ conjecture (Zhang repository / `aiXiv:2611.03101`) across all sufficiently large cardinalities $n$ by compressing the auxiliary lift onto $O(\log T)$ circles with polynomially many Fourier modes via a weighted binary truncation, grid-average primitive-mode projection, explicit prime exclusions for prime-square character phase approximation, discrepancy rounding, and geometric dilation padding.
3. **Finite specifications and exact certificates:** Gives a purely finite integer specification of an $n_*$-element set achieving ratio $< 2^{-480}$, an exact `4,608`-coefficient degree-8 Bernstein certificate for $S = \{1, 2, 4, 6, 7, 8\}$ ($D(S) < 199/125$), and obstructions for three elementary templates (weighted vector sums of squares, direct products, and signed four-term lacunary sums).

## Contents

- `paper.pdf`: Typeset standalone preprint (8 pages, `amsart`, SHA-256 `35f95fec911a6241e87c8d05caed621758f51c71a715dfc56e9acde4ab929c53`).
- `paper.tex`: Complete LaTeX source.
- `verify_chowla_cosine.py`: Standalone exact integer/rational Python verifier (583 lines, stdlib only; 0 floats, 0 true-divisions, 0 asserts, 0 slash chars; SHA-256 `2f2b50e52d48b06449afe700b2d205e00968f051d381f54a3be7288547c4bbab`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
