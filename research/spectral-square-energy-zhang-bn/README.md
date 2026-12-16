# Positive square energy, spectral asymmetry and the spectral clique bound

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261405](https://doi.org/10.5281/zenodo.25261405); concept DOI [10.5281/zenodo.25247470](https://doi.org/10.5281/zenodo.25247470))
**Canonical Page:** [https://www.tomdco.com/research/spectral-square-energy-zhang-bn](https://www.tomdco.com/research/spectral-square-energy-zhang-bn)

## Abstract

For every simple graph with m edges, the sum s^+(G) of squared positive adjacency eigenvalues satisfies s^+(G) >= (2m/3)^(6/7), settling Zhang's Conjecture 7.5. A weighted entrywise cube improves the asymptotic lower bound to (c_0 - o(1))(2m)^(6/7), where c_0 > 1.9796. Affine polar graphs give an upper constant of 2 for the minimum. The maximum of s^-/s^+ over n-vertex graphs with an edge is (1/2 + o(1))n^(1/4). The paper gives stability conditions and adapts Hu's construction to show that the least number k_* of positive eigenvalues sufficient to violate the spectral clique bound of Elphick, Linz and Wocjan is at most 735,587,265.

The sharp ratio is asymptotic, with no error rate asserted. The rank bound follows from a finite probabilistic existence proof. The standalone verifier checks probability and residual bounds with outward rounding and exact fractions, constructs small strongly regular graphs and checks all labelled graphs with an edge on up to six vertices. Run python3 -I -B verify_spectral_bn.py on Linux with Python 3.10 or later. No third-party packages are required.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `spectral-square-energy-zhang-bn.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_spectral_bn.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_spectral_bn.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
