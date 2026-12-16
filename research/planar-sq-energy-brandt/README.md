# Extreme adjacency eigenvalues of triangle-free graphs and the square energy of triangulations

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261422](https://doi.org/10.5281/zenodo.25261422); concept DOI [10.5281/zenodo.25241192](https://doi.org/10.5281/zenodo.25241192))
**Canonical Page:** [https://www.tomdco.com/research/planar-sq-energy-brandt](https://www.tomdco.com/research/planar-sq-energy-brandt)

## Abstract

For every triangle-free graph on n >= 1 vertices, regular or irregular, the sum of the largest and least adjacency eigenvalues is strictly below 0.15821n < 4n/25. The proof uses Perron sampling and six exact integer positive semidefinite matrices. For maximal planar graphs, positive square energy exceeds 3(n-2) for n <= 25 or maximum degree at most 19. It exceeds 3n for 10 <= n <= 14 and for every n >= 10 with maximum degree at most 10. For k >= 2 hubs and t outside vertices without exactly two hub neighbors, the lower bound is 3n + 2 sqrt(2n) - 111k - 16t. Bipyramids show optimality of the square-root coefficient when k + t = o(sqrt(n)).

This preprint gives an all-orders adjacency estimate and partial answers to Elphick and Linz Question 3 and Akbari et al. Conjecture 9.5(i). The unrestricted planar questions and the irregular 7/50 adjacency bound remain open here. The standalone verifier contains all six integer matrices, checks the 38 triangle-free isomorphism classes on six positions, certifies degree estimates and enumerates triangulations through order 14. The deposit includes the PDF, LaTeX source and verify_planar_brandt.py. Run python3 -I -B verify_planar_brandt.py on Linux with the Python standard library.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `planar-sq-energy-brandt.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_planar_brandt.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_planar_brandt.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
