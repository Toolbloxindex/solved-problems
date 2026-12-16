# Rainbow-free zero sums in prime fields with four or more colors

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261333](https://doi.org/10.5281/zenodo.25261333); concept DOI [10.5281/zenodo.25241223](https://doi.org/10.5281/zenodo.25241223))
**Canonical Page:** [https://www.tomdco.com/research/rainbow-zerosum-k](https://www.tomdco.com/research/rainbow-zerosum-k)

## Abstract

For families of zero-sum rows of k vectors in F_p^n, each column is injective and no solution uses k distinct row indices. For four colors and every prime p, the maximum size is at most 25 Gamma_(p,4)^n and has exact exponential rate Gamma_(p,4). For every k > 4 the optimized upper base Lambda_(p,k) lies strictly below sqrt(p Gamma_(p,k)). The general rate lies between max(sqrt(p), Gamma_(p,k)) and Lambda_(p,k). It remains undetermined in general.

This preprint proves a forced-pair slice rank bound over arbitrary coefficient fields and uses unequal polynomial degree cutoffs for additional colors. The strict improvement applies to Sauermann's Theorem 5.1 for primes at least five and to the analogous benchmark derived here for primes two and three. The standalone verifier checks exact rational bounds, finite tensors, deletion costs, small families and obstructions to a universal standard rate. The deposit includes the PDF, LaTeX source and verify_rainbow_zerosum.py. Run python3 -I -B verify_rainbow_zerosum.py on Linux with the Python standard library.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `rainbow-zerosum-k.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_rainbow_zerosum.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_rainbow_zerosum.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
