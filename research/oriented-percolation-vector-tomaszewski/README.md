# A universal 1/16 bound for the vector Tomaszewski problem in Hilbert space and lower bounds for oriented percolation

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25246296](https://doi.org/10.5281/zenodo.25246296); concept DOI [10.5281/zenodo.25246295](https://doi.org/10.5281/zenodo.25246295))
**Canonical Page:** [https://www.tomdco.com/research/oriented-percolation-vector-tomaszewski](https://www.tomdco.com/research/oriented-percolation-vector-tomaszewski)

## Abstract

Each strict sign of a nonzero finite real symmetric zero-diagonal Rademacher quadratic form has probability greater than 1/16. For closed root-mean-square balls in arbitrary real or complex Hilbert space the universal lower bound is 1/16, with a rank-four upper example at 3/16. For oriented percolation on the square lattice, the bond and site critical probabilities are at least 5440000/8499343 and 40228125/57468037, respectively.

The preprint gives independent proofs for random signs and oriented percolation. The standalone verifier checks the spectral inequalities by rational subdivision and both percolation witnesses by integer matrix comparisons covering all 2^36 rows per model. The two witnesses are embedded in verify_prob.py. Run python3 -I -B verify_prob.py on Linux with Python 3.10 or later.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `oriented-percolation-vector-tomaszewski.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_prob.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_prob.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
