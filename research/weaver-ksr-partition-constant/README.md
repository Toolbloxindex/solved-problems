# Two sharp coefficients in Weaver's r-partition problem

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25247531](https://doi.org/10.5281/zenodo.25247531); concept DOI [10.5281/zenodo.25247530](https://doi.org/10.5281/zenodo.25247530))
**Canonical Page:** [https://www.tomdco.com/research/weaver-ksr-partition-constant](https://www.tomdco.com/research/weaver-ksr-partition-constant)

## Abstract

For r >= 3, the worst optimal largest part norm W_r(a) of a finite Parseval frame with squared vector norms at most a satisfies W_r(a) <= 1/r + (2 sqrt(r-1)/r) sqrt(a) + ((r-2)/r) a. This is the curve of Leake and Ravichandran's Conjecture 3.11 with sqrt(1-a) replaced by 1 in the expanded cross term. It gives the sharp two-term expansion beyond 1/r as a tends to zero, with error O_r(a^(3/2)). The r = 2 bound is due to Song and Yue. An inverse gradient inequality controls the largest root of the average characteristic polynomial. A lower bound from real random frames approaches the Wachter edge as the number of columns grows. The paper also proves a variance bound for rank-one summands with arbitrary sum.

The proof includes the rank induction for the mixed determinant signature lemma. The lower construction is asymptotic in the frame length. The fixed-diagonal conjectural upper curve is not proved here. The standalone verifier checks polynomial identities, exterior signs and signatures, moment counts and both matrix inequalities near the largest root for r = 2, 3, 4 and 5. Run python3 -I -B verify_algcomb.py on Linux with Python 3.10 or later. No third-party packages are required.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `weaver-ksr-partition-constant.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_algcomb.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_algcomb.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
