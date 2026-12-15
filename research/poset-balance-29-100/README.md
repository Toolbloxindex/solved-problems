# A 29/100 balance bound for neighbors in expected rank order

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25240403](https://doi.org/10.5281/zenodo.25240403); concept DOI [10.5281/zenodo.25240402](https://doi.org/10.5281/zenodo.25240402))
**Canonical Page:** [https://www.tomdco.com/research/poset-balance-29-100](https://www.tomdco.com/research/poset-balance-29-100)

## Abstract

In every finite nonchain, some consecutive pair in any ordering by expected rank occurs in each relative order with probability greater than 29/100. The proof combines marked insertions, an ideal count and two fixed-size rational calculations.

The preprint includes a proof of the positive-distance inequality and a Python verifier for the displacement recurrence, a 160 by 160 rational prefix certificate and separate finite poset experiments.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `poset-balance-29-100.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_poset_balance.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_poset_balance.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
