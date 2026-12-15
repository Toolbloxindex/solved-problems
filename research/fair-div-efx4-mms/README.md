# Complete EFX for values 1, 2, 3 and a sharp two-type maximin share bound for four agents

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25240421](https://doi.org/10.5281/zenodo.25240421); concept DOI [10.5281/zenodo.25240420](https://doi.org/10.5281/zenodo.25240420))
**Canonical Page:** [https://www.tomdco.com/research/fair-div-efx4-mms](https://www.tomdco.com/research/fair-div-efx4-mms)

## Abstract

For up to four agents with values 1, 2, 3 up to row scaling, a polynomial-time algorithm gives complete EFX for any number of goods. For four agents with at most two additive types and at most eleven goods, the sharp maximin share guarantee is 20/21.

Includes a complete allocation algorithm, a finite selection lemma and an exact branching proof over real rows. The standalone verifier can export and replay the full branching proof using 1,770 Farkas certificates. The upper example is due to Ezra and Garbuz.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `fair-div-efx4-mms.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_fair_div.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_fair_div.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
