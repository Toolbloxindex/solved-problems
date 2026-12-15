# Fourier entropy for formulas, parity decision trees and branching programs

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25239647](https://doi.org/10.5281/zenodo.25239647); concept DOI [10.5281/zenodo.25239646](https://doi.org/10.5281/zenodo.25239646))
**Canonical Page:** [https://www.tomdco.com/research/fei-dnf-pdt-robp](https://www.tomdco.com/research/fei-dnf-pdt-robp)

## Abstract

We bound Fourier Shannon entropy by total influence in the original coordinates. The factor for read-k DNFs and CNFs is 2 log2(4 + log2 k) + 19. For depth-three read-k formulas it is doubly logarithmic in k, and for oblivious read-once branching programs it is logarithmic in width. Width-two programs with arbitrary rereads and parity decision lists have sharp supremum 4. We also prove a transfer to product-measure FEI+ and bracket the arbitrary-depth read-once De Morgan formula supremum in [6.4547837, 6.4613].

This preprint gives proofs for formulas, decision trees and fixed-order branching programs, including the weighted transfer to product measures. Two standalone Python programs check finite Fourier identities, decoding and the rational read-once formula bounds. The equality of the independent-query and read-once decision-tree suprema is proved here. The numerical interval for that separate decision-tree constant is quoted from a companion calculation.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `fei-dnf-pdt-robp.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_fei_extensions.py`: Standalone Python verification script accompanying this release.
- `verify_fei_robp_formulas.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_fei_extensions.py
python3 -I -B verify_fei_robp_formulas.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
