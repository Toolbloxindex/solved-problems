# Replay Instructions: Fourier entropy for formulas, parity decision trees and branching programs

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25239647](https://doi.org/10.5281/zenodo.25239647) (Concept DOI [10.5281/zenodo.25239646](https://doi.org/10.5281/zenodo.25239646))

## Standalone Exact Verification

From this directory (`research/fei-dnf-pdt-robp`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_fei_extensions.py
python3 -I -B verify_fei_robp_formulas.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
