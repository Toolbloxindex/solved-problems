# Replay Instructions: Rainbow-free zero sums in prime fields with four or more colors

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25241224](https://doi.org/10.5281/zenodo.25241224) (Concept DOI [10.5281/zenodo.25241223](https://doi.org/10.5281/zenodo.25241223))

## Standalone Exact Verification

From this directory (`research/rainbow-zerosum-k`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_rainbow_zerosum.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
