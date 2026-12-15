# Replay Instructions: A universal 1/16 bound for the vector Tomaszewski problem in Hilbert space and lower bounds for oriented percolation

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25246296](https://doi.org/10.5281/zenodo.25246296) (Concept DOI [10.5281/zenodo.25246295](https://doi.org/10.5281/zenodo.25246295))

## Standalone Exact Verification

From this directory (`research/oriented-percolation-vector-tomaszewski`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_prob.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
