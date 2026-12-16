# Replay Instructions: Positive square energy beyond the unicyclic threshold

**Release:** Version 2.0 (16 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25261308](https://doi.org/10.5281/zenodo.25261308) (Concept DOI [10.5281/zenodo.25239410](https://doi.org/10.5281/zenodo.25239410))

## Standalone Exact Verification

From this directory (`research/akmpz-positive-square-energy`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_sq_energy.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
