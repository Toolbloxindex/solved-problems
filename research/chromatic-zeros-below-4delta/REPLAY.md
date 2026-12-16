# Replay Instructions: Chromatic zeros below 3.97(Delta - 1) by component centering

**Release:** Version 2.0 (16 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25260609](https://doi.org/10.5281/zenodo.25260609) (Concept DOI [10.5281/zenodo.25246250](https://doi.org/10.5281/zenodo.25246250))

## Standalone Exact Verification

From this directory (`research/chromatic-zeros-below-4delta`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_potts_zeros.py
python3 -I -B verify_chromatic_384.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
