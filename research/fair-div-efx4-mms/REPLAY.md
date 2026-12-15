# Replay Instructions: Complete EFX for values 1, 2, 3 and a sharp two-type maximin share bound for four agents

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25240421](https://doi.org/10.5281/zenodo.25240421) (Concept DOI [10.5281/zenodo.25240420](https://doi.org/10.5281/zenodo.25240420))

## Standalone Exact Verification

From this directory (`research/fair-div-efx4-mms`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_fair_div.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
