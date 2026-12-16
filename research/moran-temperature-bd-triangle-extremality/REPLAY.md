# Replay Instructions: Temperature-initialized Birth-death fixation on unweighted graphs: a universal gap to weighted graphs and an extremal triangle

**Release:** Version 2.0 (16 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25261381](https://doi.org/10.5281/zenodo.25261381) (Concept DOI [10.5281/zenodo.25238990](https://doi.org/10.5281/zenodo.25238990))

## Standalone Exact Verification

From this directory (`research/moran-temperature-bd-triangle-extremality`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_moran_paper.py
python3 -I -B verify_moran_all_r.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
