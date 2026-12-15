# Replay Instructions: Minimal reversible oscillators and higher bifurcations in bimolecular mass-action networks

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25239817](https://doi.org/10.5281/zenodo.25239817) (Concept DOI [10.5281/zenodo.25239816](https://doi.org/10.5281/zenodo.25239816))

## Standalone Exact Verification

From this directory (`research/crnt-minimal-reversible-bt-codim3`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_crnt_455.py
python3 -I -B verify_crnt_rev_bt.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
