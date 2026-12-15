# Replay Instructions: Zero-error codes, two theta numbers and rigidity of fractional Haemers bounds

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25240450](https://doi.org/10.5281/zenodo.25240450) (Concept DOI [10.5281/zenodo.25240449](https://doi.org/10.5281/zenodo.25240449))

## Standalone Exact Verification

From this directory (`research/zero-error-shannon-haemers`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_zero_error_shannon.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
