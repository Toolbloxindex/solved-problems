# Replay Instructions: A doubly logarithmic entropy-influence bound for read-k decision trees, biased inputs, and the read-once constant to ten digits

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25238877](https://doi.org/10.5281/zenodo.25238877) (Concept DOI [10.5281/zenodo.25238876](https://doi.org/10.5281/zenodo.25238876))

## Standalone Exact Verification

From this directory (`research/fei-read-k-decision-trees`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_fei_paper.py
python3 -I -B verify_fei_certificates.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
