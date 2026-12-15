# Replay Instructions: Finite-size gap thresholds for frustration-free spin chains and the sharp five-site criterion

**Release:** Version 1.0 (15 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25246911](https://doi.org/10.5281/zenodo.25246911) (Concept DOI [10.5281/zenodo.25246910](https://doi.org/10.5281/zenodo.25246910))

## Standalone Exact Verification

From this directory (`research/quantum-spin-chain-gap-threshold`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_mathphys.py
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
