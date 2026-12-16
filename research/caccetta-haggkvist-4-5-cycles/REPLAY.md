# Replay Instructions: Short directed cycles from expansion inside out-balls

**Release:** Version 2.0 (16 December 2026)
**Zenodo DOI:** [10.5281/zenodo.25260464](https://doi.org/10.5281/zenodo.25260464) (Concept DOI [10.5281/zenodo.25246853](https://doi.org/10.5281/zenodo.25246853))

## Standalone Exact Verification

From this directory (`research/caccetta-haggkvist-4-5-cycles`), run the bundled Python verifier(s) with assertions enabled (do not pass `-O`):

```bash
python3 -I -B verify_extcomb.py
python3 -I -B verify_extcomb.py --replay
```

## Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
