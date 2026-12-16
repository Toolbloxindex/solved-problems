# Replay and Verification Instructions

**Paper:** Improved Bounds and Exact Small-Size Thresholds for Quadratic Sign Probabilities and the Vector Tomaszewski Problem
**Zenodo DOI:** [10.5281/zenodo.25262578](https://doi.org/10.5281/zenodo.25262578) (Concept DOI [10.5281/zenodo.25262577](https://doi.org/10.5281/zenodo.25262577))

## 1. Exact Computational Verification

Requires Python 3.10 or later on Linux (standard library only; run without `-O`):

```bash
python3 -I -B verify_tomaszewski_r2_hilbert.py
```

Exits with status 0 in ~14 seconds after 327,445 explicit exact checks (0 failures, peak RSS 106,132 KiB under 235,000,000-byte `RLIMIT_AS`; SHA-256 `a2c1a498a482c3b042415c37c5238e62a654d074eac5f5fc0b7a477386b12fa4`), certifying all 12 Bernstein polynomial nonnegativity proofs, 1,783 tilt cells, 3,000 planar leverage intervals, the 385-box general and 6,017-box planar spectral covers, all 736,281 six-sign planar candidates, and all 8-sign strict and closed hitting-set and SOS graph exhaustions.

## 2. Recompile PDF from Source

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
