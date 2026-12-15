# A doubly logarithmic entropy-influence bound for read-k decision trees, biased inputs, and the read-once constant to ten digits

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25238877](https://doi.org/10.5281/zenodo.25238877); concept DOI [10.5281/zenodo.25238876](https://doi.org/10.5281/zenodo.25238876))
**Canonical Page:** [https://www.tomdco.com/research/fei-read-k-decision-trees](https://www.tomdco.com/research/fei-read-k-decision-trees)

## Abstract

The Fourier entropy-influence (FEI) conjecture of Friedgut and Kalai asserts that the spectral entropy H[f_hat^2] of every Boolean function is at most an absolute constant times its total influence I[f]. For functions computed by read-k decision trees, the sharpest published bounds grow like O(k) (Wan, Wright, and Wu) and O(sqrt(k)) (Shalev). We prove an exponential improvement: H[f_hat^2] / I[f] <= log2(2 + log2 k) + 4.79 for every read-k decision tree. The proof combines an exact determination of the extremal tree covariance D(k) (attained for every k, with c_min = 0) with a sharp moment-to-entropy inequality. We also disprove the read-3 variance conjecture (203/128), pin the read-once decision tree supremum C_* to ten certified digits (4.2491015205754 < C_* < 4.2491015205999 < 17/4) with finite nonattainment, establish a bias-independent O(log log k) product-measure FEI+ bound (26 + log2(1 + 24 log2 k)), and prove the exact product-measure read-once FEI+ supremum 2 + 4 log2(e). All finite certificates and interval bounds are machine-checked in standalone exact-arithmetic scripts bundled with this release.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `fei-read-k-decision-trees.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `make_readonce_witness.py`: Standalone Python verification script accompanying this release.
- `verify_fei_certificates.py`: Standalone Python verification script accompanying this release.
- `verify_fei_paper.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_fei_paper.py
python3 -I -B verify_fei_certificates.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
