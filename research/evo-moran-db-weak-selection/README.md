# Selection and Absorption in the Death-Birth Moran Process

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25261092](https://doi.org/10.5281/zenodo.25261092); concept DOI [10.5281/zenodo.25261091](https://doi.org/10.5281/zenodo.25261091))
**Canonical research page:** [www.tomdco.com/research/evo-moran-db-weak-selection](https://www.tomdco.com/research/evo-moran-db-weak-selection)

## Summary

Proves that weak-selection amplification under death-Birth (dB) updating on simple unweighted graphs is unbounded with exact maximum order rho'(1) = Theta(n) and N_eff = Theta(n^2), establishes the quadratic time tradeoff T(1) + 1 >= N_eff^2 / n alongside the universal neutral bound T(1) = O(m n), proves that only cycles C_n (n >= 4) are strict global reducers (answering Allen et al. negatively), determines all infinite-fitness extrema and the O(1/r) recursion, tightens beneficial-fitness time to O_r(n m), and supplies exact certificates through n = 6 and on all four 11-vertex Richter amplifiers.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_evo_moran_db.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_evo_moran_db.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
