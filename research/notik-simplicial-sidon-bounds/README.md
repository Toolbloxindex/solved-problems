# Strict cube bandwidth bounds and higher convolution minima

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260757](https://doi.org/10.5281/zenodo.25260757); concept DOI [10.5281/zenodo.25259914](https://doi.org/10.5281/zenodo.25259914))
**Canonical research page:** [www.tomdco.com/research/notik-simplicial-sidon-bounds](https://www.tomdco.com/research/notik-simplicial-sidon-bounds)

## Summary

Resolves Notik's conjecture by proving that every n >= 6 set of positive weights with pairwise 1-separated subset sums has maximum weight at least 1 + H_n (where H_n is Harper's simplicial bandwidth threshold of the n-cube), improving the general integer distinct-subset-sum lower bound by one; proves sqrt(pi k) M_k > 1 for all k >= 2 with exact second-order O((log^2 k)/k^2) asymptotics for self-convolution energy and Paley-Wiener point evaluation (answering Eriksson's question); and sharpens twelve higher-order Sidon densities sigma_5 through sigma_16 via grid-2048 exact polynomial certificates.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_analysis_nt.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_analysis_nt.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
