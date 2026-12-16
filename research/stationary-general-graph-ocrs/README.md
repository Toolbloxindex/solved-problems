# Stationary online matching beyond the maximum-entropy bound

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260771](https://doi.org/10.5281/zenodo.25260771); concept DOI [10.5281/zenodo.25259875](https://doi.org/10.5281/zenodo.25259875))
**Canonical research page:** [www.tomdco.com/research/stationary-general-graph-ocrs](https://www.tomdco.com/research/stationary-general-graph-ocrs)

## Summary

Constructs a stationary online contention resolution scheme (OCRS) for matchings in general graphs achieving universal selection factor 733/2000 = 0.3665 in every adversarial arrival order, proving the conjectured maximum-entropy threshold (sqrt(3) - 1)/2 (~0.366025) and strictly exceeding it by rewarding opposite edges on disjoint four-cycles, while proving an upper bound of (9069 - 2605 sqrt(5))/8662 < 0.374515 strictly below the bipartite optimum.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_tcs.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_tcs.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
