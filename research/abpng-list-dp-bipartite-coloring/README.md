# The third choice-number threshold and DP-coloring of complete bipartite graphs

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260769](https://doi.org/10.5281/zenodo.25260769); concept DOI [10.5281/zenodo.25259902](https://doi.org/10.5281/zenodo.25259902))
**Canonical research page:** [www.tomdco.com/research/abpng-list-dp-bipartite-coloring](https://www.tomdco.com/research/abpng-list-dp-bipartite-coloring)

## Summary

Proves Conjecture 8.1 of Allagan, Bobga, Pereyra, Ngwane, and Gao: for every n >= 6, the least m for which K_{n+2, m} fails to be n-choosable is n^n - 2(n-1)^n + (n-2)^n + n(n-2)^{n-2}, classifies all three attaining left-side list families up to isomorphism (addressing Problem 8.4), and establishes new DP-coloring bounds including a 43-row F_5 construction proving K_{5, m} has DP-chromatic number 6 and choice number 4 for all 43 <= m <= 174.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_coloring.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_coloring.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
