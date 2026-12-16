# Illuminating cube sections of codimension at most two

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260752](https://doi.org/10.5281/zenodo.25260752); concept DOI [10.5281/zenodo.25258406](https://doi.org/10.5281/zenodo.25258406))
**Canonical research page:** [www.tomdco.com/research/hadwiger-illumination-facet-lines](https://www.tomdco.com/research/hadwiger-illumination-facet-lines)

## Summary

Proves the Hadwiger-Boltyanski illumination conjecture I(K) <= 2^d for every full-dimensional convex d-polytope with at most d + 2 distinct facet-normal lines (equivalently every d-dimensional affine section of a (d + 2)-cube) without any symmetry assumption, using 2^(d-1) opposite pairs in the centrally symmetric case, proving strict bound 2^d - 1 for nonparallelotopes with at most d + 1 facet-normal lines, and giving an exact bipartite-matching formula for hyperplane sections of cubes.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_discrete_geom.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_discrete_geom.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
