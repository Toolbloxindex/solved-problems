# Deletion packing to exponential accuracy and sharp reverse hypercontractivity

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260786](https://doi.org/10.5281/zenodo.25260786); concept DOI [10.5281/zenodo.25259919](https://doi.org/10.5281/zenodo.25259919))
**Canonical research page:** [www.tomdco.com/research/deletion-packing-reverse-hypercontractivity](https://www.tomdco.com/research/deletion-packing-reverse-hypercontractivity)

## Summary

Answers affirmatively the exponential-error question of Cullina and Kiyavash for deletion packing linear programs, proving that for t arbitrary deletions or a single t-burst over any q-ary alphabet (q >= 2), the fractional packing and covering optimum equals (q^n / lambda)(1 + O_t(exp(-c_t n))) uniformly in q with explicit finite constants via a formal operator logarithm and truncated Neumann inversion; and determines the exact tensorizing reverse hypercontractive threshold for resampling noise across all finite probability laws and exponents r < p < 1, certifying the opposite-sign value at (1/2, -1/2) in (0.5768174, 0.5768175).

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_coding_mgl.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_coding_mgl.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
