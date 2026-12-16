# Four-Part Tverberg Partitions in the Plane and in Higher Dimensions

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25291829](https://doi.org/10.5281/zenodo.25291829); concept DOI [10.5281/zenodo.25291828](https://doi.org/10.5281/zenodo.25291828))
**Canonical research page:** [www.tomdco.com/research/sierksma-tverberg-4-2-planar](https://www.tomdco.com/research/sierksma-tverberg-4-2-planar)

## Summary

Proves two independent theorems on the number of unordered four-part Tverberg partitions of labelled point sets in Euclidean spaces without external topological machinery: (1) resolves Sierksma's 1979 conjecture in the planar four-part case (r, d) = (4, 2) by proving that every configuration of 10 labelled points in R^2 admits at least 36 four-part Tverberg partitions (Tv_4(2) = 36), via an 8-bit moving-viewpoint angular word, two 24-row integer potential tables satisfying an exact segment-cancellation identity across all 45 segments, an exhaustive 960-case local integer check, and floor rounding (9T + 16 floor(T/12) >= 340); and (2) proves 6T >= 2^{m + ceil(m/2)} (m = d + 1) for every configuration of 3m + 1 points in R^d for all d >= 1 via a perturbation-invariant F_4 symmetric bilinear form on the kernel of a square-zero translation operator and exact homology evaluation on F_4[u_1, ..., u_m]/(u_i^2), yielding liminf Tv_4(d)^{1/d} >= sqrt(8) ~ 2.8284 and strictly improving all prior explicit exponential bases for r = 4.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF (8 pages; SHA-256 `ed9ebe6e4e94a0136b6feebd1264778e1f4dbf056aa34ec7037251fe9f0beddf`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard (`25118710`).
- `verify_tverberg_sierksma.py`: Standalone exact zero-float Python 3 verification script (409 lines; standard library only; SHA-256 `59d87ab79b81f897148a9d8af07773217893a0ea53d1734c43f34d047bce5e3a`).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 verify_tverberg_sierksma.py
prlimit --as=235000000:235000000 python3 -O verify_tverberg_sierksma.py
```

Both commands exit `0` with byte-identical stdout (SHA-256 `6be2f4de3cbd6711b265c458d456f48dd5286df8ecc2c3630b63ef5d2a37fa9f`) in `0.18s` (`13,028 KiB` normal / `13,272 KiB` `-O`).

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
