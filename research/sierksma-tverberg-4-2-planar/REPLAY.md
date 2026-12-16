# Reproducibility Guide: `sierksma-tverberg-4-2-planar` (v1.0)

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only, zero floats, zero true-divisions, zero `assert` statements):

```bash
prlimit --as=235000000:235000000 python3 verify_tverberg_sierksma.py
prlimit --as=235000000:235000000 python3 -O verify_tverberg_sierksma.py
```

Recorded reference replay:
- Normal mode: `0.18s`, peak RSS `13,028 KiB`, exit `0`.
- Optimized `-O` mode: `0.18s`, peak RSS `13,272 KiB`, exit `0`.
- Script SHA-256: `59d87ab79b81f897148a9d8af07773217893a0ea53d1734c43f34d047bce5e3a`.
- Stdout SHA-256 (byte-identical across both modes): `6be2f4de3cbd6711b265c458d456f48dd5286df8ecc2c3630b63ef5d2a37fa9f`.

## 2. Recompile Preprint PDF

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Reference PDF SHA-256: `ed9ebe6e4e94a0136b6feebd1264778e1f4dbf056aa34ec7037251fe9f0beddf`.
