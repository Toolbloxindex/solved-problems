# Reproducibility Guide: `xor-protocol-fourier-growth` (v1.0)

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only, zero floats, zero true-divisions, zero `assert` statements):

```bash
prlimit --as=235000000:235000000 python3 verify_xor_fourier_growth.py
prlimit --as=235000000:235000000 python3 -O verify_xor_fourier_growth.py
```

Recorded reference replay:
- Normal mode: `6.65s`, peak RSS `31,972 KiB`, exit `0`.
- Optimized `-O` mode: `5.86s`, peak RSS `32,228 KiB`, exit `0`.
- Script SHA-256: `06eea597d8227a322456c23ee4d51390a3a247199ff50548799433186cfaeb9f`.
- Stdout SHA-256 (byte-identical across both modes): `e7154b8419e195dd9714e5d7c4a51ac84d03bf0da68e541062843bc7aedfab70`.

## 2. Recompile Preprint PDF

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Reference PDF SHA-256: `be1a2adb132660e0a6053b4907d176058df724acdb6c01eb83e654ca871d54c8`.
