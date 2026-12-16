# Reproducibility Guide: `cross-product-conjecture-bft` (v1.0)

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only, zero floats, zero true-divisions, zero `assert` statements):

```bash
prlimit --as=235000000:235000000 python3 verify_cross_product.py
prlimit --as=235000000:235000000 python3 -O verify_cross_product.py
```

Recorded reference replay:
- Normal mode: `65.90s`, peak RSS `33,144 KiB`, exit `0`.
- Optimized `-O` mode: `66.09s`, peak RSS `33,136 KiB`, exit `0`.
- Script SHA-256: `fd3476c8b3c80008365aafaea513a7bd88272b5e7b630b91b4ba4bcc3bbc8cd6`.
- Stdout SHA-256 (byte-identical across both modes): `42dbad66d367a2237db8fd6f70ba85936798becd4eccc257788f1ba2e658eed5`.

## 2. Recompile Preprint PDF

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Reference PDF SHA-256: `c7bb7ec21cd977d7847ecbf7d22c74be87d434262cdfbfb08381ced142862a9d`.
