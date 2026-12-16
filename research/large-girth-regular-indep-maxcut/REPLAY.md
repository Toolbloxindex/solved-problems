# Reproducibility Guide: `large-girth-regular-indep-maxcut`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_large_girth_indep.py
# Expected: 327b936a17254c18866aaf9680eb4e611b9c288440c479140872b02917699682

prlimit --as=235000000:235000000 -- python3 -I -B verify_large_girth_indep.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_large_girth_indep.py
```

Expected result:
- Exit code `0`, `2,253,836` exact integer checks (explicit reverse one-sided edge-permission ODE Euler-discretization enclosures for `d = 3, 4, 5, 6` with exact truncation budgets; exact rational Gaussian orthant quadrature and bivariate/trivariate/4D/5D/6D normal enclosures for finite-radius Gaussian waves plus local cleanup for `d = 3, 4, 5`; and independent exact integer enclosures of Harangi's 2022/2025 RSB upper formulas), `0` failures (`~67-70s`, peak RSS `46.4 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
