# Reproducibility Guide: `max-bisection-08781`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_max_bisection.py
# Expected: 71f8cfc567d741f20965c0a8c85d3523510f9d894dd6a4322df1fc154225bcd7

prlimit --as=235000000:235000000 -- python3 -I -B verify_max_bisection.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_max_bisection.py
```

Expected result:
- Exit code `0`, `165,381` exact integer/rational checks (Goemans-Williamson critical angle enclosure, 64-panel Plackett quadrature cross-checks, common-linear-mean obstruction `< 0.87385`, `17,373` positive correlation leaves and `2,825` negative correlation leaves independently replayed in unscaled `Fraction` arithmetic certifying pointwise factor `1756201/2000000 = 0.8781005` and end-to-end ratio `8781/10000 = 0.8781`), `0` failures (`~3.7s`, peak RSS `17.0 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
