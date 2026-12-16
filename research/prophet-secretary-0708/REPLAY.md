# Reproducibility Guide: `prophet-secretary-0708`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_prophet_bounds.py
# Expected: d3dfe592382afc5fe50525cf5a8eda41ef48ccacd759ad93c05907ad84313851

prlimit --as=235000000:235000000 -- python3 -I -B verify_prophet_bounds.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_prophet_bounds.py
```

Expected result:
- Exit code `0`, `6,639,788` exact integer/rational checks (exact finite DP cross-checks; `250,001`-item upper-bound enclosure in `(0.7226367132, 0.7226367133)`; outward-rounded Simpson quadratures for `Gamma_*` and blind `B_*`; and complete concave-envelope + longest-path DAG potential box cover `[312, 76, 71, 19]` certifying `177/250 = 0.708`), `0` failures (`~33.6s`, peak RSS `25.9 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
