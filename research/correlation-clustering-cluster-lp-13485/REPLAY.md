# Reproducibility Guide: `correlation-clustering-cluster-lp-13485`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_correlation_clustering.py
# Expected: e41a88df586e73ee76dcc175f97c71adc205f8b2b4af194e2af1f700a7e0dfac

prlimit --as=235000000:235000000 -- python3 -I -B verify_correlation_clustering.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_correlation_clustering.py
```

Expected result:
- Exit code `0`, `7,267` initial tetrahedra across all 8 sign strings, `14,636` accepted leaves (`7,312` lower + `7,324` upper, max depth `6`), `2,414,940` nonnegative terminal degree-eight homogeneous integer coefficients, `111,298` grouped exact checks (including parameter/budget/probability validity checks and exact deterministic rounding + subset-DP optimum + uniform dual replays across 9 benchmark instances), `0` failures (`~17.0s`, peak RSS `18.0 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
