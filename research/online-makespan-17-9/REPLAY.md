# Reproducibility Guide: `online-makespan-17-9`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_makespan.py
# Expected: d3c7b2281e281f29e71c469c94230fdd9fd34776904903e7149bbf3a0331f549

prlimit --as=235000000:235000000 -- python3 -I -B verify_makespan.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_makespan.py
```

Expected result:
- Exit code `0`, `2,996` exact integer bin packings across blocks `m in {4600, 5001, 5013, 8192}` (`714 + 727 + 734 + 821`), exact Frobenius threshold `231,532` (verifying `231,531` unrepresentable and all `4,600` consecutive counts `231,532..236,131` representable), exact double-root recurrence identities and finite trajectories (`N = 24, 50, 100, 300`), and exhaustive small-machine state-space replays (`m = 2, 3, 6`), totaling `23,807,593` exact checks with `0` failures (`~14.5s`, peak RSS `17.1 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
