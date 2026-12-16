# Reproducibility Guide: `randomized-online-makespan-1913`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ on 64-bit Linux (standard library only; zero external dependencies).

```bash
sha256sum verify_randomized_makespan.py
# Expected: 99cc0e98aaf8649b301cc6544553a39c4282ed2425d15e67971998852cc9c3a5

prlimit --as=235000000:235000000 -- python3 -I -B verify_randomized_makespan.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_randomized_makespan.py
```

Expected result:
- Exit code `0`, upper bound `R_m <= 1913/1000` for all $m \ge 10{,}000$ (`188` direct outer intervals, `88` joint outer intervals, `6,299` certified inner boxes), lower bound `R_m >= 9896104151/6250000000 - 1/m` for all $m \ge 10{,}000$, `740` offline schedules tested, exact potential and online execution checks, `203,515` checks, `0` failures (`~6.3s`, peak RSS `~14.0 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
