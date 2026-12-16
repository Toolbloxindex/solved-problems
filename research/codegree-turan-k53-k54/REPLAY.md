# Reproducibility Guide: `codegree-turan-k53-k54`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ on 64-bit Linux (standard library only; zero external dependencies).

```bash
sha256sum verify_turan_k5.py
# Expected: c21787ef32aa9812d501777e06b34adbaba2a12f69dfad3fe20cdb9269e452a3

prlimit --as=235000000:235000000 -- python3 -I -B verify_turan_k5.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_turan_k5.py
```

Expected result:
- Exit code `0`, independent lower-bound construction checks (`3/4, 2/3, 11/16, 1/2, 3/7`), independent seven-vertex Burnside censuses (`6,870,284` / `33,706,686,149` for $K_5^{(3)}$, `3,908,438` / `19,199,206,747` for $K_5^{(4)}$, `360,127` / `1,741,143,596` for $K_5^{(4)-}$), five exact rational moment obstruction suites (`40` exact PSD matrices via Bareiss elimination), exact seven-vertex certificate verification (`6,910,744` extensions for $r = 3$, `3,929,620` extensions for $r = 4$) certifying $\gamma(K_5^{(3)}) \le 1467/2000$ ($c_3 = 1617973134090253/294712504400932$) and $\gamma(K_5^{(4)}) \le 429/625$ ($c_4 = 34716968720301/8500669561448$), `11,465,888` checks, `0` failures (`~86.6s` normal, `~80.5s` under `-O`, peak RSS `~164.3 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
