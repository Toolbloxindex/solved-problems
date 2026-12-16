# Reproducibility Guide: `pfr-shear-polarization-bounded-torsion`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_pfr_f2.py
# Expected: ab96d50aeafccdcb1bfb7194d61fe133b7e6998f80ae579bc52af630e4925191

prlimit --as=235000000:235000000 -- python3 -I -B verify_pfr_f2.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_pfr_f2.py
```

Expected result:
- Exit code `0`, `2,879,530` exact integer/rational checks, `0` failures (`~11.9s`, peak RSS `81,076 KiB`).
- Verifies all six-variable certificates (`CERT2`, `CERT3`, `binary_data`), both four-copy obstructions, all polarization recursions (`48L`, `16L + 120`, `12L + 300`, `10L + 1500`, asymptotic `6L`), the uniform `44L` and Walsh-Hadamard asymptotic `(27/5)L` bounds, exact log-form lower bounds, and independent finite-law stress tests over $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and all 255 nonempty subsets and 16 subgroups of $\mathbb{F}_2^3$.

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
