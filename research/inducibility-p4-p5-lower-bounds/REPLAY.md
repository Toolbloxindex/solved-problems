# Reproducibility Guide: `inducibility-p4-p5-lower-bounds`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_inducibility_p4.py
# Expected: 5ace73135dfc11592a281db419a0418fa3454e1d59c09da4e69bb41ac882d7a9

prlimit --as=235000000:235000000 -- python3 -I -B verify_inducibility_p4.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_inducibility_p4.py
```

Expected result:
- Exit code `0`, `64,643` exact integer/rational checks (44-vertex template quartet and middle-edge enumerations, $J(6,3)$ $P_5$/house count, exhaustive $2^{32}$ Kielak extension scan, Burnside enumeration of $12,346$ unlabelled 8-vertex graphs and $6,178$ complement orbits, order-8 upper certificate `5117/25000`, and exact integer Schur-complement obstruction at `4087/20000`), `0` failures (`~31s`, peak RSS `75 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
