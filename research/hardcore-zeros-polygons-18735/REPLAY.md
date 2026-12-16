# Reproducibility Guide: `hardcore-zeros-polygons-18735`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_hardcore_zeros.py
# Expected: 1a911cd64609afb927084e586e600cd8303fc77dc5e9a184713636983b71785b

prlimit --as=235000000:235000000 -- python3 -I -B verify_hardcore_zeros.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_hardcore_zeros.py
```

Expected result:
- Exit code `0`, `810,840` exact integer checks across `286` shadow records, `55` bounded annular polygon records, `14` ray orbit obstructions plus the `22`-step imaginary/RHP obstruction at `1873509/1000000`, the `[105, 108]` degree limiting boundary arc, BCSV and single-disk dominance proofs, and `108` Rouche-certified actual roots on `12` test graphs, `0` failures (`~12s`, peak RSS `23.8 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
