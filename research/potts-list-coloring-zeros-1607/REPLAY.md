# Reproducibility Guide: `potts-list-coloring-zeros-1607`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_potts_counting.py
# Expected: 235486d07736e35ca735c91b0190d5fe3b1b3c057b171314a5e4b05252648559

prlimit --as=235000000:235000000 -- python3 -I -B verify_potts_counting.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_potts_counting.py
```

Expected result:
- Exit code `0`, `11,866` exact integer/rational checks (`perturbation_checks`, `general_envelope` on 100 subintervals of `[0, 1/3]` plus Taylor bounds, `triangle_envelope` 1,096 exact 2D boxes on `[0, 1] x [0, 1/8]`, `fixed` 3D box covers for `Delta = 3..8` general and `Delta = 7, 8` triangle-free, and `graph_checks` / `recursion_test` across `K_4, K_{3,3}`, Petersen, `C_4, C_5`), `0` failures (`~3.0s`, peak RSS `13.3 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
