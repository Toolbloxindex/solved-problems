# Reproducibility Guide: `poset-neighbors-above-0311`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_poset_neighbors_030.py
# Expected: 808be14b2fde501b518ffc697f614c121f663be4e59c83c212a67026aea7d6a4

prlimit --as=235000000:235000000 -- python3 -I -B verify_poset_neighbors_030.py
```

Expected result:
- Exit code `0`, `7,878,433` exact integer/rational checks, `0` failures (~20s, peak RSS `14,796 KiB`).
- Verifies all rational grid gap inequalities, the shifted ideal-weight displacement bound ($\le 0.967967 < 0.975$), all $63$ multivariate binomial-orthant prefix certificates ($1,549$ deadline orders, $2,016$ splits, $3,565$ positive leaves), and the complete $n \le 9$ census ($162,245$ retained reduced nonchains, $0$ counterexamples).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
