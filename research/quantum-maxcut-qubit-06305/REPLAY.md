# Reproducibility Guide: `quantum-maxcut-qubit-06305`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_quantum_maxcut.py
# Expected: 7c99ce639b9387082f574f1d256fb33e5667736f37af49f73cb0d07269478907

prlimit --as=235000000:235000000 -- python3 -I -B verify_quantum_maxcut.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_quantum_maxcut.py
```

Expected result:
- Exit code `0`, `235,846` exact integer/rational checks across `58,647` interval boxes and small-Hamiltonian simulations (`K2, K3, K4, P3, C4, star3, star4, star5, weighted`), `0` failures (`~1.7s`, peak RSS `16,600 KiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
