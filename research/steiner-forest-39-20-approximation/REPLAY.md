# Reproducibility and Replay Guide (`steiner-forest-39-20-approximation`)

## Exact Zero-Float Verification

```bash
sha256sum verify_steiner_forest.py
# Expected: a79e774a2563fb536edf7ab532e745d0188fb7a64c3bad40ec6e5ff11ba196dc

prlimit --as=235000000:235000000 python3 -I -B verify_steiner_forest.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_steiner_forest.py
```

Expected output: `205456 checks across 90 categories | 0 failures`, peak RSS `~17.5 MiB`, wall time `~6.5s`.

## PDF Compilation

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
