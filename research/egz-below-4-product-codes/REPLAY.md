# Exact Replay Instructions

## 1. Verify the Zero-Float Integer Certificate

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_egz_below4.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_egz_below4.py
```

Expected output includes:
- Exact rational `Gamma_{p, L}` base brackets for $q \in \{2, 3, 5, 7, 11, 13\}$
- `Petrov and product-code bounds for p=3` showing strict improvements for $n = 4..12$ (`29, 70, 191, 546, 1293, 3561, 10272, 24594, 67980`)
- `Exact rational and type certificates passed`
- `Lucas and cancellation tests passed`
- `Ring, slice, elementary symmetric and failure witnesses passed`
- `Hyperplane moment certificates and sharp ternary witnesses passed`
- `Hollow sets, copies, duals, product codes and component tests passed`
- `Logarithmic change of variables, weights and exact ranks passed`
- `Independent exact tiny thresholds and short-sum tests passed`
- `Constructive composite, non-homogeneous and prescribed-length chains passed`
- `Compressed line extraction and layer refinements passed on the full grid`
- `PASS: all finite certificates verified` (under 9 seconds, peak RSS ~25.9 MiB, byte-identical output in normal and `-O` modes)
- SHA-256 of `verify_egz_below4.py`: `8cc45a682bf901d52eab56543a6f9904b56d6426d19d6f94c295d26ea670b8b9`

## 2. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
