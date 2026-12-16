# Exact Replay Instructions

## 1. Verify the Zero-Float Exact Certificate and Simulations

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_related_makespan.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_related_makespan.py
```

Expected output:
- `BCK minimum in 4.311070407001005 4.3110704070010052`
- `det runs 88`, `exact DP prefixes 596`, `paths 1336`, `seed-input pairs 99079191802150912`
- `checks 93535 failures 0` (under 6 seconds, peak RSS ~18.0 MiB)
- SHA-256 of `verify_related_makespan.py`: `240eb91c004246c46b3e8f0fc1d3f442725accc5b7d2c33a64a20fd713cc4a6e`

## 2. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
