# Exact Replay Instructions

## 1. Verify the Zero-Float Integer Certificate

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_tetra_packing.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_tetra_packing.py
```

Expected output:
- `3 other pieces: 99 leaves, 10083 checks so far`
- `4 other pieces: 279 leaves, 87139 checks so far`
- `five around an edge 90 edge tests`, `icosahedral vertex 360 edge tests`, `slid dimer 36 edge tests`, `periodic crystal 72 edge tests`
- `Eight-body compression trials rejected: 375`
- `Empty fraction >= 1/500000`
- `194601 checks, 0 failures` (under 6 seconds, peak RSS ~27.3 MiB)
- SHA-256 of `verify_tetra_packing.py`: `141e1c8f2263cfb1c9bd4f09c64c57c206032fc59b8f011716e3e2ed934d0891`

## 2. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
