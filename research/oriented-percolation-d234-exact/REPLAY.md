# Reproducibility Guide: `oriented-percolation-d234-exact`

## 1. Exact Integer Verification (All 6 Certificates)

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_oriented_percolation_d234.py
# Expected: 20945569eb5679674a42e9d2efb96c25d2713e861f03c11189f9cae14c434b6a

python3 -I -B verify_oriented_percolation_d234.py
```

Expected result:
- Exit code `0`, `ALL 6 CERTIFICATES VERIFIED: 0 FAILURES` (~412.5s on Linux).
- Enforces `RLIMIT_AS = RLIMIT_DATA = 240,000,000` bytes after parsing (`VmPeak ~ 111.8 MB`, peak RSS `~ 102.2 MiB`).
- Verifies SHA-256 digests of all 6 embedded binary witness blocks before decoding and checks all 6 exact rational inequalities via explicit `require(...)` calls.

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
