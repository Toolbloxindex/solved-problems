# Reproducibility Guide: `pcst-17-10-approximation`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ on 64-bit Linux (standard library only; zero external dependencies).

```bash
sha256sum verify_pcst.py
# Expected: 3e9059a9cb2ad4364f1332e587f5f121beae526b8a1190aff6bc4dd110ede75e

prlimit --as=235000000:235000000 -- python3 -I -B verify_pcst.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_pcst.py
```

Expected result:
- Exit code `0`, exact factors `Steiner 1387/1000`, `query 1699/1000`, `PCST 17/10`, threshold coefficient `70463/100000 < B < 70464/100000`, all seven canonical graph tests (`cycle3`, `cycle4`, `star6`, `star6/5`, `path`, `zero`, `star3/2`) checking exact OPT, primal/dual cut LP certificates, GW, subset pricing, attachment, single-crossing charging, affine certificate, and projected updates across all rooted trees, `162,223` checks, `0` failures (`~3.3s`, peak RSS `~14.5 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
