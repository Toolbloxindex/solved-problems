# Reproducibility Guide: `online-allocation-barriers-adwords`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ on 64-bit Linux (standard library only; zero external dependencies).

```bash
sha256sum verify_edge_weighted_matching.py
# Expected: 49ad144ddf54b974debbbec3877d2736271dc3c649b4f6b87d708b4357a3cae4

prlimit --as=235000000:235000000 -- python3 -I -B verify_edge_weighted_matching.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_edge_weighted_matching.py
```

Expected result:
- Exit code `0`, 20-digit open bracket on the HPYZ potential constant `(0.55629786949622547654, 0.55629786949622547655)`, independent diffuse score ceiling `< 578437631/1000000000`, uniform sampled tournament ceilings `< 581/1000` (all $m \ge 2$) and `< 579017/1000000` ($m = 1000$), scalar total-mass OCS conversion ceiling `< 61531/100000`, exact Bellman and Ranking pathwise checks, minimum best-reply ratio `143/162` across `196` mixed two-stage games, and general-bid AdWords universal ceiling `< 78987/125000 = 0.631896` (finite witness `< 6319/10000` at $N = 2{,}900{,}000$), `356,194` checks, `0` failures (`~4.0s`, peak RSS `~16.5 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
