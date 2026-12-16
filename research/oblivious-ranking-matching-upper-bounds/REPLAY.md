# Reproducibility Guide: `oblivious-ranking-matching-upper-bounds`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_online_matching.py
# Expected: dbbd7846f09a37e9eb049b583fa9b0154e51dbaece0870e0f405853d84267808

prlimit --as=235000000:235000000 -- python3 -I -B verify_online_matching.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_online_matching.py
```

Expected result:
- Exit code `0`, `1,891,817` exact integer/rational checks (5-row rational LP dual and finite first-moment certificate `< 7501/10000` on $B_{20000^8}$; uniform tail inequalities for $m \ge 1000$; `100,000`-knot exact integer comparison certificate `< 14471/20000 = 0.72355`; exhaustive probe/permutation simulations on $B_1, B_2$ and three-block sizes `(1,1), (1,2), (2,1)`; exact subset DPs on $B_1..B_4$; and Ranking enumeration on $H_6$), `0` failures (`~7.1s`, peak RSS `37.8 MiB`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
