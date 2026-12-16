# Reproducibility Guide: `deterministic-submodular-matroid-4-9`

## 1. Exact Zero-Float Verification

Requires Python 3.10+ (standard library only; zero external dependencies).

```bash
sha256sum verify_submodular.py
# Expected: cd6682481854e9a9810e93a5168e0801d9f32d7847377d0fd48e6b0243de1b68

prlimit --as=235000000:235000000 -- python3 -I -B verify_submodular.py
prlimit --as=235000000:235000000 -- python3 -I -B -O verify_submodular.py
```

Expected result:
- Exit code `0`, `173,064` exact integer/rational checks (exact polynomial identities over $\mathbb{Q}[x]$ for lower/upper chain cancellation and reservation slack, fixed-count and duplicate-union coupling checks, $256$ integer SFM brute-force comparisons, $94$ finite matroid comparison and extended pipage rounding replays across uniform/partition/binary matroids, $288$-round projected trajectory replay, and exact rational verification of the October/November 2026 randomized $2\sqrt{3}-3$ and hardness $B \approx 0.47043868$ frontier constants), `0` failures (`~1.7s`, peak RSS `14.6 MiB`, identical under `-O`).

## 2. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
