# Sharp 3/4 Fixed-Order Oblivious Matching and Sub-0.72355 Random-Order Ranking Upper Bounds

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25271692](https://doi.org/10.5281/zenodo.25271692); concept DOI [10.5281/zenodo.25271691](https://doi.org/10.5281/zenodo.25271691))
**Canonical research page:** [www.tomdco.com/research/oblivious-ranking-matching-upper-bounds](https://www.tomdco.com/research/oblivious-ranking-matching-upper-bounds)

## Summary

Proves two finite competitive-ratio upper bounds for randomized greedy matching without fluid-limit assumptions or floating-point arithmetic:

- **Sharp `3/4 = 0.75` universal upper bound for fixed-order oblivious matching:** every distribution over deterministic edge probe orders has worst-case competitive ratio at most `3/4` already on unweighted bipartite graphs with a perfect matching (and hence edge-weighted bipartite and general graphs), with an explicit finite hidden-label bipartite bomb $B_n$ ($n = 20000^8$) certifying ratio `< 7501/10000` (improving FOCS 2025 `0.7961` bipartite by `-0.0461` and `91/120` general by `-1/120`, noting adaptive probing remains outside this proof). Moreover, Ranking attains $3/4 - O(n^{-1/8})$ on $B_n$, proving $3/4$ is sharp on this family.
- **Finite `< 14471/20000 = 0.72355` upper bound for random-order bipartite Ranking:** on an explicit finite three-block graph ($n = 3 \cdot 10^{98}$, middle ratio $5/3$), exact transpose equivalence, finite prefix counts, uniform grid discrepancy, and a $100{,}000$-knot integer sandwich comparison prove expected ratio $\le 14470984580521312058867430099441403776737789 / (2 \cdot 10^{43}) < 0.72355$, smashing the 15-year-old theoretical record `0.727` of Karande, Mehta, and Tripathi and rigorously certifying below the `0.724` experimental benchmark.

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_online_matching.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `dbbd7846f09a37e9eb049b583fa9b0154e51dbaece0870e0f405853d84267808`; `1,891,817` exact checks, `0` failures, `7.10s`, peak RSS `37.8 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_online_matching.py
python3 -I -B -O verify_online_matching.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
