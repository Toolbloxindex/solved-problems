# A Real Grothendieck Lower Bound Above 1.7745 via Degree-1 and Degree-2 Weighted Gaussian Projections

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Functional Analysis / Quantum Information  
**Edition:** Version 2.0 (19 December 2026; DOI `10.5281/zenodo.25424364`; Concept DOI: `10.5281/zenodo.25422848`; supersedes v1.0 `10.5281/zenodo.25422849`)  
**Paper:** [paper.pdf](paper.pdf) (4 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/grothendieck-real-17740](https://www.tomdco.com/research/grothendieck-real-17740)

## Summary

Proves for the unrestricted infinite-dimensional real Grothendieck constant (1953):

$$K_G^{\mathbb{R}} \ge \frac{1000000}{563539} > 1.774500078965253,$$

surpassing `1.7745`, improving Edition v1.0 (`62500/35231 > 1.774005847`) by `+0.000494232`, and improving Kawane's December 2026 archived lower bound (`10^15 / 563933885555270 = 1.773257514...`) by `39488555527000000/31779873793193130053 > 0.001242565`, closing **over 19.38%** of the open gap `[1.773258, 1.779666]`. Combines a degree-25 odd Hermite projection operator, complementary degree-1 and degree-2 weighted Gaussian projections, odd sign observable $b(Y)$, `44` fibre forms (`2,590` intervals, `1,960` unique Gaussian panels), `625` gap-free continuum rectangles covering `[0, 1] x [0, 2]`, and **`440,933` strictly positive rational Schur-complement pivots**.

## Verification

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Primary exact dyadic-interval verifier (`verify/certificate/replay.sh`, `H = 2^288`):** Exited `0` in `139.46 s` (`478,560 KiB` peak RSS); `440,933` positive pivots (min lower endpoint `~2.00e-10 > 0`); `21/21` adversarial mutations rejected.
- **Independent 100% exhaustive clean-room blind referee (`verify/verify_kg17745_blind.py`, `S = 2^320`):** Zero shared code; replayed all `1,960` panels, `44` forms, `2,590` intervals, `625` rectangles, and `440,933` pivots in `292.29 s` (`57,760 KiB` peak RSS); `8/8` negative controls rejected.

## Disclosure

AI mathematical reasoning tools assisted with operator optimization, discovery of the degree-1 and degree-2 weighted Gaussian projection inequalities, certificate construction, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted bound from external preprints is assumed. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
