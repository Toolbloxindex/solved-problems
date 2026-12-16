# A Deterministic 39/20-Approximation for Undirected Steiner Forest

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25280586](https://doi.org/10.5281/zenodo.25280586); concept DOI [10.5281/zenodo.25280585](https://doi.org/10.5281/zenodo.25280585))
**Canonical research page:** [www.tomdco.com/research/steiner-forest-39-20-approximation](https://www.tomdco.com/research/steiner-forest-39-20-approximation)

## Summary

Presents a self-contained deterministic polynomial-time **`39/20 = 1.95`**-approximation algorithm for the undirected Steiner Forest problem with nonnegative rational edge costs, relative to an integral optimal forest:

- **Major improvement over the 2025 frontier:** Improves the `1.994`-approximation of Gupta and Traub (`arXiv:2511.18460v1`, November 2025) by **`11/250 = 0.044`** (`> 8.3x` deeper below `2`) and the `(2 - 10^{-11})`-approximation of Ahmadi, Gholami, Hajiaghayi, Jabbarzade, and Mahdavi (FOCS 2025, `arXiv:2504.11398v1`) by `0.05`.
- **Adaptive closed-moat growth & two history-local profits:** Closed moats with live terminals grow only to the extent $\beta B_L + G_L + \rho A_L < p Y_L$. $G_L$ runs greedy density maximization on bounded-size Steiner trees ($K = 2^{190} + 1$, self-contained Borchers-Du splitting with overhead `96/95`, including growing closed moats in the rank function) paired with tight-edge replay and reverse deletion; $A_L$ runs chronological local-ratio packing of unions of demand-graph blocks spanning up to `29` separating moats (`1/floor(r/2)` guarantee) paired with a single recursive quotient call and exact subpath deletion repair.
- **Disjoint maximal-live-set optimal-tree charging & polynomial bit complexity:** Taking inclusion-maximal live terminal sets among uncrossed closed occurrences ($k_U = 0$) yields pairwise disjoint optimal-tree families even across nested absorptions of earlier inactive regions and exact separating telescoping $(k_U - j_U) + (j_U - 1) = k_U - 1$, yielding final excess coefficients `1.926 D`, `1.9425 Z`, and `0.5425 R <= 39/20`, with phase denominators dividing `4000^j`. No cut-LP integrality-gap claim is made, and the constant polynomial exponent $n^{O(K)}$ is theoretical.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_steiner_forest.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `a79e774a2563fb536edf7ab532e745d0188fb7a64c3bad40ec6e5ff11ba196dc`; `205,456` exact checks across `90` categories and `517` instances, `0` failures, `6.68s` / `6.49s` under `-O`, peak RSS `17.5 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_steiner_forest.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_steiner_forest.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
