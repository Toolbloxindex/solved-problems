# A Deterministic 17/10-Approximation for Prize-Collecting Steiner Tree

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25277850](https://doi.org/10.5281/zenodo.25277850); concept DOI [10.5281/zenodo.25277849](https://doi.org/10.5281/zenodo.25277849))
**Canonical research page:** [www.tomdco.com/research/pcst-17-10-approximation](https://www.tomdco.com/research/pcst-17-10-approximation)

## Summary

Proves a deterministic polynomial-time **`17/10 = 1.7000`**-approximation algorithm (and **`1699/1000 + epsilon`** for every fixed rational $\varepsilon > 0$) for rooted and unrooted Prize-Collecting Steiner Tree (PCST) with nonnegative rational edge costs and vertex penalties, smashing the strongest published bound (`1.7994`, Ahmadi, Gholami, Hajiaghayi, Jabbarzade, and Mahdavi, STOC 2024, `arXiv:2405.03792v1`) by **`0.0994`** using solely classical published Steiner tree primitives (Goemans-Williamson primal-dual growth, Borchers-Du bounded pieces, BGRS harmonic witnesses, and Traub-Zenklusen local search):

- **Nine prioritized GW runs + subset-valid Steiner terminal prices:** Constructs spanning trees $T_U$ and nonnegative vertex prices $\ell$ supported on $U \setminus \{r\}$ satisfying $c(T_U) \le p \sum_v \ell_v$ and simultaneously $\ell \cdot o \le c(O_U)$ for every rooted tree $O \ni r$.
- **Single-crossing moat charging & fixed 512-cell piecewise-constant threshold mixture:** Proves $Y_i(o) + Y_{i,\theta}^-(o) + J_\theta(o) \le 2 c(O)$ for every $i$, $\theta$, and rooted tree $O$, combining with an exact affine majorization certificate $D_z \le F_z(z)$ and $F_z(o) \le (1699/1000) f(O)$ and projected subgradient descent over $4 \times 10^8 n^4 + 1$ rounds while preserving polynomial bit complexity.
- **Strengthened LP integrality gap:** Proves integrality gap at most `1699/1000` for a strengthened projected-component relaxation (and `17/10` for a polynomial-size variant on the preprocessed instance), alongside the exact undirected cut-LP gap `2`.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_pcst.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `3e9059a9cb2ad4364f1332e587f5f121beae526b8a1190aff6bc4dd110ede75e`; `162,223` exact checks, `0` failures, `3.30s` / `3.38s` under `-O`, peak RSS `14.5 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_pcst.py
python3 -I -B -O verify_pcst.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
