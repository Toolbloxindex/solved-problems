# Structural Ceilings for Correlated-Score Online Matching and a 0.631896 Upper Bound for General-Bid AdWords

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25277037](https://doi.org/10.5281/zenodo.25277037); concept DOI [10.5281/zenodo.25277036](https://doi.org/10.5281/zenodo.25277036))
**Canonical research page:** [www.tomdco.com/research/online-allocation-barriers-adwords](https://www.tomdco.com/research/online-allocation-barriers-adwords)

## Summary

Establishes exact zero-float certified structural impossibility ceilings for the two November 2026 online edge-weighted matching paradigms, scalar OCS and Yao-adversary obstructions, and a sharper quantitative universal upper bound for general-bid online budgeted allocation (AdWords):

- **Independent diffuse score / OCEC ceiling (`< 0.578438`):** Via opponent decoupling, a two-horizon discounted surrogate coverage inequality, and a forced-alive exponential-lifetime martingale pricing identity, proves on unit-weight upper-triangular graphs that every independent per-vertex score algorithm with diffuse marginals (including every Online Correlated Exponential Clock generator of Huang, Patton, Yang, and Zhao, `arXiv:2611.11133`, regardless of private-state dimension or temporal memory) has competitive ratio strictly below `578437631/10^9 < 0.578438`.
- **Uniform sampled tournament ceiling (`< 0.581` / `< 0.579017`):** Proves every fixed-size $m$-candidate uniform sampled tournament with equal singleton laws (including the ideal Farhadi and Hajiaghayi framework, `arXiv:2611.06896`) has competitive ratio strictly below `581/1000 = 0.581` for all $m \ge 2$ and strictly below `579017/10^6` at $m = 1000$.
- **Scalar OCS & Yao-adversary obstructions:** Certifies `< 61531/100000 = 0.61531` for any Blanc-Charikar total-mass scalar OCS conversion, and proves exact `1 - 1/e` best-response obstructions for two-stage mixed-block plus hidden-triangular-suffix and arbitrary-weight nested/splitting-support instances (explicitly noting that the unrestricted edge-weighted free-disposal matching gap remains open).
- **Universal general-bid AdWords upper bound (`< 0.631896`):** Refines Panigrahi and Zhang (`arXiv:2610.41136`, `1 - 1/e - 1/(4320e)`) with a three-slope piecewise-linear potential, certifying a universal randomized upper bound strictly below `78987/125000 = 0.631896` (`> 2.64x` deeper below `1 - 1/e`) and an explicit finite witness at $N = 2{,}900{,}000$ advertisers strictly below `6319/10000 = 0.6319`.

## Files

- `paper.pdf`: Compiled 9-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_edge_weighted_matching.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `49ad144ddf54b974debbbec3877d2736271dc3c649b4f6b87d708b4357a3cae4`; `356,194` exact checks, `0` failures, `4.00s` / `4.17s` under `-O`, peak RSS `16.5 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_edge_weighted_matching.py
python3 -I -B -O verify_edge_weighted_matching.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
