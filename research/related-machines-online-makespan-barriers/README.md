# Breaking the Berman-Charikar-Karpinski and Golden-Exponential Barriers for Online Makespan on Uniformly Related Machines

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25282992](https://doi.org/10.5281/zenodo.25282992); concept DOI [10.5281/zenodo.25282991](https://doi.org/10.5281/zenodo.25282991))
**Canonical research page:** [www.tomdco.com/research/related-machines-online-makespan-barriers](https://www.tomdco.com/research/related-machines-online-makespan-barriers)

## Summary

Establishes two strict qualitative competitive-ratio upper-bound improvements refuting the tightness of both analytical barriers for nonpreemptive online makespan minimization on uniformly related parallel machines ($Q \mid \mathrm{online} \mid C_{\max}$):

- **Breaking the 26-year Berman-Charikar-Karpinski randomized barrier:** Sampling `50` fair random bits once before jobs arrive, a two-price early/late threshold rule attains expected makespan `<= 4.3110704070008 OPT` against an oblivious adversary, strictly beating the Berman-Charikar-Karpinski (WADS 1997 / J. Algorithms 2000) optimal phase minimum `min_{b>1} (2b - 1)/ln b = 2 b_* in (4.3110704070010050, 4.3110704070010052)` by `> 2 x 10^{-13}` via an eight-round forced-job extraction and two-step fractional routing of early jobs.
- **Breaking the late-2026 golden-exponential deterministic barrier:** A speed-banded `4000`-machine modulo-10 guard-block algorithm achieves deterministic competitive ratio `<= floor(10^715 alpha)/10^715 - 10^{-711}`, strictly beating the concurrent late-2026 fractional-integration barrier `alpha = (2 + t_*) e^{t_*}` (`t_* = (sqrt(5) - 1)/2`, `approx. 4.857178136`) of Chen-Xiao (`arXiv:2611.38415v1`) and Karia-Stein (`arXiv:2612.17199v1`) by `>= 10^{-711}` by forcing two disjoint waves of large jobs (final and earlier jobs) per regular block.
- **Honest qualitative scope:** Both improvements are intentionally small (`> 2 x 10^{-13}` and `>= 10^{-711}`); neither crosses the rounded decimals `4.311` or `4.857178`, and no lower bound above `e` is claimed.

## Files

- `paper.pdf`: Compiled 5-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_related_makespan.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `240eb91c004246c46b3e8f0fc1d3f442725accc5b7d2c33a64a20fd713cc4a6e`; `93,535` exact checks, `0` failures, `5.71s` / `5.57s` under `-O`, peak RSS `18.0 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_related_makespan.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_related_makespan.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
