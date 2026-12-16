# A 1.913-Competitive Randomized Online Algorithm for Makespan Minimization on Identical Machines

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25277658](https://doi.org/10.5281/zenodo.25277658); concept DOI [10.5281/zenodo.25277657](https://doi.org/10.5281/zenodo.25277657))
**Canonical research page:** [www.tomdco.com/research/randomized-online-makespan-1913](https://www.tomdco.com/research/randomized-online-makespan-1913)

## Summary

Breaks Susanne Albers's 24-year-old STOC 2002 upper bound (`1.916`) for non-preemptive randomized online makespan minimization on $m$ identical parallel machines against an oblivious adversary, and gives an explicit finite-rounding refinement of Jianan Lin's November 2026 lower bound:

- **Randomized upper bound `1913/1000 = 1.913` for all $m \ge 10{,}000$:** Improves Albers (STOC 2002, `1.916`) by `0.003` (nearly doubling the randomization advantage over Fleischer-Wahl `1.9201` and crossing Albers's noted `1.915` simple-bias barrier). Uses a `11/20` vs `9/20` mixture of two coordinated schedules where schedule $B$'s dynamic load cap couples to the sum of the largest $(1 - k)m$ loads in updated schedule $A$ (protecting earlier placements against later $\mathrm{OPT}$ growth), analyzed via a variable-omitted-excess potential $F_j$, synchronized critical-crossing charging of jobs crossing in $A$ without crossing in $B$, and a zero-float ODE interval cover (`188` direct + `88` joint outer intervals, `6,299` inner boxes).
- **Explicit finite-rounding lower bound for all $m \ge 10{,}000$:** Tunes Jianan Lin's November 2026 branching construction (`arXiv:2611.38209v1`, valid for $m \ge 10^8$) with rational parameters `U = 0.038228, V = 0.060663` and explicit rounding bounds to certify `R_m >= 9896104151/6250000000 - 1/m = 1.58337666416 - 1/m` for every $m \ge 10{,}000$.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_randomized_makespan.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `99cc0e98aaf8649b301cc6544553a39c4282ed2425d15e67971998852cc9c3a5`; `203,515` exact checks, `740` offline packing tests, `0` failures, `6.27s` / `6.32s` under `-O`, peak RSS `14.0 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_randomized_makespan.py
python3 -I -B -O verify_randomized_makespan.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
