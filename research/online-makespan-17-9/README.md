# A Deterministic 17/9 Lower Bound for Online Makespan Scheduling

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25273497](https://doi.org/10.5281/zenodo.25273497); concept DOI [10.5281/zenodo.25273496](https://doi.org/10.5281/zenodo.25273496))
**Canonical research page:** [www.tomdco.com/research/online-makespan-17-9](https://www.tomdco.com/research/online-makespan-17-9)

## Summary

Proves an exact rational deterministic lower bound of `17/9 = 1.8888...` for online makespan scheduling on $m$ identical parallel machines without floating-point arithmetic:

- **Universal asymptotic and semigroup lower bound (`17/9`):** For every $m \ge 231{,}532$ and every positive integer linear combination of $\mathcal{B} = \{4600, 5001, 5013, 8192\}$ (including $m = 8192$), every deterministic online algorithm has competitive ratio at least `17/9`, establishing $\liminf_{m \to \infty} D_m \ge 17/9$ (even with an arbitrary fixed additive constant).
- **Explicit finite prefix bound:** For every integer $N \ge 24$ and every such $m$, a prescribed list of at most $(7N + 7)m + 1$ positive rational jobs forces online makespan at least $(17/9 - 1/N^2)\,\mathrm{OPT}$ on some nonempty prefix.
- **Improvement over prior frontier:** Surpasses the previous strongest deterministic lower bound (`1.887111` at $m = 8192$, Xiao and Tan, `arXiv:2611.32565`, 24 November 2026) by `16001/9000000 > 0.001777` (and Rudin's `1.880` by `2/225 = 0.00888...`), and upgrades a single-machine-count $\limsup$ bound to a universal $\liminf$ bound across all $m \ge 231{,}532$.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_makespan.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `d3c7b2281e281f29e71c469c94230fdd9fd34776904903e7149bbf3a0331f549`; `2,996` exact integer packings across all four blocks, Frobenius coverage through `236,131`, recurrence trajectory checks, and small-machine state-space replays; `23,807,593` exact checks, `0` failures, `14.5s`, peak RSS `17.1 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_makespan.py
python3 -I -B -O verify_makespan.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
