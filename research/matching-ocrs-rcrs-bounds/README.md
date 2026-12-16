# Edge-Arrival Contention Resolution for Matchings: Random-Order Bounds 0.486 and 0.492, Stationary 0.379, and an Adversarial Ceiling Below 0.386

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25268086](https://doi.org/10.5281/zenodo.25268086); concept DOI [10.5281/zenodo.25268085](https://doi.org/10.5281/zenodo.25268085))
**Canonical research page:** [www.tomdco.com/research/matching-ocrs-rcrs-bounds](https://www.tomdco.com/research/matching-ocrs-rcrs-bounds)

## Summary

Establishes four universal edge-arrival online and random-order contention resolution (OCRS / RCRS) bounds for matching polytopes of finite simple graphs without vanishing-coordinate assumptions:

- **Random-order RCRS on general graphs (`243/500 = 0.486`):** polynomial edge attenuation + exact finite $1$-regularization + an exact deletion identity avoiding residual-graph independence assumptions + exact multivariate tensor Bernstein certification at degrees $(30, 40, 85)$ prove $c \ge 243/500 = 0.486$ under degree constraints alone ($+0.011964$ over MacRury-Ma-Grammel `0.474035`, closing `46.0%` of the remaining gap to `1/2`).
- **Random-order RCRS on triangle-free and bipartite graphs (`123/250 = 0.492`):** exact tensor Bernstein certification at degrees $(0, 120, 110)$ proves $c \ge 123/250 = 0.492$ on all finite simple triangle-free graphs ($+0.013017$ over MacRury-Ma-Grammel `0.478982`, closing `61.9%` of the gap to `1/2` while dropping the $C_5$-free assumption).
- **Stationary adversarial-order OCRS on triangle-free graphs (`379/1000 = 0.379`):** two-stage bootstrap of common-partner correlations in all induced subgraphs of the maximum-entropy Gibbs matching law yields a stationary `0.379`-selectable OCRS against oblivious and nonanticipating online adversaries under degree constraints alone ($+0.0125$ over `0.3665`, $+0.0300$ over `0.349`, strictly above the general stationary ceiling `0.374515`).
- **Unconditional finite bipartite adversarial impossibility (`< 193/500 = 0.386`):** an explicit finite simple bipartite instance in the full matching polytope with $K + 2$ layers ($K = 1000003$ prime) and a deterministic, fully disclosed $\mathbb{F}_K$-affine round schedule, certified via a 31-box exact integer de Casteljau Bernstein potential, proves every adversarial-order OCRS (without stationarity or concentration assumptions) has selectability strictly below `193/500 = 0.386` (improving Ma-MacRury-Nuti `0.389538` general and `0.392935` bipartite and narrowing the unrestricted bipartite gap to `[(3 - sqrt(5))/2, 0.386)`).

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_matching_ocrs.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `92b82856bc74484ddebd3a509b014252402f03a8a8268bab832fc8b1912b92cc`; `150,717` exact checks, `0` failures, `4.94s`, peak RSS `17.5 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_matching_ocrs.py
python3 -I -B -O verify_matching_ocrs.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
