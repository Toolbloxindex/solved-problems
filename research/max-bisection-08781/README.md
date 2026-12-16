# A Certified 0.8781 Approximation Algorithm for Weighted Max-Bisection via Zero-Sum Nonlinear Bias Interpolation

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25270356](https://doi.org/10.5281/zenodo.25270356); concept DOI [10.5281/zenodo.25270355](https://doi.org/10.5281/zenodo.25270355))
**Canonical research page:** [www.tomdco.com/research/max-bisection-08781](https://www.tomdco.com/research/max-bisection-08781)

## Summary

Establishes a randomized polynomial-time approximation algorithm for weighted Max-Bisection achieving expected cut weight at least `(8781/10000) OPT = 0.8781 OPT` on every finite undirected even-order graph with nonnegative edge weights:

- **Breaks the 13-year-old `0.8776` record:** improves Austrin, Benabbas, and Georgiou (SODA 2013 / TALG 2016) by `+0.0005`, closing more than `51.69%` of the remaining gap to Goemans-Williamson $\alpha_{\mathrm{GW}} \approx 0.8785672$ while respecting the Brakensiek-Huang-Potechin-Zwick (SODA 2026) decorrelated basic-SDP integrality gap below `0.87853`.
- **Zero-sum nonlinear bias interpolation:** a single instance-wide parameter $\lambda \in [0, 1]$ mixes two asymmetric piecewise-linear bias maps $F(u) = (399/500)u + h(u)$ and $-F(-u)$ so rounded Gaussian means sum to zero identically; concavity in $\lambda$ for $t \le 0$ reduces negative correlations to endpoints (`2,825` boxes), while log-concavity of $\exp(-a(z)^2/2)$ and Bernstein envelopes certify positive correlations (`17,373` boxes), all independently replayed in unscaled `Fraction` arithmetic at pointwise edge factor `1756201/2000000 = 0.8781005`.
- **Complete polynomial-time and structural package:** includes a self-contained rational Sherali-Adams/PSD conditioning solver, deterministic minimum-crossing-degree repair, finite-random-bits dyadic coupling, and an Ornstein-Uhlenbeck Borell semigroup proof showing no common-linear-mean mixture reaches `0.87385`.

## Files

- `paper.pdf`: Compiled 5-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_max_bisection.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `71f8cfc567d741f20965c0a8c85d3523510f9d894dd6a4322df1fc154225bcd7`; `165,381` exact checks, `0` failures, `3.72s`, peak RSS `17.0 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_max_bisection.py
python3 -I -B -O verify_max_bisection.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
