# Sharp Complex Zero-Free Regions and Finite Orbit Obstructions for the Bounded-Degree Hard-Core Model

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25266733](https://doi.org/10.5281/zenodo.25266733); concept DOI [10.5281/zenodo.25266732](https://doi.org/10.5281/zenodo.25266732))
**Canonical research page:** [www.tomdco.com/research/hardcore-zeros-polygons-18735](https://www.tomdco.com/research/hardcore-zeros-polygons-18735)

## Summary

Establishes sharp complex zero-free regions and matching finite-orbit obstructions for the independence polynomial (hard-core lattice gas partition function) $Z_G(\lambda)$ of finite simple graphs of maximum degree at most $\Delta \ge 3$, in the scaled fugacity $\Lambda = (\Delta - 1)\lambda$:

- **Universal closed right-half-plane semidisk (all $\Delta \ge 3$):** $|\Lambda| \le 3747/2000 = 1.8735$, $\operatorname{Re}\Lambda \ge 0$ ($+14.23\%$ over our Zenodo `25094688` record $41/25 = 1.64$, $+22.3\%$ over BCSV `1.5318`).
- **Matching $22$-step exact finite orbit obstruction:** rules out $r > 1873509/1000000$ for the limiting exponential map, pinning the supremal universal semidisk radius, the limiting right-half-plane semidisk, and the limiting imaginary intercept simultaneously inside $[1.873500,\, 1.873509]$ (ruling out radius $2$).
- **Fixed small-degree breakthroughs ($\Delta = 3, 4, 5, 6$):** raw closed right-half-plane and imaginary radii $447/200 = 2.235$ ($+35.45\%$), $77/75 \approx 1.0267$ ($+26.23\%$), $83/125 = 0.664$ ($+24.11\%$), and $49/100 = 0.49$ ($+22.50\%$), plus global polar regions strictly dominating prior envelopes across $[0, \pi]$.
- **Analytic structure:** linear-width complex sector $d|\lambda| \le C_d e^{-5t/6}$ up to every finite critical point $\lambda_c(\Delta)$; uniform finite-degree attainability of the exact Bencs-Buys-Peters limiting curve $G(t)$ on $[0, \pi/18]$; exact limiting boundary arc $R_\infty(t) = B(t)$ on $[105^\circ, 108^\circ]$ via a repelling three-cycle; tightened left-half-plane formula $N_d(\delta)$; polygonal ODE flow transfer $\dot{z} = -z^2$; multivariate zero-freeness within individual records; and tree universality proving worst-case zero sets coincide for general, triangle-free, and bipartite graphs.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_hardcore_zeros.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `1a911cd64609afb927084e586e600cd8303fc77dc5e9a184713636983b71785b`; `810,840` exact integer checks across `341` convex log polygons, `15` orbit obstructions, and `108` Rouche-certified actual roots on `12` test graphs, `0` failures, `~12s`, peak RSS `23.8 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_hardcore_zeros.py
python3 -I -B -O verify_hardcore_zeros.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
