# Sharp Second-Order Integrality-Gap Bounds for Metric Facility Location, Optimal Range Sampling, and Profile-Game Obstructions

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25345670](https://doi.org/10.5281/zenodo.25345670) (Concept DOI: `10.5281/zenodo.25345669`)
- **Portfolio Page:** [www.tomdco.com/research/metric-ufl-finite-gap-bounds](https://www.tomdco.com/research/metric-ufl-finite-gap-bounds)
- **Classification:** Flagship (Cross-Family Checked)

## Main Results

Sharpens the finite-size metric uncapacitated facility location (UFL) integrality-gap and deterministic approximability bounds of Hajiaghayi, Mahdian, and Mirrokni (`arXiv:2611.35229`, Nov 2026) and establishes exact minimax profile-game and JMS tree obstructions:

1. **General-Metric Quantitative Upper Bound (`> 69,000x` Sharper Constant):** Introducing an overlap-crediting probability-range sampler with a matching first-order obstruction under individual marginal caps, proves a deterministic polynomial-time approximation guarantee of `(alpha - 0.18 / (sqrt(m) + 7)) LP` for every `m >= 1` facilities, asymptotically `(alpha - (c_1 + o(1)) / sqrt(m)) LP` with `c_1 = u^2 sqrt(2 + u) / (1 + u) > 0.23000` (where `alpha = 1 + u ~ 1.4630555`, `u = 2 e^{-1-u}`), collapsing the second-order constant ratio from `2.16 x 10^7` down to `< 2.44`.
2. **Exact Second-Order Constant on Two Natural Infinite Classes:** Determines the exact expansion `alpha - (c_0 + o(1)) / sqrt(m)` with `c_0 = u sqrt(alpha) in (0.56009, 0.56010)` for bounded-distance-range metrics (`max_i d(i, j) <= 3 min_i d(i, j)`, matching `{1, 2, 3}`-metric lower bound and explicit `m = 4 x 10^8` witness in `(1.46302750, 1.46302751)`) and for instances admitting an equal-assignment-distance LP optimum.
3. **Continuous Profile-Game Certificates & Universal JMS Tree Obstruction:** Proves exact zero-subdivision Bernstein minimax windows in Shi Li's continuous profile game with extra rows and cost scaling (`(1.48790770, 1.48790771)`, `(1.48751088, 1.48751089)`, `(1.48750168, 1.48750169)`) and exhibits three explicit `420`-branch metric trees establishing a strict `1.48608` barrier even if every valid constant JMS Algorithm 2 bifactor pair is allowed.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_ufl_bounds.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_ufl_bounds.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `35`-line, `1,419`-byte stdout (SHA-256 `f734b4c1048c24c8174a8bb81bf46992ffcfe603cebc3ccd57320f84a05c3e2b`).
