# Improved Approximation Algorithms and a 2.98 Path-Configuration Integrality Gap for Metric Minimum Latency

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25302559`](https://doi.org/10.5281/zenodo.25302559) (Concept DOI: `10.5281/zenodo.25302558`)
- **Canonical Research Page:** [tomdco.com/research/minimum-latency-routing-bounds](https://www.tomdco.com/research/minimum-latency-routing-bounds)
- **Domain:** Computer Science (`68W25 Approximation algorithms`, `cs.DS`)

## Summary

Establishes four unconditional improvements for the symmetric metric Minimum Latency Problem (Traveling Repairman Problem) on arbitrary finite undirected metric spaces:

1. **Single-vehicle general-metric MLP (`35911/10000 = 3.5911`, deterministic poly-time):** Strictly breaks the 23-year-old FOCS 2003 barrier $\mu_* = 3.591121476668622\ldots$ (unique root of $\mu \ln \mu = \mu + 1$, Chaudhuri, Godfrey, Rao, and Talwar 2003; Post and Swamy 2015) with certified upper bound `<= 3.5910997279` including all grid and rounding losses (no additive $\varepsilon$), combining a hard-budget bounded-tree path oracle (adapting the moat-growth, closure, and single-vertex size-interpolation technique of Gholami et al., `arXiv:2612.22839`, to prescribed path endpoints and arbitrary rewards) with an augmented snapshot LP comparing far open-spine traversals against discounted difference draws and stage skipping.
2. **Common-depot $k$-vehicle MLP (`14363/2000 = 7.1815`, deterministic poly-time):** Completely independent algorithm breaking Post and Swamy's 11-year-old SODA 2015 barrier $2\mu_* = 7.18224295\ldots$ (`<= 7.1814078428`) by surcharging edge portions in a thin outer annulus $(1 - \eta) s$ ($\eta = 1/100$, $\lambda = 1/50$) and cutting a doubled prize-collecting out-tree cyclically into $k$ intervals at a uniform random offset.
3. **Arbitrary-depot $k$-vehicle MLP (`2041/250 = 8.164`, deterministic poly-time):** Smashes Post and Swamy's 11-year-old SODA 2015 record `8.4965` by more than `0.333` (`<= 8.1629485297`) by assigning independent logarithmic phase offsets to distinct vehicles, proved via Chebyshev positive association, $p_i$-power concavity, weighted AM-GM, and 100,000-bin deterministic phase derandomization.
4. **Single-vehicle path configuration LP `(LP2P)` integrality gap (`149/50 = 2.98`, existential):** Smashes Archer and Blasiak's 16-year-old SODA 2010 bound ($\approx 3.033956$) and crosses the barrier `3` (`<= 2.9795867093`) via backwards non-nesting suffix trimming/retention and a four-branch stationary traversal law (`31/84, 4/84, 18/84, 31/84`).

## Contents

- `paper.pdf`: Typeset standalone preprint (8 pages, `amsart`, SHA-256 `e0a5bc39f88cc1b1c5c9bd6a3f9c53cee6b9881c12c9c8a779d7aca44607c078`).
- `paper.tex`: Complete LaTeX source.
- `verify_min_latency.py`: Standalone exact integer/rational Python verifier (548 lines, stdlib only; 0 floats, 0 raw-integer true divisions, 0 asserts; SHA-256 `9b49c41583f48b6e2083e428b5658d1c3b450f4a1dc702260a4d996132a997e3`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
