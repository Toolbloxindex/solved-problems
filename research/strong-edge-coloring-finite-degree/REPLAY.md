# Reproduction Guide (`strong-edge-coloring-finite-degree`)

Every universal theorem in `paper.pdf` is proved analytically and self-containedly. All finite parameter checks ($6{,}154$ star-packing triples), all $195$ exact rational LLL interval bounds ($[34, \infty)$ general and $[39, \infty)$ bipartite), all constructive stress tests, and all exact Kempe-transfer witnesses are replayed in exact integer and `fractions.Fraction` arithmetic (zero floats, zero external solvers).

## Requirements

- Python 3.10+ (standard library only; zero third-party packages or solvers).
- Optional for PDF rebuild: `pdflatex` with standard TeX Live `amsart` packages.

## Quick Verification

```bash
bash verify/replay.sh
```

Expected runtime: ~35 seconds, under 30 MiB peak RSS.

## Verification Stages

1. **Zero-float AST gate:** Confirms zero float literals, zero `float` references, zero em dashes, zero triple hyphens, and zero non-portable paths across all 8 Python modules.
2. **Primary exact-rational and constructive suites (`verify/step2/` & `verify/step1/`):**
   - `packing.py`: Verifies all 6,154 parameter triples $(d, j, s)$ for $17 \le d \le 33$ (5,924 Test 1, 227 Test 2, 2 balanced odd-group cases at $d = 17, 20$, 1 six-pair case at $d = 18$ with all 5 load inequalities) and precoloring conflict caps.
   - `bound.py`: Certifies all 100 general bands ($[34, \infty)$, $\beta = 191/100$) and 95 bipartite bands ($[39, \infty)$, $\beta = 19/10$) ending in $[1216, \infty)$, plus order-statistic Taylor-17 lower bounds and crossover inequalities.
   - `checks.py` & `transfers.py`: Checks small-degree cut/clique/tree inequalities, direct neighborhood counts, the degree-moment inequality on all 32,768 labeled 6-vertex graphs, affine insertion endpoints, benchmark table arithmetic, and exact single-component Kempe transfer counts 6, 8, 10, 12.
   - `construct.py` (Step 2 & Step 1) & `verify.py` (Step 1): Constructively strong-colors 597,309 edges across 65,579 bipartite graphs (all 65,536 labeled $4 + 4$ bipartite graphs plus 43 larger instances) and 134 regular graphs, and checks 319,770 four-row label multisets.
3. **Independent clean-room verifier (`verify/verify_strong_edge_blind.py`):**
   - Independently re-implements exact bivariate polynomial integration for order-statistic moments, all 195 LLL bands and crossovers, all 6,154 star-packing checks, clean-room constructive algorithms and independent conflict oracles on 51 general graphs and 55 adversarial bipartite graphs, exact $2(d - 1)$ Kempe-transfer lower and upper bounds, and exhaustive $m = 4, s = 1$ overlap verification.
