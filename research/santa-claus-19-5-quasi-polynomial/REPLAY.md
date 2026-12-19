# Exact-Rational Verification Replay

Requirements: Python 3.9 or newer (standard library only; zero external packages, zero solvers, zero floating-point operations).

## Run Full Verification Suite

```bash
bash verify/replay.sh
```

Measured runtime on a single thread (`nice -n 10`): **47.71 s** wall clock, **268 MiB** peak RSS.

## What `verify/replay.sh` Checks

1. **Zero-float and hygiene AST gate:** Parses all 13 Python modules under `verify/` and enforces `0` float literals, `0` `float` references, `0` em dashes, and `0` host-specific paths.
2. **Core `19/5` certificate, sharpness, search, gated tower, and batching obstructions (`verify/step2/`):**
   - `prices.py`: All 12 slopes, density bounds, `94` continuous edge polytope vertices (`12, 34, 39, 9` for `k = 1..4`, exact max `3`), `160` subadditivity vertices (exact max `0`), and Theorem 2 contradiction chains up to `k = 1000`.
   - `pairs.py`: Four-strand crossed-branch family (`4/259` at `t = 64`, free and contracted), `[1, 1, 1, 2]` selectable-pair non-submodularity, lazy-subset virtual-flip counterexample, and fixed disjoint triple compression rank collapse (`1/9`, `1/69`, `1/1413`).
   - `audit.py`: `upgrade.py` decision search and integer binary search across `500` planted starts, `2,463` exact brute-force optimum comparisons at `3801/1000 < 99/26`, `5,120` non-monotone binary-search patterns, exact `beta`-equality reuse, and zero-value items.
   - `gated.py`: Gated pivotal-priority reset towers `(3, 2)`, `(6, 2)`, and `(3, 3)` (`34,111` players, `522,735` items), verifying integral `3.9` witnesses, absence of pre-push pivots, and exact conversion/reset counts.
3. **Smooth `99/26` search, conditional `3.9`, and all-phase `13/4` barrier (`verify/step1/`):**
   - `tests.py`, `batch.py`, `pairs.py`, `caps.py`, `topology.py`, `tower.py`: Smooth `99/26` sparse-stack search, conditional `3.9` constants (`67/20000` vs `80040156023 / 10^15`), multi-phase stop-word enumeration up to `8` early phases (`1/4` excess), `h(x) = 2x/(1 + x)`, and exact homology of the 15-vertex triangle-pair graph (`b_1 = 12 -> 10 -> 8 -> 6`, `478/512` subsets).
4. **Independent clean-room verifier (`verify/verify_blind.py`):**
   - Independent cell-by-cell Gaussian-elimination LP vertex solver across all `127` sorted continuous cells (`23, 371, 1139, 755` vertices for `k = 1..4`), symbolic linear-form verification of Theorem 2 for all `k >= 1`, adversarial `upgrade.py` stress checks, and independent `F_2` homology verification.
