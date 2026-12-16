# Reproduction Receipt: `minimum-latency-routing-bounds`

## Verifier Metadata

- **Script:** `verify_min_latency.py` (548 lines, Python standard library `ast`, `fractions`, `itertools`, and `pathlib` only; 0 float literals/conversions, 0 `ast.Div` true divisions, 0 `assert` statements; runs 100% standalone in any directory)
- **Script SHA-256:** `9b49c41583f48b6e2083e428b5658d1c3b450f4a1dc702260a4d996132a997e3`
- **Stdout SHA-256:** `9441a0ba4c04fb6e95ef0e2a9b363f9fe9d069736514992d82fd57b69844522a`
- **Preprint PDF SHA-256:** `e0a5bc39f88cc1b1c5c9bd6a3f9c53cee6b9881c12c9c8a779d7aca44607c078`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_min_latency.py
prlimit --as=235000000:235000000 python3 -O verify_min_latency.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `0.30s`, peak RSS `18,892 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `0.28s`, peak RSS `18,972 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Exact 52-term `2 atanh(z)` rational logarithm enclosures (tail `< 10^{-23}`) and root brackets for $\mu_*$ and Archer-Blasiak's `3.033956` constant.
2. `single`: Exact nonnegative dual-weight cancellation of $W, S, G, Q$ certifying single-vehicle `<= 3.5910997279 < 35911/10000 < mu_*` (even with optional `1 + 10^{-9}` distance-oracle rounding).
3. `fleet`: All four two-tree mixture cases and random cyclic cut dichotomy certifying common-depot `<= 7.1814078428 < 14363/2000 < 2 mu_*`.
4. `multiple`: 100,000-bin phase coupling, tail integral, and independent-offset bound certifying multi-depot `<= 8.1629485297 < 2041/250 < 8.4965`.
5. `stroll`: Symbolic verification of all four traversal probabilities (`31, 4, 18, 31` over `84`), slope credits, and `<= 2.9795867093 < 149/50 < 3 < 3.0339`.
6. Finite structural tests: metric splits across 5 fleet sizes, weighted moat growth/closure/overshoot, LP snapshots/virtual ends/redraws/phase lattice counts, and trim/retain + 96 enumerated stroll sequences.
