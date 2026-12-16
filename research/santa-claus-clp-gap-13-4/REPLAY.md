# Reproduction Receipt: `santa-claus-clp-gap-13-4`

## Verifier Metadata

- **Script:** `verify_santa_claus_gap.py` (401 lines, Python standard library `fractions`, `itertools`, and `functools` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `f52a2b2672af2277086ec90d10bc6fabc9e557f4a81c5c9d9bbe05bfec21bcc5`
- **Stdout SHA-256:** `dc83f4bd2fa1c97811925257fab92b80f10e01f4c7590a80e3fe6dcfeeaafeeb`
- **Preprint PDF SHA-256:** `4337710bce1dcb3918fa7aadf6450e4efc1925d5da69d9ef66b922beb213391c`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_santa_claus_gap.py
prlimit --as=235000000:235000000 python3 -O verify_santa_claus_gap.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `0.19s`, peak RSS `13,440 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `0.15s`, peak RSS `13,468 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Exact primal equality and Farkas dual optimality for the six-row factor-revealing pricing LP (`gap = 13/4`, strict gain `3/20` over `17/5`).
2. Piecewise-affine price inequalities across all `21` exact breakpoint subintervals (including both one-sided limits at the `x = 7/8` discontinuity), all `17` explosion and residual budgets, and all `6` cap-pair configuration deficit cases.
3. Exact rational-elimination homology and Meshulam edge inequality across all `1,100` labeled graphs through $5$ vertices, Aharoni-Berger-Meshulam incidence witnesses across `256` repeated-label subgraphs, Product Lemma checks across `191` eligible thin profiles among `838` profiles, exhaustive `64`-assignment check of the gap-`2` example, and `3,144` half-integral witnesses among `17,952` three-player instances.
