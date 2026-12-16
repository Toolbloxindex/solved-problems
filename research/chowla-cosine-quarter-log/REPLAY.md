# Reproduction Receipt: `chowla-cosine-quarter-log`

## Verifier Metadata

- **Script:** `verify_chowla_cosine.py` (583 lines, Python standard library `ast`, `collections`, `fractions`, `itertools`, `math`, and `pathlib` only; 0 floats, 0 true-divisions, 0 slash characters, 0 `assert` statements)
- **Script SHA-256:** `2f2b50e52d48b06449afe700b2d205e00968f051d381f54a3be7288547c4bbab`
- **Stdout SHA-256:** `e52b0531d1317a28215f676cc70a552d500d60b18ccab127bf4372faf8b1eedb`
- **Preprint PDF SHA-256:** `35f95fec911a6241e87c8d05caed621758f51c71a715dfc56e9acde4ab929c53`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_chowla_cosine.py
prlimit --as=235000000:235000000 python3 -O verify_chowla_cosine.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `5.76s`, peak RSS `20,844 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `5.73s`, peak RSS `20,948 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Lower-bound symbolic polynomial identities, symmetrized threshold sign checks, tail inequalities $p \le 2^{-19}$ and $t \le 1/384$, $2^{24}$-grid margins, and exact finite Haar path-law models.
2. Physical profile smoothing margins, weighted binary cutoff bounds, binomial expansion recursion, primitive-mode inclusion-exclusion projection, Chebyshev prime supply and exclusion budgets, CRT private-prime fixtures, and exact prime-square Gauss sums for $p \in \{3, 5, 7, 11\}$.
3. Entropy/partial-coloring discrepancy constants, unaliased Fejer interpolation ($2\mathcal{F}_{2N} - \mathcal{F}_N$), dyadic rounding margins, Sidon padding and disjoint dilation checks, Appendix template obstructions, all-cardinality exponents, and all `4,608` degree-8 Bernstein coefficients (with inverse power-basis conversion) for $S = \{1, 2, 4, 6, 7, 8\}$.
