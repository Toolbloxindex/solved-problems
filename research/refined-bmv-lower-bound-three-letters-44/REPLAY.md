# Standalone Exact-Arithmetic Replay: `refined-bmv-lower-bound-three-letters-44`

This archive bundles the standalone pure-Python exact-arithmetic verifier `verify_bmv_lower.py` for:

> Tomas Correia, *The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees and Bidegree (4,4) in Every Dimension* (17 December 2026).

## Verification Scope

`verify_bmv_lower.py` uses only the Python standard library (`fractions`, `itertools`, `math`), with:
- 0 floating-point or complex constants
- 0 raw-integer true-division (`/`) AST nodes
- 0 `assert` statements (so `-O` cannot skip any check)
- 0 external input files or network access

It certifies all exact algebraic and finite polynomial steps of Theorem 1 and Corollary 1.1:
1. Exact `(3, 3)` Cauchy kernel factorization and Vandermonde cyclic cancellation.
2. Exact `(4, 4)` `5 x 5` Gram matrix leading minors `[6, 23, 204, 364, 264]` and all 84 degree-6 monomial coefficients.
3. Uniform formal Laurent-polynomial verification in `(p, s, e, t, f)` of the general three-letter splitting, upper-anchor derivatives and jumps, lower-anchor congruences and jumps, complete `U_0`/`U_1` coefficient tables, `D_*(w)` square completion, and `U_2` factorization.
4. Exact integer verification of the degree-12 Taylor certificate and all three nonnegativity charts (`minima = [0, 3253916228700, 136963123500]`).
5. Supplementary exact checks on 32 positive rational kernel minors, 40 direct splits, rank-deficient and complex witnesses across 10 bidegrees, and 40 exact finite equal-count probes.

## Isolated Replay Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_bmv_lower.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_bmv_lower.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum verify_bmv_lower.py out_normal.txt
```

## Reference SHA-256 Digests

- `verify_bmv_lower.py`: `6cf6bccd90425df31bcc5ff5e0982a6cdd87b726fdd7ab6a2a585db1a08a0933`
- Expected stdout (`16` lines, `961` bytes, exit code `0`, `0` bytes stderr, identical in normal and `-O` modes): `a03f1f9ae253349e451a3eb3a49f631d035ac1a8a625615737be85e841162f10`
