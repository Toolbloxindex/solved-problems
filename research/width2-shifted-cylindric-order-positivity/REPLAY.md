# Standalone Exact-Arithmetic Replay: `width2-shifted-cylindric-order-positivity`

This archive bundles the standalone pure-Python exact-arithmetic verifier `verify_order_positivity.py` for:

> Tomas Correia, *Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes, and Periodic Skew Diagrams* (17 December 2026).

## Verification Scope

`verify_order_positivity.py` uses only the Python standard library (`fractions`, `functools`, `itertools`, `math`, `random`), with:
- 0 floating-point or complex constants
- 0 raw-integer true-division (`/`) AST nodes
- 0 `assert` statements (so `-O` cannot skip any check)
- 0 external input files or network access

It certifies:
1. Dual-method verification of the 43-element width-two counterexample (`m = 21, k = 22`, `b_1 < a_16`, `b_15 < a_17`): board recurrence vs independent ideal-lattice multichain counts at `t = 0..43`, confirming `c_1 = -3005753/608359048206`, strict positivity of degrees `2..43`, and strict Ehrhart positivity of all 44 shifted coefficients.
2. Exact two-generator minimality through size 42 (`3,631,243` same-direction and `8,021,650` opposite-direction parameter states) and complete unrestricted width-two verification through size 17 (`1,337,220`, `6,227,730`, and `17,678,835` connected boards at sizes 15, 16, 17 plus all ordinal-sum products).
3. Exact Lagrange-interpolation certificates for the 8-cell (`c_1 = -1/840`, both presentations) and 16-cell (`c_1 = -1/3003`) cylindric boundary counterexamples, plus `c_1 = 193/30030` for FMP Figure 7 under the verbal rule.
4. Supplementary exact cross-checks across 378 shifted skew shapes, 375 ordinary periodic skew diagrams, FMP Figure 9, and 2,366 moving-column pair derivatives.

## Isolated Replay Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_order_positivity.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_order_positivity.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum verify_order_positivity.py out_normal.txt
```

## Reference SHA-256 Digests

- `verify_order_positivity.py`: `4842c1429e4b5c58cb87ab2b2a8b6282a9897bca58d6e4c1aecef87d8eeaaab7`
- Expected stdout (`25` lines, `1,851` bytes, exit code `0`, `0` bytes stderr, identical in normal and `-O` modes): `6515223c932f8394d49cd3f927bdcf1425ae954af9f6d2ac17e21847072c2976`
