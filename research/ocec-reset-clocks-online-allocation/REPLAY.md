# Reproduction Receipt: `ocec-reset-clocks-online-allocation`

## Verifier Metadata

- **Script:** `verify_ocec_bounds.py` (558 lines, Python standard library `ast`, `fractions`, `itertools`, `math`, and `pathlib` only; 0 float literals/conversions, 0 raw-integer true divisions, 0 `assert` statements; patched during independent audit so `transform(c)` checks all $j$-th Bernstein differences across all 23 rows)
- **Script SHA-256:** `ae146bb9ea71be46d391aba87bf3c4bdb18e3049928eb84bc7c7186a3b8e6a86`
- **Stdout SHA-256:** `0f06022d40cf19286fb5cc84ca8be82ff46321a995c7a8f607074e2bdcc8c469`
- **Preprint PDF SHA-256:** `1045a2d95abf9e1ec39bcfbe3ae76c91563d95dbcee36b1ee20217aa5a7e4a33`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_ocec_bounds.py
prlimit --as=235000000:235000000 python3 -O verify_ocec_bounds.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `49.78s`, peak RSS `76,624 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `50.46s`, peak RSS `76,356 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. `sanity`: `1,636` exact finite diagnostic checks (256 outcomes of 3-step dyadic reset clock orthant NA and submodular/supermodular comparisons, 7-cell first-priority covariances, and 5!-permutation two-resource races with discard).
2. `loads`: Exact alternating series brackets for $D, d$, tail integral `< 0.068`, outward-rounded grid bounds on $A_x(x)$ and $H_x(x)$ across all three thresholds $X \in \{0.06, 0.12, 0.18\}$ (step $1/40000$), switching-mass inequality $-K' \ge (7/2) K \implies C \ge 5 R$, and all independent, switch, and correlated quadratic branch tests certifying `<= 457/100 = 4.57`.
3. `display`: Degree-56 series for $J(z)$, $\rho > 55630187/10^8 + 10^{-18}$, and 401 $x$-nodes $\times$ 1,600 $z$-cells certifying $\nu T(x, \cdot) \ge 0$ with explicit interpolation and rounding budgets.
4. `derivative_bounds`, `aw_tail`, `aw_shape`, `small`, `large`: Exact Bernstein derivative bounds across all 23 rows and all 9 orders, 4th $x$-derivative majorant `< 15 * 10^6`, 510-cell cumulative $z^{7/10}$ invariant check, knot shape/monotonicity checks, small-bid dual tests, and 46 four-node cubic mass panels certifying `>= 13291/25000 = 0.53164`.
