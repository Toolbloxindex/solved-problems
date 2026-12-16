# Reproduction Receipt: `reed-local-density-vu-coloring`

## Verifier Metadata

- **Script:** `verify_reed_local_density.py` (623 lines, Python standard library `fractions`, `functools`, `itertools`, and `math` only; 0 float literals/conversions, 0 `ast.Div` true divisions, 0 `assert` statements; runs 100% standalone in any directory)
- **Script SHA-256:** `58af1ede50a8913754de5d03a9df05f04c6ad2511dd9c7a554f1affcdc01855b`
- **Stdout SHA-256:** `fac7536e62adf56eab8d2e7d7bb557e4c35f6ef383f1cac69f00c86d8caa08a0`
- **Preprint PDF SHA-256:** `99963da6604e58ad12279e03dfb1f2a6a832effb91d1a381ce329431330881d2`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_reed_local_density.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_reed_local_density.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `2.94s`, peak RSS `14,468 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `2.95s`, peak RSS `14,444 KiB`.
- Byte-identical stdout across both runs (`12` lines, `717` bytes, `cmp` exit code `0`).

## Certified Checks (`0` failures)

1. Exact polynomial and rational Bernstein-basis positivity certificates for $A_0$, $A_1$ (degree-$9$ polynomial on $[0, 2/7]$), $C$, $L$, Taylor enclosure for $e^{-1}$, the Reed cubic supporting polynomial Eq. (6.4) at $z = 3661/25000$, exact endpoint margin $2921/266737500 > 10^{-5}$, sparse-end constants, Section 8 proposal-tail bounds Eq. (8.1), and Section 9 core permutation product `19.9134848 < 19.9988`.
2. Exhaustive inclusion-exclusion verification of outside-blocker splitting and both discrete priority witnesses across `3,297` labeled neighborhood trials ($n \le 5$, $k \in \{1, 2, 4\}$; strict splitting in `3,282` trials, positive second witness in `1,980`), plus `85` exact two-class split models through order $10^{18}$.
3. Exhaustive verification of the matching potential and padded density floor across all `33,867` labeled graphs on $1 \le n \le 6$ vertices (`90` vertex-critical graphs, `15,828` subset tests, `5,778` padded neighborhood tests), `3,304` cluster matching models (`67` with rich endpoints), `45` permutation forcing events (`7,128` surviving remote occurrences) on two cores of order `3`, and `7,593` pendant-clique extremal comparisons.
