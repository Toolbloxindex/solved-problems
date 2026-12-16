# Reproduction Receipt: `rainbow-cycle-number-27-10`

## Verifier Metadata

- **Script:** `verify_rainbow_cycle.py` (317 lines, Python standard library `fractions`, `itertools`, and `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `4c97a2ce713f1cdb768f5b39fc3493f2176b41387e1f0b4d5fda56523ac5da9d`
- **Stdout SHA-256:** `ccd76b7b5102cc6105333a2189b17fd8919d84f79e1d779823d78a2264d50839`
- **Preprint PDF SHA-256:** `df5e770db02ec3fa9ebb3a5f889a37cee8762f3c4ab2b744fde4fb326c15a4c8`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_rainbow_cycle.py
prlimit --as=235000000:235000000 python3 -O verify_rainbow_cycle.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `2.59s`, peak RSS `13,128 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `2.66s`, peak RSS `13,164 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Degree-24 Taylor rational upper/lower bounds for $e^x$, conservative integral lower bound $J(e^{-27/10}) \ge 18406390447 / 2700000000000 > 68/10000$, uniform padding margins, and net linear saving $\ge 1/20000$.
2. Cyclic-shift lower-bound constructions for $1 \le d \le 6$ and failed-trial injection on all $4,096$ reversed-map systems for $k = 3$ with class sizes $(2, 2, 2)$.
3. Complete rooted-table enumerations proving $H(3) \ge 3$, $H(4) \ge 7$, $H(5) = 12$ (including all $24$ greedy permutation scans of `123412314231`), $H_p(5) = 13$, $H(6) \ge 18$ ($22$ tables and $28$ initialized extensions), and the overlap obstruction ($32 \to 62 \to 0$) proving $R(5) \le 6$ and $R(6) \le 7$.
