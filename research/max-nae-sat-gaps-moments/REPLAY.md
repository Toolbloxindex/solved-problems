# Reproduction Receipt: `max-nae-sat-gaps-moments`

## Verifier Metadata

- **Script:** `verify_max_nae_sat.py` (482 lines, Python standard library `fractions`, `itertools`, and `math` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `1bf425039450fb74a21d740d93fdce4296e126020b337e024e4dded3a2d30391`
- **Stdout SHA-256:** `6bfa6fd28fdc33a20eaf8951600bf1e5ea3d6b43ce78f628c3c47abd2ac59f34`
- **Preprint PDF SHA-256:** `6ce834618abe60973b0e6a82d5b61bcdca9943d000cee39ff7ca2b8fb7837343`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_max_nae_sat.py
prlimit --as=235000000:235000000 python3 -O verify_max_nae_sat.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `127.95s`, peak RSS `16,304 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `127.84s`, peak RSS `16,176 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks

1. Machin rational $\pi$ bounds and exact degree-10/degree-9 polynomial Taylor integration certifying $s_* < (87177/100000) C$ for MAX NAE-$\{3,6\}$-SAT ($r = 1/3$, $C = 1$) and $s_* < (83929/100000) C$ for MAX NAE-$\{2,14\}$-SAT ($r = 5/7$).
2. Symbolic polynomial identity for the higher-moment curvature core $-p(p-3)/18$ across all even $p \ge 4$, plus the explicit rational interior curvature certificate $F_4''(1 - 2^{-8192}) < 0$ for the odd nondecreasing $p = 4$ witness.
3. Arcsine enclosure table (`16,385` exact integer entries at scale $S = 8192$), outward-rotation triple guarantee ($\ge 86305/100000$), and exhaustive `307,419`-box integer branch-and-bound certificate with conditional four-Gaussian interpolation and derivative pruning for satisfying quintuples, plus promise-loss allowance ($> 86303/100000$).
4. Degree-96 rational Taylor CDF table (`24,577` entries), equicorrelation majorants (`777` checks), and arity $3 \dots 15$ contrapositive deletion search certifying the partial ideal ratio $7741/10000$ (`> 0.774` after SDP/sampling discretization).
