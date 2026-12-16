# Independent Verification Replay

The bundled standalone Python 3 standard-library script `verify_positive_p_energy.py` (812 lines, zero floating-point arithmetic, zero true-divisions, zero `assert` statements) certifies every finite inequality, dual integral quadrature, Maclaurin path-cost envelope, $p \ge 3$ spectral-shift regime comparison, adversarial vertex deletion, exhaustive $n \le 6$ census, and Sturm-interval small-order non-bipartite classification in the paper.

## Cryptographic Checksums

- `paper.pdf`: `f5e7092a3ae1cd633c2e60e3e62b2e55029176bf97a494ef7c6a34b469bcf625`
- `verify_positive_p_energy.py`: `2bdfbf2a9ab4d8e17ad8dfb16b9520f9e6c4056c915f087b8149450f096399a3`

## Replay Command

Run in both standard mode and `-O` mode under a strict virtual-address-space cap:

```bash
prlimit --as=235000000:235000000 python3 verify_positive_p_energy.py
prlimit --as=235000000:235000000 python3 -O verify_positive_p_energy.py
```

## Recorded Independent Replay

- **Normal mode:** exit `0`, wall time `8.54s`, peak RSS `17.9 MiB`, output SHA-256 `2a15382df39d39b27ae437ba804079f69666e12f666e27a4f15ac0bdcfc98487`.
- **`-O` mode:** exit `0`, wall time `11.76s`, peak RSS `17.4 MiB`, byte-identical output SHA-256 `2a15382df39d39b27ae437ba804079f69666e12f666e27a4f15ac0bdcfc98487`.
- **Certified checks:** 22 dual integral rows (`2 <= d <= 319`, minimum margin `> 0.0579`), path-cost Maclaurin partial sums, $p \ge 3$ regime comparisons and 9 odd-block partitions, cycles through length 64, 2,113 adversarial vertex deletions, all 27,476 connected labelled graphs of orders $1 \le n \le 6$ across 11 exponents, 34 larger graphs through order 101 across 9 exponents, and the complete continuous non-bipartite minimizer classification on $p \in [2, 3]$ for all $3 \le n \le 9$.
