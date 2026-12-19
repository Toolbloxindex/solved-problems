# Four Row Types in Rota's Basis Conjecture: Rank-Four-Multiple Cores, Odd-Rank Regimes, and Universal Two-Fold Decompositions

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142))

## Overview

Rota's 1989 basis conjecture asks whether $n$ bases of a rank-$n$ matroid can be arranged as the rows of an $n \times n$ matrix whose columns are all bases. Building on matroid partition, symmetric basis exchange, and contraction testing, this paper develops a self-contained, computer-free framework for four basis types of multiplicities $p \ge q_0 \ge u \ge t > 0$ summing to $n$ in arbitrary finite matroids (allowing parallel elements and non-representable matroids).

Since every dominant profile ($2p \ge n$) reduces inductively to smaller ranks, calling $2p < n$ a *core*, we prove four main theorems:

1. **Theorem 1 (All cores of rank divisible by four, all-even profiles, and balanced squares):** Every core of rank $n = 4m \ge 8$ (all parities: all-even, mixed, and all-odd), every all-even profile in every even rank, and every balanced profile $(m, m, m, m)$ ($m \ge 2$, including all odd $m \ge 3$) satisfy Rota's basis conjecture.
2. **Theorem 2 (Even rank $2r$):** Every core with $p \ge u + t$ satisfies Rota's conjecture except possibly $(r - 1, r - 1, 1, 1)$ for odd $r$, which reduces to the width-$3$, rank-$6$ equal-quota problem on three bases and succeeds whenever those three bases admit a proper tight set (proved via a new self-contained rank-$5$ balanced three-basis theorem). Paired with even-$d$ nested-group criteria and an odd-$d$ three-group interval-rounding theorem (covering infinite all-odd families at $n \equiv 2 \pmod 4$, such as $(11j, 9j, 11j, 3j)$), Theorems 1 and 2 resolve $6{,}309/6{,}440$ ($98.0\%$) of all even-rank non-dominant cores through rank $60$.
3. **Theorem 3 (Odd rank $2r + 1$):** Integral-flow singleton selection resolves all cores with $p > u + t$ and $t + 1 + (r \bmod 2) \le u \le \lfloor r/2 \rfloor$; small-type grouping resolves infinite $u = t$ families such as $(5j - 3, 5j - 4, 3, 3)$; and probabilistic circuit confinement with an exact double-factorial bound proves $(2k, 2k - 1, 1, 1)$ for every $k \ge 2$ ($n = 4k + 1 \ge 9$). Together these resolve $3{,}966/6{,}360$ ($62.4\%$) of all odd-rank cores through rank $60$.
4. **Theorem 4 (Universal two-fold decomposition, scaled three-type classification, and exact obstructions):** Doubling every row decomposes every four-type profile in every finite matroid of every rank (even or odd) into $2n$ rainbow bases. We also classify all scaled three-type profiles (all positive triples except possibly $(1, 1, 2j + 1)$ at scale $\lambda > 1$) and exhibit three explicit matroid obstructions isolating why fixed-column, arbitrary pair-union, and arbitrary uniform-restriction shortcuts fail.

## Contents

- `paper.tex` / `paper.pdf`: 12-page standalone `amsart` manuscript (complete computer-free proofs).
- `verify/replay.sh`: One-command standalone zero-float, zero-solver Python 3.10+ verification suite (10 modules, including an independent clean-room matroid-oracle verifier across binary, graphic, parallel, $R_{10}$, and non-representable Vámos $V_8$ extensions).
- `REPLAY.md`: Step-by-step reproduction instructions.

## Reproducibility

```bash
bash verify/replay.sh
```

See `REPLAY.md` for details.
