# Stage 2 verification and replay

This is finite evidence for the written proof, not the source of the infinite theorem. From the campaign root, with an active PLAN:

```sh
sha256sum -c stage-2-evidence/SHA256SUMS
nice -n 10 python3 stage-2-evidence/check_small.py | diff -u stage-2-evidence/small-local.jsonl -
sha256sum -c data/SHA256SUMS
nice -n 10 python3 code/check_matching.py | diff -u data/matching.txt -
```

`check_small.py` constructs actual permutation groups, finds a presentation of each cyclic-index-two Sylow, enumerates all its subgroups, and scans group conjugation to identify representative classes and compute centralizers and normalizers. For the Mathieu group of order 720 it implements the semilinear projective-line action over $\mathbf F_9$: matrices of square determinant act linearly, and those of nonsquare determinant combine with Frobenius. This is $\operatorname{PGL}_2^*(9)=M_{10}$, rather than $\operatorname{PGL}_2(9)$ or the split field extension. All output is deterministic. For each local representative a row in `small-local.jsonl` is `[|P|,type,|N_G(P)|,|C_G(P)|,|K|,|L|,dims]`, with `type` recorded only for the Sylow, Klein-four and quaternion-eight representatives. The code checks orders of coset elements for the odd-order and non-2-group positive quotients; dimensions then use the principal reduction and $kS_3$ calculation in the proof. It does not compute the principal idempotent or global Brauer characters from scratch.

| Group | Sylow order | $c_2,c_4$ if semidihedral | Computed local dimensions | Check on global sizes |
|---|---:|---|---|---|
| $SD_{16},SD_{32},SD_{16}\times C_3$ | 16, 32, 16 | 2,2 in each | 1 in each | 1 by the 2-group or odd-complement calculation |
| $\mathrm{GL}_2(3)$ | 16 | 2,1 | 1,2 (from $S$ and $Q_8$) | 1,2, KLS Prop. 4.2 proof (the nontrivial simple of the principal block of $\mathrm{GL}_2(3)$) |
| $M_{10}$ | 16 | 1,2 | 1,2 (from $S$ and $V_4$) | 1,8, [Modular Atlas $A_6.2_3$, Block 1](https://www.math.rwth-aachen.de/~MOC/decomposition/tex/A6/A6.2_3mod2.pdf) |
| $\mathrm{PSL}_3(3)$ | 16 | 1,1 | 1,2,2 | 1,12,26, [Modular Atlas $L_3(3)$, Block 1](https://www.math.rwth-aachen.de/~MOC/decomposition/tex/L3(3)/L3(3)mod2.pdf) |
| $\mathrm{SL}_2(3),\mathrm{PSL}_2(3)$ | 8,4 | — | 1,1,1 in each | Tests matching of the local lists under the central quotient; no independent global computation |
| $\mathrm{SL}_2(7),\mathrm{PSL}_2(7)$ | 16,8 | — | 1,2,2 in each | 1,3,3 by [KL, Cor. 8.1(d)] for $\mathrm{PSL}_2(7)$ and the central-quotient calculation for $\mathrm{SL}_2(7)$ |
| $(C_4\times C_4)\rtimes C_3$ | 16 | — | 1,1,1 | Normal 2-subgroup gives quotient simple degrees all 1; the principal count is three by Sa Thm. 2(6) |

The Atlas also independently reports $(1,10,44)$ for [$M_{11}$, Block 1](https://www.math.rwth-aachen.de/~MOC/decomposition/tex/M11/M11mod2.pdf); no $M_{11}$ local enumeration was run. The finite model with odd normal $C_3$ checks a genuine nontrivial average (order $|K|=3$ at the Sylow), and the two central quotients test the $Q_8$ and $Q_{16}$ boundary cases. The homocyclic example includes a proper Klein four with outer quotient of order three but even $|K|$, so that proper class must not contribute. The old independent dihedral replay includes $q=7,9,17$ and is documented in [REDTEAM-1.md](../REDTEAM-1.md).

Run on CPython 3.14.4, x86_64 Intel i5-10400, one computational process at `nice -n 10`. The captured 11 examples took 1.83 s wall, 1.82 s CPU and 17,732 KiB peak RSS. No Lean, no human expert check and no independent stage-2 review yet. The new mathematical step requested for review is the group-to-global-count matching and the two invariance lemmas, not a larger range of sample computations.
