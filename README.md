# Exact braid-fusion positivity cone and TASEP limit for the multi-state ASEP

This formalization resolves Conjectures 1 and 2 of Chihiro Matsui (*Multi-state asymmetric simple exclusion processes*, *J. Stat. Phys.* 158(1), 158-191, 2015) for every spin parameter `l >= 1` and every real asymmetry parameter `q > 0`. It disproves Conjecture 1 for all `l >= 2` and `0 < q < 1`, establishes an exact Hecke braid-fusion identity uniformly for all `q > 0`, characterizes the exact `l`-dimensional simplicial positivity cone and its fused-braid extreme rays, proves `O(q^2)` convergence to the capacity-truncated multi-state TASEP limit (together with its mirror `q -> +infty` limit), and refutes Conjecture 2 independent controllability.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25065010](https://doi.org/10.5281/zenodo.25065010) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/matsui-multistate-asep-positivity-tasep/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `matsui_theorem1_disproof_conj1` | Theorem 1(b): for every `l >= 2`, `0 < q < 1`, and `gamma in (q^l, 1)`, the geometric family `c_r = gamma^(r - 1)` satisfies every inequality of Matsui Conjecture 1 while producing a strictly negative off-diagonal transition rate `(0, 2) <- (1, 1)`. |
| `matsui_theorem2_braid_fusion_identity` | Theorem 2: exact braid-fusion identity expressing `fusedBraid l m q` as an alternating `q`-binomial sum of fused Temperley-Lieb generators `fusedE l k q` for all `1 <= m <= l` and `q > 0`. |
| `matsui_theorem3_simplicial_positivity_cone` | Theorem 3: exact simplicial positivity cone equivalence (`IsMarkovGen` iff `L_top >= 0`, `IsStrictlyPosGen` iff `L_top > 0`) and extreme-ray decomposition for all `l >= 1` and `q > 0`. |
| `matsui_theorem4_tasep_limit_and_simplex` | Theorem 4(a)-(b): exact `O(q^2)` convergence as `q -> 0+` to `tasepLimitM`, sharp monotone simplex `a_1 >= ... >= a_l >= 0`, and refutation of Conjecture 2 controllability for all `l >= 3`. |
| `matsui_cor6_2_mirror_tasep` | Corollary 6.2: mirror `q -> +infty` convergence to the site-swapped rightward-hopping TASEP generator. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five main proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [MatsuiMultistateASEP](MatsuiMultistateASEP.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-matsui-multistate-asep-tasep.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
