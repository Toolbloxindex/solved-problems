# A strict quarter bound for packing dijoins and tree-peeling strengthenings

Every finite unweighted digraph $D$ having a dicut with minimum directed cut size $\tau(D) \ge 4$ packs at least $\lfloor \tau(D)/4 \rfloor + 1$ pairwise arc-disjoint dijoins. In particular, $\tau(D) \ge 8$ implies $\nu(D) \ge 3$, improving the universal bound $\lceil \tau(D)/4 \rceil$ at every multiple of four and lowering the universal three-dijoin threshold from nine to eight.

The library formalizes all four main theorems (Theorems 1 to 4) and Corollary 2.1 of the manuscript end-to-end without `sorry` or `native_decide`. The six exported statements in [Solution.lean](Solution.lean) cover Theorem 1, Theorem 2(a), Theorem 2(c) with its infinite witness family $D_s$, Theorem 3(a)-(b), Theorem 4(a)-(b), and Theorem 4(c) ($D_{234}$). Theorem 2(b) and Corollary 2.1 are also proved in [TreePeeling.lean](WoodallStrictQuarter/TreePeeling.lean). This work improves linear lower bounds for Woodall's conjecture and does not resolve the full conjecture $\nu(D) = \tau(D)$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25404975](https://doi.org/10.5281/zenodo.25404975) · [Source Lean 4 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/woodall-strict-quarter-bound/verify/lean4) · [MIT license](LICENSE)

## Statements

A finite directed multigraph $D = (V, E, \mathrm{tail}, \mathrm{head})$ allows parallel arcs. A shore $S \subsetneq V$ is nonempty and proper; an ideal shore satisfies $d^-(S) = 0$; a dicut shore is an ideal shore with $d^+(S) > 0$. The minimum dicut size is $\tau(D)$ and the maximum number of pairwise arc-disjoint dijoins is $\nu(D)$, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `woodall_strict_quarter_bound` | Theorem 1: if $D$ has a dicut and $\tau(D) \ge 4$, then $\nu(D) \ge \lfloor \tau(D)/4 \rfloor + 1$. |
| `woodall_tree_peeling` | Theorem 2(a): if $H_0 \subseteq E$ meets every dicut in at least $k \ge 2$ arcs and contains $k - 1$ pairwise arc-disjoint spanning trees, then $H_0$ contains $k$ pairwise arc-disjoint dijoins. |
| `woodall_mixed_independent_set` | Theorem 2(c): if every dicut of $D$ has size at least $3$, $I \subseteq V$ is an independent set (no arc has both endpoints in $I$) whose vertices each satisfy $d^+(\{v\}) \ge 1$ and $d^-(\{v\}) \ge 1$, and $T_1 \subseteq E$ is a spanning tree containing every arc incident to $I$ such that $E \setminus T_1$ weakly connects all vertices of $V \setminus I$, then $D$ packs $3$ pairwise arc-disjoint dijoins. Also constructs for every $s \ge 2$ a 3-edge-connected witness family on $n = 3s + 1$ vertices and $5s + 1 < 2n - 2$ arcs having a dicut, $\tau(D) = \nu(D) = 3$, and no two arc-disjoint spanning trees. |
| `woodall_strength_and_connectivity_bounds` | Theorem 3: assuming $D$ has a dicut, (a) if $D$ is weakly connected with strength $\sigma(D) > 1$, then $\nu(D) \ge \lceil (\frac{1}{2} - \frac{1}{2\sigma(D)})\tau(D) \rceil$; and (b) if $D$ is $d$-edge-connected with $d \ge 4$, then $\nu(D) \ge \lfloor (\frac{1}{2} - \frac{1}{d})\tau(D) \rfloor + 1$. |
| `woodall_vertex_parity_and_circular_flow` | Theorem 4(a)-(b): for arbitrary nonnegative integer demands $j_R, j_B : 2^V \to \mathbb{N}$, there exists a single arc coloring $R \subseteq E$ meeting the red demand $|C^+(I) \cap R| \ge j_R(I)$ on every ideal shore $I$'s outgoing cut and the blue demand $|C^-(I^c) \cap (E \setminus R)| \ge j_B(I^c)$ on the complementary filter shore $I^c$'s incoming cut if and only if there exists a zero-sum integer vertex labeling $b : V \to \mathbb{Z}$ with $b(v) \equiv d(\{v\}) \pmod 2$ for every vertex $v$ satisfying the absolute cut bounds $|b(Z)| \le d(Z)$ for all $Z \subseteq V$ and both demand bounds $2 j_R(I) - d(I) \le b(I) \le d(I) - 2 j_B(I^c)$ for every ideal shore $I$; and if $D$ is 2-edge-connected, then $\alpha(D) = 1 - 2/\phi_c(D)$. |
| `woodall_tau7_barrier_D234` | Theorem 4(c): existence of a 234-vertex, 459-arc 3-edge-connected digraph with no nontrivial 3-edge cut, no two arc-disjoint spanning trees, a dicut, and $\tau(D) = \nu(D) = 7$, such that for every root $o \in V$ there exist nonnegative weights $m_R$ on ideal shores avoiding $o$ and $m_B$ on filter shores avoiding $o$ with combined shore weight $\sum_U m_R(U) + \sum_U m_B(U) = 144$, total edge weight $554$, and maximum off-tree weight (spanning-tree reserve) $282$, giving reserve ratio $282/144 = 47/24$. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the six proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [WoodallStrictQuarter](WoodallStrictQuarter.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-woodall-strict-quarter.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
