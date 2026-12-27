# Chromatic and antiferromagnetic Potts zeros below 3.67(Δ - 1) and below 5.94 for subcubic graphs

For every finite simple graph $G$ of maximum degree $\Delta \ge 3$ and all real antiferromagnetic Potts edge weights $w_e \in [-1, 0]$, every complex zero of the partition function $Z_G(q, \mathbf{w})$ satisfies $|q| < 3.67(\Delta - 1)$, and $|q| < 3.65(\Delta - 1)$ if $G$ is triangle-free. For small degrees, $Z_G(q, \mathbf{w})$ is zero-free for $|q| \ge 5.94$ ($\Delta \le 3$, clearing the $|q| = 6$ threshold for all subcubic graphs), $|q| \ge 9.63$ ($\Delta \le 4$), $|q| \ge 13.32$ ($\Delta \le 5$), and $|q| \ge 16.99$ ($\Delta \le 6$).

The six exported statements cover every main result of the manuscript (Theorems 1 and 2 and Corollary 1) end-to-end without `sorry` or `native_decide`, including pure-kernel certification of all 216 phase-interval polygon bins, the exact second-order multiaffine recursion, the overlap-saving large-field extension, and the exterior extension.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25403100](https://doi.org/10.5281/zenodo.25403100) · [Source Lean 4 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/chromatic-zeros-below-367-cubic-594/verify/lean4) · [MIT license](LICENSE)

## Statements

For a finite simple graph $G = (V, E)$ with real antiferromagnetic weights $p_e = -w_e \in [0, 1]$, the multivariate Potts partition function is $Z_G(q) = \sum_{A \subseteq E} q^{k(V, A)} \prod_{e \in A} (-p_e)$, specializing to the chromatic polynomial when $p_e = 1$ on all edges. Let $p_* = \max_{e \in E} p_e$ and let $D$ be the weighted remaining-degree parameter, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `chromatic_zeros_weighted_general` | Theorem 1(i): if $q \neq 0$ and $|q| \ge (367/100) D$, then $Z_G(q) \neq 0$. |
| `chromatic_zeros_weighted_triangle_free` | Theorem 1(ii): if $G$ is triangle-free, $q \neq 0$, and $|q| \ge (365/100) \max(D, 6 p_*)$, then $Z_G(q) \neq 0$. |
| `chromatic_zeros_small_degree_bounds` | Theorem 2: $Z_G(q) \neq 0$ whenever $|q| \ge 297/50$ ($\Delta \le 3$), $|q| \ge 963/100$ ($\Delta \le 4$), $|q| \ge 333/25$ ($\Delta \le 5$), or $|q| \ge 1699/100$ ($\Delta \le 6$). |
| `chromatic_zeros_degree_general` | Corollary 1 (general): for $\Delta \ge 3$, every complex zero of $Z_G(q)$ satisfies $|q| < (367/100)(\Delta - 1)$. |
| `chromatic_zeros_degree_triangle_free` | Corollary 1 (triangle-free): for triangle-free $G$ with $\Delta \ge 3$, every complex zero of $Z_G(q)$ satisfies $|q| < (365/100)(\Delta - 1)$. |
| `chromatic_zeros_subcubic_six` | Corollary 1 (subcubic): for $\Delta \le 3$ and $|q| \ge 6$, $Z_G(q) \neq 0$. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the six proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [ChromaticZeros](ChromaticZeros.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-chromatic-zeros-367.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
