# A strict 311/1000 balance bound for neighbors in expected rank order

For every finite nonchain poset $P$ and every nondecreasing expected-rank ordering $\sigma = (x_1, \dots, x_n)$ (under arbitrary tie breaking), some consecutive pair $(x_i, x_{i+1})$ has balance strictly greater than $311/1000 = 0.311$. The formalization also establishes the sharp threshold $N(P, \sigma) \ge 1/3$ for all finite nonchains of width two, height at most two, or size at most nine, together with equality witnesses at every size $n \ge 3$.

The five exported statements cover both main theorems (Theorem 1 and Theorem 2) of the manuscript end-to-end without `sorry` or `native_decide`, including self-contained proofs of the Alexandrov-Fenchel inequality, Kahn-Saks log-concavity, exponential spacing and marked insertion inequalities, shifted ideal-weight displacement bounds, all 63 multivariate binomial-orthant prefix certificates, and the complete $n \le 9$ census. This work establishes $N(P, \sigma) > 311/1000$ universally and $N(P, \sigma) \ge 1/3$ in the three exact classes; it does not resolve the full $1/3$-$2/3$ conjecture for arbitrary finite posets.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25421444](https://doi.org/10.5281/zenodo.25421444) · [Source Lean 4 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/poset-neighbors-above-0311/verify/lean4) · [MIT license](LICENSE)

## Statements

For a finite poset $P$, let $f : P \simeq \{1, \dots, |P|\}$ be a uniform random linear extension, $h_x = \mathbb{E}[f(x)]$ the expected rank of $x$, and $b_P(x, y) = \min\{\Pr(f(x) < f(y)), \Pr(f(y) < f(x))\}$. For any bijection $\sigma : \mathrm{Fin}\,|P| \simeq P$ with nondecreasing expected ranks, the neighbor balance is $N(P, \sigma) = \max_{1 \le i < |P|} b_P(\sigma_i, \sigma_{i+1})$ (and $0$ when $|P| \le 1$), as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `poset_neighbor_balance_gt_311` | Theorem 1: for every finite nonchain $P$ and every nondecreasing expected-rank ordering $\sigma$, $N(P, \sigma) > 311/1000$. |
| `poset_width_two_neighbor_ge_third` | Theorem 2 (width $\le 2$): for every finite nonchain of width at most two, $N(P, \sigma) \ge 1/3$. |
| `poset_height_le_two_neighbor_ge_third` | Theorem 2 (height $\le 2$): for every finite nonchain of height at most two, $N(P, \sigma) \ge 1/3$. |
| `poset_size_le_nine_neighbor_ge_third` | Theorem 2 ($|P| \le 9$): for every finite nonchain on at most nine elements, $N(P, \sigma) \ge 1/3$. |
| `poset_neighbor_sharpness_one_third` | Theorem 2 (sharpness): for every $n \ge 3$, there exists an $n$-element width-two nonchain (and height two at $n = 3$) with expected-rank ordering attaining $N(P, \sigma) = 1/3$. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [PosetNeighbors0311](PosetNeighbors0311.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-poset-neighbors-0311.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
