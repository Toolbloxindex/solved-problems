# A fourth-root upper bound for the Erdős-Szekeres problem

This Lean 4 formalization proves **Theorem 1** of [A Fourth-Root Upper Bound and Explicit All-Size Constants for the Erdős-Szekeres Convex Polygon Problem](https://doi.org/10.5281/zenodo.25132471), by [Tomás Correia](https://orcid.org/0009-0002-4052-0142). It covers Sections 1 to 4. The explicit cube-root bounds and finite-bracket results of Theorem 2 in Sections 5 to 9 are outside the scope of this project.

The Erdős-Szekeres number $\mathrm{ES}(n)$ is the least number of points in general position in the plane that guarantees a convex $n$-gon. The result gives $\mathrm{ES}(n) \le 2^{n+O(n^{1/4})}$.

## Statements

Let $P$ be a finite subset of $\mathbb R^2$ in general position, so no three distinct points are collinear. A subset $S$ is in convex position if each $p\in S$ lies outside the convex hull of $S\setminus\{p\}$. The Lean definition uses Mathlib's `convexHull ℝ`. For $x\ge 1$, write

$$
B(x) = x + 1200 x^{1/4} + 170000 \left\lceil \log_2(4x) \right\rceil^4.
$$

All three theorems are exported by [`Solution.lean`](Solution.lean). A convex $n$-gon means a subset of $P$ in convex position with exactly $n$ points.

| Lean theorem | Statement |
| --- | --- |
| `erdos_szekeres_fourth_root_log_bound` | If $P$ is nonempty and every subset in convex position has size at most an integer $\chi\ge 1$, then $\log_2 \#P \le B(\chi)$. |
| `erdos_szekeres_fourth_root_explicit` | For every integer $n\ge 3$, if $\#P \ge \lfloor 2^{B(n-1)}\rfloor + 1$, then $P$ contains a convex $n$-gon. |
| `erdos_szekeres_fourth_root_asymptotic` | There exists a real $C>0$ such that for every integer $n\ge 3$ and every such $P$, if $\#P \ge 2^{n+C n^{1/4}}$, then $P$ contains a convex $n$-gon. |

## Proof guide

The proof modules live in [`ErdosSzekeresFourthRoot/`](ErdosSzekeresFourthRoot/).

1. `Geometry` through `Reduction` order the points by a shear, construct cap and cup ranks, and use supporting lines to relate chains to convex position.
2. `Checkpoint` through `Forward` compress the rank paths and bound reconstruction errors by counting positive steps. `Width` through `Recursion` partition the paths at dyadic intervals.
3. `Fair` through `Dyadic` bound the range of a fair sign walk with a stopped hyperbolic cosine potential and combine finite exponential moments. `Profile` through `Accounting` sum the reconstruction costs over insertion masks and words.
4. `Parameters` through `Finish` prove the rounded stage estimates and the logarithmic bound. `Consequences` extracts subsets of exactly the prescribed size and bounds the fourth power of the logarithmic term uniformly by a multiple of the fourth root.

All averages are finite. The proof uses one uniform shift for both the split and rounding decisions at a node, adding their ambiguity counts. It takes $\sqrt{\chi}/100$ as the low-stage cutoff in place of the paper's $\chi^{3/8}$ and proves the corresponding estimates in Lean. The final bound retains both constants from Theorem 1.

## Build and verification

The project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[`Challenge.lean`](Challenge.lean) imports only Mathlib and contains the three statement templates required by the comparator. Their `by sorry` bodies are confined to that file. The solution and its proof library are independent of `Challenge` and contain no proof gaps.

To inspect the dependencies of the proofs, run the following in a Lean file in this project.

```lean
module
import Solution

#print axioms erdos_szekeres_fourth_root_log_bound
#print axioms erdos_szekeres_fourth_root_explicit
#print axioms erdos_szekeres_fourth_root_asymptotic
```

Each proof uses exactly `propext`, `Classical.choice`, and `Quot.sound`. The [comparator configuration](comparator-erdos-szekeres-fourth-root.json) lists the three declarations and these permitted axioms.

[MIT license](LICENSE)
