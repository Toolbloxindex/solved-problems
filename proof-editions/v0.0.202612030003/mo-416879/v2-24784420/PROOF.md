# A one-dimensional counterexample to compact generation for moderately increasing smooth functions

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/416879) (2022).

**Counterexample.** On $\mathbb R$, let $\mathcal O_M$ be the smooth functions whose derivatives have polynomial growth, with the topology from the seminorms $f\mapsto\|\phi f^{(j)}\|_\infty$ for Schwartz functions $\phi$ and derivative orders $j$. A separate growth bound may be used for each derivative. The norm is the essential supremum for Lebesgue measure, which equals the supremum for these continuous functions. In this topology $\mathcal O_M$ is not compactly generated.

## Proof

### A family that accumulates at zero

Take a smooth bump $\beta$ supported on $[-1/4,1/4]$ and equal to one near zero. For $r=k+1$ and integers $k\ge n\ge0$, let
$$
f_{n,k}(x)=r^{n+1}\beta(x-r)+r^{-n-1}\beta(rx)\frac{(rx)^{n+2}}{(n+2)!}.
$$
Every such function is smooth with compact support. Its value at $r$ is $r^{n+1}$, and its derivative of order $n+2$ at zero is $r$.

For fixed $n$ and $j\le n$, each term in $\|\phi f_{n,k}^{(j)}\|_\infty$ tends to zero as $k$ increases. On the distant bump the derivatives of the unscaled bump are bounded independently of $k$, and the Schwartz weight is $O(r^{-n-2})$ on its support. The term near zero has derivative bound $O(r^{j-n-1})$. Both bounds are $O(1/r)$ after incorporating the indicated weight. Given finitely many seminorm constraints around zero, first choose $n$ at least as large as their derivative orders, then take $k$ large. Thus zero belongs to the closure of the family. It is distinct from every member because each has positive value at its distant center.

### Compact sets meet the family in finitely many points

Each weighted seminorm is bounded on any compact set $K\subset\mathcal O_M$. For each fixed $n$, testing derivative order $n+2$ at the origin with a weight equal to one there bounds $k$ for the functions $f_{n,k}$ in $K$.

If the indices $n$ were unbounded in $K$, select members $f_{n_j,k_j}$ with $n_j\ge j$, with $k_j$ strictly increasing. This is possible because $k_j\ge n_j$. Write $r_j=k_j+1$. The disjoint bumps of the function
$$
\phi(x)=\sum_j r_j^{-j}\beta(x-r_j)
$$
give a Schwartz weight. For each polynomial power and derivative order the weighted derivative is bounded, because only one bump contributes at each point, all derivatives of a fixed bump are bounded, and $r_j^{-j}$ dominates each fixed power of $r_j$ in the tail. Yet
$$
\|\phi f_{n_j,k_j}\|_\infty\ge r_j^{n_j+1-j}\ge r_j,
$$
contradicting boundedness on $K$. Thus both indices are bounded over the family members in $K$, so the intersection is finite.

The seminorms separate points, so these finite intersections are closed in every compact subspace. The family itself fails to be closed because it accumulates at zero. Compact generation would make a set closed whenever its intersection with every compact subspace is closed, so it fails here.

## Lean statements

- `OMA.S_mo_416879.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-416879/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-416879/proof.lean).
