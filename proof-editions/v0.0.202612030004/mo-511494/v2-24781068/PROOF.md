# A counterexample to mutually farthest boundary sets at every size

## Source and exact scope

Nandakumar R asked whether, for every integer $k\ge4$, some three-dimensional convex body has $k$ boundary points each of which is farthest from every other point of the set. Here a convex body is a compact convex subset of $\mathbb R^3$ with nonempty interior. The distance $d_{\partial C}$ is the infimum of Euclidean lengths of continuous boundary paths, taken in the extended nonnegative reals. Ties are allowed. [MathOverflow 511494 (2026)](https://mathoverflow.net/questions/511494).

**Counterexample.** There is an integer $k\ge4$ such that no convex body $C\subset\mathbb R^3$ has a set $S\subset\partial C$ of $k$ distinct points satisfying
$$
d_{\partial C}(p,z)\le d_{\partial C}(p,q)
\qquad (p,q\in S,\ p\ne q,\ z\in\partial C).
$$

## Proof

By compactness cover the closed radius-$2$ ball about the origin in $\mathbb R^3$ by finitely many open balls of radius $1/8$. Fix a cover with $N$ centers and take $k=N+4$.

For $x$ outside a convex body $C$, a nearest point $u\in C$ exists by compactness and lies on the boundary, since an interior minimizer could be moved toward $x$. Convexity gives $\langle x-u,z-u\rangle\le0$ for every $z\in C$: compare squared distances along the segment from $u$ to $z$ and take the right derivative at its start. Conversely, the inequality implies minimality by expanding $\|x-z\|^2$. If $u,v$ are nearest points to $x,y$, respectively, the inequalities with $z=v$ and $z=u$ give
$$
\|u-v\|^2\le\langle x-y,u-v\rangle\le\|x-y\|\,\|u-v\|.
$$
Taking $x=y$ gives uniqueness. The same bound shows that the nearest-point map $P:\mathbb R^3\setminus C\to\partial C$ is $1$-Lipschitz. A segment $[x,y]$ outside $C$ therefore projects to a continuous boundary path of length at most $\|x-y\|$, by the same estimate on every ordered partition.

Suppose $C,S$ satisfy the farthest-point condition for this $k$. Fix $a\in S$, choose $b\in S$ maximizing $\|b-a\|$, and put $R=\|b-a\|>0$. At each $p\in S$, separate the open convex interior of $C$ from $p$ by a supporting linear functional. The closure of that interior is $C$, so the inequality extends to $C$. Normalize its representing vector to a unit vector $n_p$ with $\langle n_p,z-p\rangle\le0$ on $C$. By the nearest-point criterion, $x_p=p+Rn_p$ has distance $R$ from $C$ and projects to $p$.

The vectors $(x_p-a)/R$ have norm at most $2$, since $\|x_p-p\|=R$ and $\|p-a\|\le R$. Assign each vector to a cover ball containing it. Since $k>N$, distinct $p,q\in S$ get the same ball, so $\|x_p-x_q\|<R/4$. The whole segment between their lifts is outside $C$ because each point on it is within distance less than $R$ of $x_p$. Projecting gives $d_{\partial C}(p,q)\le\|x_p-x_q\|<R/4$.

Every boundary path has length at least the Euclidean distance of its endpoints. Using the farthest-point condition at $p$ with $z=a,b$ shows that both $\|p-a\|$ and $\|p-b\|$ are less than $R/4$. The triangle inequality would give $R=\|b-a\|<R/2$. This contradicts $R>0$ for every purported body at the chosen size.

## Lean statements

`OMA.S_mo_511494.surfaceEDist` defines boundary distance, `OMA.S_mo_511494.main` states the proposed existence for every size, and `OMA.disproof` refutes it. `projection_contraction`, `normal_at`, `lift_point`, and `small_chord` give the projection estimate, supporting normals, lifts, and short projected paths. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-511494/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-511494/proof.lean).
