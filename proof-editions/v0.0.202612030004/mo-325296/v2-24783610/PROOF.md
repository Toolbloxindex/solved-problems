# A flat proper scheme over a domain with nonflat global sections

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/325296) (2019).

**Theorem.** There is a flat proper scheme over an integral domain whose global functions are not flat as a module over that domain.

## Proof

Take $R=\mathbb Z[t^2,t^3]$ and put $a=t^2$, $b=t^3$. Write $P=\mathbb P^1_R$. On its two standard charts, take the square-zero extension of the coordinate ring by a free module of rank three. Denote the affine coordinates by $z$ and $z^{-1}$. On the overlap identify the scalar coordinates by inversion. For the three square-zero coordinates use the linear transition from the second chart to the first

$$
(u,v,w)\longmapsto(-z^{-2}u+z^{-1}av+z^{-1}bw,\ v,\ w).
$$

The input expressions on the second chart are evaluated at $z^{-1}$. The transition is invertible because its diagonal entries are units in the overlap ring. It defines a locally free rank-three sheaf $E$ on $P$ and a finite $P$-scheme $X=\operatorname{Spec}_P(\mathcal O_P\oplus E)$ with square-zero multiplication on $E$. Each chart algebra is free of rank four over the chart’s polynomial ring. Thus $X\to P$ is finite and flat. The projective line is proper and flat over $R$, so the composite $X\to\operatorname{Spec}R$ is proper and flat.

We compute the square-zero part of the global functions. The second and third coordinates of a global section are polynomials in both $z$ and $z^{-1}$ and agree, so they are constants $v,w\in R$. The first-coordinate compatibility requires matching a polynomial in $z$ with a sum of $-z^{-2}$ times a polynomial in $z^{-1}$ and the term $z^{-1}(av+bw)$. The coefficient of $z^{-1}$ must vanish, and all the remaining first-coordinate terms must vanish because they have disjoint powers on the two sides. Conversely any $(v,w)$ with $av+bw=0$ defines a section with first coordinate zero. The scalar part of a global function is constant in $R$ by the same intersection of polynomial rings. Hence the global functions have underlying $R$-module

$$
R\oplus\ker((a,b):R^2\to R).
$$

Via its second coordinate, the kernel identifies with the ideal $I=(t^2,t^3)$. Indeed $t^2v+t^3w=0$ means $v=-tw$, which belongs to $R$ exactly when the constant term of $w$ is zero. Such elements are precisely $I$.

At the prime $I$, the local ring has residue field $\mathbb Q$. The finite module $I_I$ has rank one over the domain, but needs two generators: the independent classes of $t^2$ and $t^3$ form a basis modulo $I_I^2$, which contains only terms of order at least four. A finite flat module over this local Noetherian ring would be free, so $I_I$ is not flat. Since $I$ is a direct summand of the global functions, the latter cannot be flat over $R$.

## Lean statements

- `OMA.S_mo_325296.main` states the global-section nonflatness claim with a flat proper scheme over a domain. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-325296/statement.lean).
- `OMA.solution` constructs the square-zero extension and proves nonflatness of its global sections. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-325296/proof.lean).
