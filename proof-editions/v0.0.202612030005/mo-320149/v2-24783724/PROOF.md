# Two complex points on a connected affine scheme lift to one connected affine curve

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/320149) (2019).

**Theorem.** Let $A$ be a finitely generated commutative complex algebra with exactly the two distinct idempotents $0,1$. For any two complex algebra maps $f,g:A\to\mathbb C$, there is a common map $A\to C$ to a finitely generated complex algebra $C$ of Krull dimension one with exactly the two idempotents $0,1$. There are maps $C\to\mathbb C$ whose composites with $A\to C$ are $f$ and $g$. The affine curve may be reducible.

## Proof

If $f=g$, use the composite $A\to\mathbb C\to\mathbb C[t]$ and let both final maps evaluate at $t=0$. Otherwise regard the two maps as distinct closed points of $\operatorname{Spec}A$. Passing to the reduced scheme preserves both these points and connectedness. The finitely many irreducible components have a connected incidence graph, since otherwise two disjoint unions of components would disconnect the scheme. Choose a chain of components between the two points and a closed point at each successive intersection. Inside each integral component in the chain, it suffices to join its two marked points by a chain of irreducible curves. Coincident marked points require no curve in that component. At least one of the pairs is distinct. The finite union of the curves is connected of dimension one, and its coordinate algebra is the quotient by the intersection of their prime ideals. The two evaluations factor through that quotient.

It remains to connect distinct points on an integral affine scheme $X$. By Noether normalization its coordinate algebra is finite over a polynomial ring $R$ in at least one variable. Choose an integral primitive element for the function field extension. Its minimal polynomial $P(T)$ is monic over $R$ because $R$ is integrally closed. After inverting a nonzero polynomial in $R$, the primitive element generates the entire algebra and the discriminant of $P$ is invertible. Let $U$ be the resulting open subset of the base. Any closed point of $X$ lies on an integral curve meeting the preimage of $U$. Choose a line in the base through its image that meets $U$. Going down over the integrally closed ring $R$ gives a prime below the maximal ideal of the point lying over the prime of the line. Finiteness over the line makes that prime define a curve.

Fix a point over $U$ and mark a root of $P$ in each fiber if its corresponding point can be reached from the chosen point by a chain of integral curves. On a line meeting $U$, every monic irreducible factor of the polynomial restricted to the line gives an integral curve over the open part of the line. Its closure in $X$ is still an integral curve. Thus each factor has all its points marked or all unmarked. In particular the number of marked roots is constant on $U$, by using the line joining any two distinct base points. The coefficients of the monic product of marked roots agree on each such line with polynomial functions of the line parameter.

These polynomials have a uniform degree bound. If the coefficients of $P$ have base degree at most $D$, the monic root bound gives root magnitudes $O((1+|z|)^D)$ along a line with parameter $z$. A coefficient of a factor of degree at most $\deg_T P$ therefore grows at most as $(1+|z|)^{D\deg_T P}$. This bounds its degree. To obtain global polynomials, choose a product of small disks inside $U$ and more interpolation nodes in each coordinate than this degree bound. Interpolating in each coordinate gives a polynomial agreeing with the coefficient on that product of disks. For any point of $U$, a line through it and through the product of disks forces agreement there too, since the restrictions agree on an open part of the line. The same argument applies to the unmarked roots.

A nontrivial split would now factor $P$ into two proper monic factors over $R$, since the product identity holds on the open set $U$. Irreducibility excludes this, and the chosen root ensures the marked class is nonempty. Every point over $U$ is therefore reachable by a chain of integral curves. The curves from the two starting points to the preimage of $U$ complete the argument.

## Lean statements

- `OMA.S_mo_320149.main` states the common factorization through a connected dimension-one algebra. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-320149/statement.lean).
- `OMA.solution` uses chains of curves and the primitive-element argument. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-320149/proof.lean).
