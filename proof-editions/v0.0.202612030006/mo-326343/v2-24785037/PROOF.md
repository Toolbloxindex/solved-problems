# The image of an injective complex curve morphism in the projective plane is locally closed

## Source and exact scope

The source asks if the image of a connected complex scheme of finite type and dimension one in the projective plane is locally closed when the morphism is injective on points. Dimension is the Krull dimension of the underlying space, and the scheme points and all topological operations are taken in the Zariski topology. [MathOverflow 326343 (2019)](https://mathoverflow.net/questions/326343).

**Theorem.** Let $X$ be a connected scheme, finite type over $\operatorname{Spec}\mathbb C$, of Krull dimension one. If $f:X\to\mathbb P^2_{\mathbb C}$ is a morphism over $\mathbb C$ injective on the underlying points, then its image is locally closed in $\mathbb P^2_{\mathbb C}$.

## Proof

Write $Y=\mathbb P^2_{\mathbb C}$. Both $X$ and $Y$ are Noetherian schemes of finite type over $\mathbb C$. For $Y$, the polynomial ring defining its total-degree construction of $\operatorname{Proj}$ is finitely generated over its degree-zero part, which consists of the constants. The morphism $f$ is locally of finite type since its composite to the base is so, and is quasi-compact since $X$ is Noetherian. Also $Y$ is a Jacobson scheme. We use that a finite-type morphism into a Jacobson scheme sends closed points to closed points.

### A specialization lemma

Let $g$ be a point of a locally Noetherian scheme and $U$ an open neighborhood of $g$. Suppose every strict specialization of $g$ lying in $U$ is closed in the ambient scheme. Then every strict specialization of $g$ is closed. Indeed, suppose $g$ specializes strictly to $x$ and $x$ strictly to $z$. Take a Noetherian affine open about $z$, which contains its generalizations $x,g$. There the points correspond to a chain $\mathfrak q\subsetneq\mathfrak p\subsetneq\mathfrak m$ of primes. Choose a basic open $D(a)$ about $\mathfrak q$ contained in $U$ on that chart. We show there is a prime $\mathfrak r$ strictly between $\mathfrak q$ and $\mathfrak m$ avoiding $a$.

Pass to the quotient by $\mathfrak q$, a Noetherian domain, in which $a\ne0$ and $\mathfrak m$ has height at least two by the chain. The finitely many primes minimal over $(a)$ have height at most one by the principal ideal theorem. Finite prime avoidance gives an element $b\in\mathfrak m$ outside those primes and outside the zero prime. Choose $\mathfrak r$ minimal over $(b)$ under $\mathfrak m$. It is nonzero and of height at most one, so it is strictly below $\mathfrak m$. If it contained $a$, it would contain a prime minimal over $(a)$, which is nonzero and therefore must equal $\mathfrak r$ by its height bound. That contradicts the choice of $b$. Lifting back from the quotient gives the required prime. It represents a point of $U$ strictly specialized from $g$, which itself specializes strictly to $z$, contrary to closedness. Lean checked the height comparison that $2$ cannot be at most $1$.

### The boundary of each component image

Let $C$ be an irreducible component of $X$ with generic point $\eta$. Every point of $C$ is a specialization of $\eta$, so $\overline{f(C)}=\overline{\{f(\eta)\}}$. Chevalley's theorem makes $f(C)$ constructible since $C$ is closed and $f$ is quasi-compact and locally of finite type. There is an open neighborhood $U$ of $f(\eta)$ such that $U\cap\overline{f(C)}\subseteq f(C)$. To see this, membership in any open set agrees with membership of the generic point on some relative neighborhood of that point in its closure. If the open misses the point, its closed complement contains the entire closure. Intersect the finitely many neighborhoods needed for a Boolean expression of the constructible set to get the same property for $f(C)$.

A strict specialization of $f(\eta)$ in $U$ has a preimage in $C$ distinct from $\eta$. This preimage is closed: any further strict specialization would form a chain of length two in $X$. Since $f$ sends closed points to closed points, all strict specializations of $f(\eta)$ in $U$ are closed. The specialization lemma gives closedness for all strict specializations of $f(\eta)$.

In particular $\overline{f(C)}\setminus U$ is closed and consists of closed points of $Y$. It is finite, since a closed set in a Noetherian scheme is a finite union of irreducible closed subsets, each with a generic point, and here the generic points are closed and hence each such subset is a singleton. The boundary $\overline{f(C)}\setminus f(C)$ is a subset of this finite set. Finally $X$ has finitely many irreducible components, so $\overline{f(X)}\setminus f(X)$ is contained in the union of their image boundaries. It is a finite set of closed points and therefore closed. Its complement in $\overline{f(X)}$ is $f(X)$, proving local closedness.

## Lean statements

`OMA.S_mo_326343.main` states local closedness under the specified hypotheses and `OMA.solution` proves it. `OMA.mo326343_prime_between_avoiding` implements the prime-avoidance argument, and `OMA.mo326343_image_component_boundary` proves finiteness and closedness of the missing points for each component. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-326343/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-326343/proof.lean).
