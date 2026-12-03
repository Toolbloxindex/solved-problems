# Polynomial growth implies regularity on complex linear algebraic groups

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/428421) (2022).

**Theorem.** Let $G\subseteq\mathrm{GL}_n(\mathbb C)$ be a subgroup cut out inside $\mathrm{GL}_n$ by polynomial equations in the matrix entries. Suppose $f:G\to\mathbb C$ locally extends to a holomorphic function of the matrix entries and there are $C\ge0$ and $N\in\mathbb N$ such that
$$
|f(x)|\le C\max\!\left(\sum_{i,j}|x_{ij}|,\sum_{i,j}|(x^{-1})_{ij}|\right)^N
\quad (x\in G).
$$
Then $f(x)=q(x)/(\det x)^k$ for some polynomial $q$ in the matrix entries and $k\in\mathbb N$.

## Proof

### Two direct cases

For a finite group, polynomial interpolation on its finite set of matrices gives the result. For the full general linear group, multiply $f$ by $(\det x)^N$. Its polynomial-growth bound becomes a polynomial bound in the norm of $x$ alone, since $\det(x)x^{-1}$ is the adjugate matrix. The resulting holomorphic function on the principal open set $\det x\ne0$ is polynomial by the line argument below.

### A common polynomial denominator for a proper infinite subgroup

Use the affine inverse graph with coordinates $(x,x^{-1})$. Choose an irreducible component and a polynomial separator that vanishes on all other components but is nonzero at some point of the chosen one. Noether normalization gives a finite projection of this component to affine space. Its generic coordinate field extension is separable in characteristic zero. Choose a primitive element in the coordinate ring and write the other coordinates rationally in it, clearing a common denominator. Outside a proper algebraic set in the base, its monic minimal polynomial has simple roots and those coordinate formulas identify its distinct roots with the fiber. The analytic implicit function theorem gives holomorphic local branches of the fiber. The usual root bound for a monic polynomial also bounds every coordinate in the fiber by a polynomial in the norm of the base point, since each coordinate is integral over the base polynomial ring.

Let $u_j(z)$ be the primitive element on branch $j$ and $x_j(z)$ the corresponding group point over $z$. For each exponent $h\ge0$, the trace sum $\sum_j f(x_j(z))u_j(z)^h$ is holomorphic away from the exceptional algebraic set because changes of branches merely permute its terms. It has polynomial growth by the fiber bound. Such a function on a principal open subset of affine space is polynomial there. On any complex line meeting the open set, there are finitely many missing points. The growth estimate makes them removable and Cauchy's estimates give a polynomial on the line with uniformly bounded degree. In a polydisk inside the open set, interpolation on coordinate lines gives a polynomial in all coordinates. Lines from that polydisk to any other point of the open set then identify the function with the same polynomial there.

For a generic fiber of size $d$, interpolate the values $f(x_j(z))$ as a polynomial of degree less than $d$ in $u_j(z)$. If $V$ is the Vandermonde matrix of the $u_j(z)$, the interpolation coefficients solve the system with matrix $V^{\mathsf T}V$ and right-hand side $V^{\mathsf T}(f(x_j(z)))_j$. Every entry is one of the trace polynomials, using also the constant function $1$. Thus the determinant of $V^{\mathsf T}V$ is a common polynomial denominator, independent of $f$. It is nonzero on the generic part. Multiply it by the exceptional polynomial from the base and by the component separator. The resulting polynomial $D$ gives $Df$ equal to a polynomial on the entire inverse graph. Indeed the interpolation equations give a numerator on the generic part by Cramer’s rule, and multiplying it by the exceptional polynomial and the separator makes both sides vanish on its complement. Moreover $D$ is nonzero at some group point.

### Clearing the denominator by translations

Fix a point where $D$ is nonzero. Left translation carries any given group point to that point. On the inverse graph such translations are polynomial, and the growth and holomorphicity hypotheses are preserved. Applying the common-denominator construction to translated functions therefore gives, at each group point, some denominator nonzero there whose product with $f$ is polynomial. The denominators that make $f$ polynomial form an ideal in the graph's coordinate ring. Since they have no common zero, the Nullstellensatz makes this the unit ideal. Thus $f$ itself is polynomial in the entries of $x$ and $x^{-1}$. Expressing $x^{-1}$ by its adjugate divided by $\det x$ gives the claimed quotient.

## Lean statements

- `OMA.S_mo_428421.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-428421/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-428421/proof.lean).
