# Smooth proper schemes over $\mathbb F_p$ embed in flat schemes over $\mathbb Z/p^2\mathbb Z$

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/368100) (2020).

**Theorem.** Let $p$ be prime and let $X$ be smooth and proper over $\mathbb F_p$. There is a closed immersion of $X$ into a scheme over $R=\mathbb Z/p^2\mathbb Z$ whose structural morphism is flat, quasi-compact and locally of finite type. The construction allows the special fiber of the ambient scheme to be larger than $X$.

## Proof

First take $X$ integral and write $K$ for its function field. Choose a finite affine open cover $U_i=\operatorname{Spec} A_i$. Each pairwise intersection is quasi-compact and has a finite cover by opens that are principal in both affine charts. To see the common-principal assertion, take a principal neighborhood in the first chart inside the intersection and then a principal neighborhood in the second chart inside that neighborhood. Express the second defining function on the first principal open as a fraction with a power of its defining function in the denominator. The product of its numerator with that defining function cuts out the smaller open in the first chart.

Choose finitely many ring generators for each $A_i$ over $\mathbb F_p$. Form a lattice $L$ with one basis vector for each nonzero generator and for each defining function in the chosen covers of the overlaps, counting each side of an overlap separately. Send each basis vector to its associated element of $K^\times$, giving a homomorphism $e:L\to K^\times$.

For every nonempty affine open $U$ of $X$, put $A_U=\Gamma(U,\mathcal O_X)$ and set

$$
M_U=\{a\in L:e(a)\in A_U\}.
$$

Multiplication of rational functions makes this an additive submonoid. Each $A_U$ is a normal Noetherian domain, since $U$ is smooth over a field. In a normal Noetherian domain, membership in the ring is tested by the discrete valuations at its height-one primes. Only finitely many such valuations are nonzero on any one of the chosen rational functions. Taking their union over the finite lattice basis expresses $M_U$ as the integer points cut out by finitely many homogeneous linear inequalities with integer coefficients. Gordan's lemma gives finite generation of $M_U$.

Define $Y_U=\operatorname{Spec} R[M_U]$. Its ring is free over $R$ on the monomials, hence flat, and the finite generators of $M_U$ make it a finite-type $R$-algebra. Evaluation sends a monomial indexed by $a$ to $e(a)$ and sends coefficients through the structural map $R\to A_U$. For each chosen chart $U_i$, this evaluation is surjective because its range contains the ring generators. It therefore gives a closed immersion $U_i\to Y_{U_i}$.

If $V=D(e(a))\subset U$, then $a\in M_U$ and $M_V=M_U+\mathbb Z(-a)$. Indeed, regularity on $V$ means that multiplication by some nonnegative power of $e(a)$ gives a function regular on $U$. Therefore $Y_V$ is the principal open of $Y_U$ where the monomial indexed by $a$ is invertible. This identification commutes with the evaluation maps, and the inverse image of that ambient principal open in $U$ is exactly $V$.

Glue the $Y_U$ using these principal open maps. Here one uses the diagram of all nonempty affine opens, with arrows for principal inclusions defined by a lattice element. Composing principal inclusions gives another such inclusion. In fact, a defining function on a principal open can be multiplied by a power of its denominator and then by the original defining function, all still in the lattice image. Inside one chart the intersection of two principal opens is given by the product of their two defining monomials, and the same identity holds for their ambient charts. The open immersions thus glue by the usual locally directed gluing of schemes. In the glued scheme, if points from two charts are identified, they have a common representative in a chart mapping to both. The chosen covers of the original overlaps now show that the evaluation maps on the $U_i$ agree wherever those opens meet. They define a map from $X$ to the union $Y$ of the finitely many images of $Y_{U_i}$.

The inverse image of $Y_{U_i}$ in $X$ is precisely $U_i$. One inclusion holds by construction. For the other, start with a point of $U_j$ whose image lies in $Y_{U_i}$. It admits a common representative on an ambient principal chart refining $Y_{U_j}$ and $Y_{U_i}$. The monomial defining that refinement in $Y_{U_j}$ is nonzero at the evaluated point, so the point of $X$ belongs to the underlying principal open inside $U_i$. The restriction of $X\to Y$ over each $Y_{U_i}$ is therefore the closed immersion given by the surjective evaluation map. Closed immersion, flatness, and being locally of finite type are local on these target or source covers as appropriate. The finite affine cover of $Y$ supplies quasi-compactness over $R$.

For general $X$, smoothness gives normal affine neighborhoods whose coordinate rings are domains. Thus distinct irreducible components are disjoint. Since $X$ is Noetherian, there are finitely many components, each open and closed and integral. Apply the integral construction to each component, which is still smooth and proper over $\mathbb F_p$, and take the finite disjoint union of the ambient schemes and closed immersions.

## Lean statements

- `OMA.S_mo_368100.main` states the closed embedding assertion with flat, quasi-compact and locally finite-type ambient scheme. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-368100/statement.lean).
- `OMA.solution` constructs the ambient schemes from monoid algebras and glues them. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-368100/proof.lean).
