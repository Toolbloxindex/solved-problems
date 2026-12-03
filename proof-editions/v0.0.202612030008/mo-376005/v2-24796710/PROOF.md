# Global functions for a proper flat morphism with connected reduced geometric fibers

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/376005) (2020).

**Theorem.** If $f:X\to S$ is proper and flat with nonempty geometrically connected and geometrically reduced fibers, then the canonical map $\mathcal O_S\to f_*\mathcal O_X$ is an isomorphism. The base may be nonreduced and need not be Noetherian.

## Proof

### The local algebra argument

Over a field, a geometrically connected and geometrically reduced proper scheme has only scalar global functions. After algebraic closure, a function defines a proper map to the affine line with finite image, since its image in the projective line is closed and omits infinity. Connectedness makes the image a point, and reducedness makes the function constant. Functions commute with extending the ground field here, since they are an equalizer on a finite affine cover and field extension is flat. This gives the assertion over the original field.

Consider first a proper flat morphism to $\operatorname{Spec}A$ with a section $j$. Choose a finite affine open cover of the source and write $U$ for the disjoint union of its members. Put $B=\Gamma(U,\mathcal O_U)$. This is a finite-type flat $A$-algebra. Properness over an affine base makes $X$ separated, so each intersection of two affine charts is affine. The map $U\to X$ is therefore affine. Base changing it along itself and along the section gives affine schemes for the double intersection and the inverse image of the section. The double intersection is a finite disjoint union of affine open pieces of the flat source, and the inverse image of the section is a finite disjoint union of open subschemes of the base. Their rings together form a product $M$ flat over $A$. There is an $A$-linear map $d:B\to M$ whose first component is the difference of the two restrictions to the double intersection and whose second is restriction to the inverse image of the section. A global function vanishing on the section gives $b\in\ker d$.

Suppose $b\ne0$. Localize $A$ at a prime minimal over its annihilator. The localized element is still nonzero and every element of the maximal ideal kills it after taking some power. We use the same letters for the localized objects. Write $k$ for the residue field. The map $d\otimes k$ is injective. Its first component detects descent from the affine cover on the fiber, and its second detects vanishing on the section. The field case says a descended function on that fiber is constant, and a constant vanishing on the section is zero.

We show that this injectivity rules out the localized element $b$. Present $B$ as a quotient of a polynomial ring over $A$ in finitely many variables. Use a monomial order in the polynomial presentation of $B\otimes k$. The leading monomial ideal is finitely generated. Lift one monic relation for each leading monomial generator to the polynomial ring over $A$, keeping its leading monomial and lifting the coefficients. Their values in $B$ belong to $\mathfrak mB$, so all these values belong to $IB$ for one finitely generated ideal $I\subset\mathfrak m$. Division by the lifted relations modulo $IB$ shows that the lifts of the standard monomials span $B$ modulo $IB$. Write $V$ for their $A$-span. Their residues are linearly independent in $B\otimes k$, so their images under $d$ are linearly independent in $M\otimes k$.

We use two consequences of flatness. A family in a flat module over a local ring that is independent modulo the maximal ideal is independent over the ring. Indeed, any relation factors through a map to a finite free module that kills the relation vector, by the finite relation criterion for flatness. The matrix of this intermediate map has independent columns modulo the maximal ideal, so a maximal minor is a unit. The map is injective, and the relation vector is zero. Applying this to the images under $d$ shows that $d$ is injective on $V$.

Also, some power $J=I^N$ kills $b$, since $I$ is finitely generated and each generator kills $b$ after taking a power. Flatness of $B$ applied to the finitely many relations expressing $Jb=0$ writes $b=\sum_j c_j b_j$ with every $c_j$ annihilating $J$. Iterating $B=V+IB$ gives $B=V+JB$. Thus each $c_jb_j$ belongs to $V$, so $b\in V$. Now $d(b)=0$ contradicts injectivity on $V$. This proves that pullback along the section is injective on global functions. It is also surjective, since the section splits pullback from the base.

### Descent to the base

For general $f$, the projection $X\times_S X\to X$ has the same properties and has the diagonal section. On any affine open of $X$, the section argument identifies the functions on its inverse image with the functions on that open. Equivalently, the second projection and the diagonal give inverse maps on global functions over $X$. The diagonal is a section of both projections, so both projections pull global functions back in the same way. Since $f$ is faithfully flat and quasi-compact, functions descend along $f$ as the equalizer of the two projections. This gives the asserted isomorphism on affine opens of $S$, hence on structure sheaves.

## Lean statements

- `OMA.S_mo_376005.main` states that the canonical map to the direct image of the structure sheaf is an isomorphism. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-376005/statement.lean).
- `OMA.solution` uses the local flat-module argument and faithfully flat descent. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-376005/proof.lean).
