# The Segre threefold gives a counterexample to holomorphic tangent-bundle extension

## Source and exact scope

[Alex Gavrilov's MathOverflow problem (2016)](https://mathoverflow.net/questions/249050) asks whether the tangent bundle of a compact complex submanifold extends as a holomorphic bundle to some open neighborhood. The audited proposition uses finite-dimensional Hausdorff second-countable complex manifolds without boundary, the subspace topology on the compact subset and an analytic immersion for its inclusion. An extension is a holomorphic vector bundle of rank equal to the submanifold's dimension whose pullback is holomorphically isomorphic to its tangent bundle, with complex-linear fiber isomorphisms holomorphic in both directions.

**Counterexample.** Let $Y=\mathbb P^1(\mathbb C)\times\mathbb P^2(\mathbb C)$ in $X=\mathbb P^5(\mathbb C)$ by the Segre embedding. There is no open neighborhood of $Y$ in $X$ carrying a rank-three holomorphic vector bundle whose restriction is holomorphically isomorphic to $TY$.

## Proof outline

The complete argument, including the projective charts and the analytic splitting of transition data, is in the checked Lean proof.

### The submanifold and the four local models

The Segre map sends $([v],[w])$ to $[v_iw_j]$. The checked model identifies a projective point $[v]$ with the rank-one Hermitian projection $vv^*/\|v\|^2$. Normalizing $v$ shows compactness by passage from the unit sphere, and the usual coordinate ratios give holomorphic charts on the nonzero coordinate loci. Tensor products of the projections give the continuous Segre map, with the factors recovered by taking traces over the other factor. In an affine chart at a product pivot, the Segre locus has the two remaining cross terms prescribed by products of the three independent affine coordinates. Subtracting these products from the corresponding ambient coordinates flattens the graph. This proves that $Y$ is compact and its inclusion is an analytic immersion.

Restrict the local obstruction to the line in $\mathbb P^2$ using its first two homogeneous coordinates. There are four charts indexed by the two row pivots and two column pivots. In each, $(x,y)$ are the affine coordinates along the two projective lines. Use a transverse coordinate $t$ by replacing the opposite matrix entry $xy$ by $xy+t$, keeping the third homogeneous column zero. On these slices the changes of pivot are
$$
(x,y,t)\longmapsto (x^{-1},(xy+t)/x,-t/x^2)
$$
for a row change and
$$
(x,y,t)\longmapsto ((xy+t)/y,y^{-1},-t/y^2)
$$
for a column change. They follow from division by the new pivot and subtraction of the new product in its transverse coordinate. Along $t=0$ the determinant of the tangent transition is $-x^{-2}$ in the row direction and $-y^{-3}$ in the column direction, the latter including the second affine coordinate of $\mathbb P^2$.

### What an extension would imply at first order

If a holomorphic rank-three extension existed, its determinant transition functions on the slices would be holomorphic and nonvanishing. Compare the local determinant frames with the tangent determinant frames on $t=0$. After the resulting change of frame, divide row and column transition functions by the monomials $-x^2$ and $-y^3$ in the convention of the checked transition ratios. The remaining factors equal one at $t=0$. The two orders of changing pivot reach the same ambient point, so the two transition products are equal. The ratio of their monomial parts is
$$
\frac{x^2((xy+t)/x)^3}{y^3((xy+t)/y)^2}=1+\frac{t}{xy}.
$$
Differentiation at $t=0$ therefore requires the sum of the two first derivatives along the row-then-column path, minus those along the column-then-row path, to equal $-1/(xy)$. In each path the derivative on the second leg is multiplied by the transverse scaling of the first leg.

Initially the derivatives are defined on overlaps of small neighborhoods from the extension atlas. On each of the four bidisks the differences under changing local frames form an additive holomorphic cocycle, a collection whose differences add on triple overlaps. The checked proof splits this cocycle on the bidisk of radius two using an open cover of a slightly larger bidisk. A smooth partition of unity first splits it by smooth functions. Their $\bar\partial$ derivatives agree on overlaps because the differences are holomorphic, and hence form a single $\bar\partial$-closed form. The Cauchy–Green operators in the two coordinates solve the corresponding $\bar\partial$ equation on the smaller bidisk. Subtracting that common solution gives a holomorphic splitting. This lets the edge derivatives glue, since the local differences of frames cancel, and leaves the first-order square identity unchanged.

### The circle integral contradiction

On the product of the two unit circles, the glued square identity then expresses $1/(xy)$ as
$$
A(x,y)+y^{-2}B(x,y^{-1})+C(y,x)+x^{-2}D(y,x^{-1}).
$$
For each fixed $x$ on the unit circle, $A(x,\cdot)$ and $B(x,\cdot)$ are holomorphic in the disk of radius two; for each fixed $y$ on the unit circle, $C(y,\cdot)$ and $D(y,\cdot)$ are holomorphic on that disk. The first pair integrates to zero against $dy$, by Cauchy's theorem and the substitution $z=1/y$ in its inverted term. The second pair similarly integrates to zero against $dx$. The families are continuous on the torus, so Fubini gives zero for the double contour integral of the right side. The integral of $1/(xy)$ is $(2\pi i)^2\ne0$. This contradiction rules out the determinant data from any extension.

## Lean statements

`OMA.S_mo_249050.main` states the extension assertion. `S100.CauchyGreen.extension_data` gets the local determinant data from an extension, and `S100.CauchyGreen.no_raw_square` rules out those data by the square identity and the contour integral. `S100.SegreObstruction.exact_reduction` specializes the universal assertion to the compact Segre threefold, and `OMA.disproof` combines these steps. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-249050/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-249050/proof.lean)
