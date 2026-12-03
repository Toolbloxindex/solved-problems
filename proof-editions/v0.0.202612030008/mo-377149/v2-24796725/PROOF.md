# Étale-local lifting across square-zero thickenings implies global lifting

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/377149) (2020).

**Theorem.** For a morphism of quasi-compact quasi-separated schemes, the following properties are equivalent. Every lifting problem across $\operatorname{Spec}(R/I)\hookrightarrow\operatorname{Spec}R$ with $I^2=0$ has a solution, and every such problem has a solution after a surjective affine étale cover of $\operatorname{Spec}R$.

## Proof

### Reduce the problem to an affine first neighborhood

The identity cover gives one implication. For the other, pull the original morphism back to $\operatorname{Spec}R$ and write $Z=\operatorname{Spec}(R/I)$. The given map from $Z$ is an immersion because its composite with the projection is the closed immersion of the test diagram. Restrict to an open subscheme $U$ in which this map is closed. Let $N$ be the first infinitesimal neighborhood of $Z$ in $U$, cut out by the square of its ideal. Any lift from a square-zero thickening with reduction in $Z$ factors through $N$, since the square of the pulled-back ideal vanishes.

The scheme $N$ is affine. Here the nilpotent thickening has the same underlying space as $Z$, and the restriction on global sections surjects onto $R/I$ by composing with $R\to\Gamma(N,\mathcal O_N)$. Localizing on inverse images of affine basic opens gives the square-zero affine thickening. Write $B=\Gamma(N,\mathcal O_N)$ and $q:B\to R/I$ for the quotient map. It suffices to find an $R$-algebra map $B\to R$ reducing to $q$.

### A ring presentation and descent

The square-zero ideal $\ker q$ is an $R/I$-module. Take a free $R/I$-module $F$ mapping onto it. Then $D=R\oplus F$ with the square-zero multiplication maps surjectively to $B$ as an $R$-algebra, by adding the images of the two coordinates. Let $L$ be the kernel of this map. It lies in the square-zero ideal $I\oplus F$ and can be regarded as an $R/I$-module. A retraction $\rho:F\to L$ of the second-coordinate projection on $L$ would give the desired map. Indeed, $(r,f)\mapsto r-\operatorname{pr}_1\rho(f)$ is a ring map because $\operatorname{pr}_1\rho(f)\in I$ and $I^2=0$. It is the identity on $R$, kills $L$, and has the correct reduction modulo $I$.

Apply the étale-local lifting hypothesis to the diagram with test ring $D$ and square-zero ideal $L$. It gives a faithfully flat étale $D$-algebra $S$ and a map $B\to S$ over $R$ agreeing modulo $LS$ with the structural map $D\to S$. The factorization through $N$ holds by its defining first-neighborhood property. Subtract the composite $D\to B\to S$ from the structural map. The difference takes values in $LS$, vanishes on the first coordinate and is $R/I$-linear on $F$, since the square-zero ideal $I\oplus F$ annihilates $LS$. On the second coordinate of an element of $L$, it recovers that element in $LS$. Since $LS$ identifies with $(S\otimes_D R/I)\otimes_{R/I}L$, this is a retraction of the projection after faithfully flat extension from $R/I$ to $S\otimes_D R/I$.

### Descending a retraction of a free module

Write $A_0=R/I$ and $S_0=S\otimes_D A_0$, and let $i:L\to F$ be the projection to the second coordinate. The retraction just constructed is an $S_0$-linear map $p:F_{S_0}\to L_{S_0}$ with $p i_{S_0}=1$. Faithful flatness gives injectivity of $i$.

For each free basis vector $e_j$, choose a finite set $D_j$ of elements of $L$ whose scalar extensions span $p(e_j)$. For any tentative $S_0$-linear map $g:F_{S_0}\to L_{S_0}$, the map
$$
g+(1-g i_{S_0})p
$$
is a retraction. It agrees with $g$ on $e_j$ whenever $g i_{S_0}$ fixes all elements in $D_j$.

Call a set of basis indices closed under dependencies if, with each $j$, it contains the supports of $i(\ell)$ for all $\ell\in D_j$. Fix values in $L$ on such a set that satisfy the equations $g i(\ell)=\ell$ for its dependencies. Extend the assignment arbitrarily and apply the correction above after base change. This gives a retraction over $S_0$ that respects the prescribed values.

To add a new index, start with that index and at each step include the supports of the dependencies of the finitely many indices added so far. At one finite step, impose the dependency equations for every index reached so far, together with the previously prescribed values on the indices occurring in those equations. The current retraction solves this finite system over $S_0$. The system has a solution over $A_0$ because the class of its right-hand side in the cokernel of its coefficient map vanishes after faithfully flat extension. Retain the values for the newly added indices. The correction formula, applied to the full finite solution, gives a retraction over $S_0$ respecting these and all earlier prescribed values. Repeating the construction and taking the union gives an assignment on the entire dependency closure. The dependence equations survive the union because each involves finitely many indices.

A maximal compatible assignment exists by taking unions of chains. It contains every basis index, since any missing one could be adjoined by the preceding construction. The correction formula then agrees with the assigned map on every basis vector after base change, so the assigned map already splits $i$ after base change. Faithful flatness gives the retraction $\rho$ over $A_0$. The ring map constructed from $\rho$ gives the required global lift.

## Lean statements

- `OMA.S_mo_377149.main` states the two lifting properties over affine square-zero tests and their equivalence. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-377149/statement.lean).
- `OMA.solution` constructs the affine neighborhood and descends the retraction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-377149/proof.lean).
