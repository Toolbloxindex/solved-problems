# An injective unit-circle reflection with exactly two antipodal fixed points

## Source and exact scope

Turbo’s problem asks whether a prescribed set of $m$ points on a real sphere $S^n$ can be realized as the exact fixed set of an explicit injective polynomial self-map of minimum degree. It also asks how symmetries of the prescribed points relate to the symmetry group of the map, whether another explicit self-map is possible when a polynomial one is unavailable, and what can be achieved when injectivity is dropped. [MathOverflow problem “Fixed points of self maps”](https://mathoverflow.net/questions/198156)

The Lean theorem says that reflection across the horizontal axis sends distinct points of the real plane to distinct points and sends every point of the unit circle back to the circle. The only circle points that stay in place are its two intersections with the horizontal axis. The degree argument below completes the polynomial construction for this one prescribed pair, $(1,0)$ and $(-1,0)$, with $n=1$ and $m=2$.

The upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` gives the credit “statement submitted by @Genbox”.

**Theorem.** Let $R:\mathbb R^2\to\mathbb R^2$ be given by $R(x,y)=(x,-y)$. The map $R$ is injective on $\mathbb R^2$. For every $x,y\in\mathbb R$ with $x^2+y^2=1$, one has $x^2+(-y)^2=1$ and

$$
-y=y \quad\Longleftrightarrow\quad (x=1\text{ or }x=-1)\text{ and }y=0.
$$

Since $R$ leaves the first coordinate unchanged, the equality $-y=y$ is equivalent to $R(x,y)=(x,y)$.

## Proof

Applying $R$ twice to an arbitrary pair $(x,y)$ gives $(x,-(-y))=(x,y)$. Thus if $R(p)=R(q)$ for two real pairs $p$ and $q$, applying $R$ to both sides gives $p=q$. This proves injectivity.

Now fix real numbers $x,y$ with $x^2+y^2=1$. The identity $(-y)^2=y^2$ gives $x^2+(-y)^2=1$, so $R$ maps the circle into itself.

Suppose $-y=y$. Then $2y=0$, so $y=0$. Substituting into the circle equation gives $x^2=1$. Thus $(x-1)(x+1)=x^2-1=0$. A product of real numbers is zero only if one of its factors is zero. Hence either $x-1=0$ or $x+1=0$, giving $x=1$ or $x=-1$, respectively. Conversely, both $(1,0)$ and $(-1,0)$ satisfy the circle equation, and both are fixed because $-0=0$.

The two coordinate polynomials $x$ and $-y$ have total degree one, so the formula has degree one. A degree-zero polynomial formula has constant coordinates and maps the entire circle to one point. Because the circle contains at least two distinct points, such a formula cannot be injective there. The reflection therefore has minimum degree for this prescribed pair.

## Lean statements

- `OMA.S_mo_198156.main` states ambient injectivity and, for all real coordinates satisfying the unit-circle equation, preservation of that equation and the fixed-point equivalence. [Lean statement](statement.lean)
- `OMA.solution` proves the proposition stated by `OMA.S_mo_198156.main`. The proof file credits @Toolbloxindex. [Lean proof](proof.lean)
