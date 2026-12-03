# The pullback of the nodal cubic under $x=u^2-1$ splits into two graphs that meet transversely at three points

## Source and exact scope

In MathOverflow problem 344209, user39380 asks whether every normal crossing divisor on a smooth algebraic variety becomes a strict normal crossing divisor after a finite, possibly ramified cover by a smooth variety. For the affine cubic $B=V(y^2-x^3-x^2)$, the problem asks whether there is a double cover of the plane whose inverse image of $B$ consists of two smooth rational curves meeting at two nodes. [Source problem](https://mathoverflow.net/questions/344209)

The statement submitted by @Genbox appears in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It gives a supporting result about the particular cover $(u,y)\mapsto(u^2-1,y)$ over $\mathbb C$.

A point lies on the inverse image of the cubic exactly when its height is the value of one of two opposite cubic polynomials. The theorem locates every parameter where those heights agree and gives the nonvanishing slope condition that makes the intersections transverse. This cover has three intersection points. Whether some double cover gives the two nodes requested in the problem remains unsettled by this calculation.

**Theorem.** With $P(u)=(u^2-1)u$, the following three assertions hold.

1. For all $u,y\in\mathbb C$, the equality $y^2=(u^2-1)^3+(u^2-1)^2$ holds if and only if $y=P(u)$ or $y=-P(u)$.
2. For all $u\in\mathbb C$, the equality $P(u)=-P(u)$ holds if and only if $u=0$, $u=1$, or $u=-1$.
3. For all $u\in\mathbb C$, if $u=0$, $u=1$, or $u=-1$, then $3u^2-1\ne 0$.

## Proof

Substituting $x=u^2-1$ into the equation of $B$ gives the pullback equation in the first assertion. Factoring its right-hand side gives

$$
(u^2-1)^3+(u^2-1)^2
=(u^2-1)^2\bigl((u^2-1)+1\bigr)
=(u^2-1)^2u^2
=P(u)^2.
$$

Lean proves this identity by ring normalization and applies the equivalence for equality of squares. That equivalence follows because $y^2-P(u)^2=(y-P(u))(y+P(u))$ and $\mathbb C$ has no zero divisors.

The second assertion reduces to the vanishing of the difference of the two heights. Lean again uses ring normalization to obtain

$$
P(u)-(-P(u))=2u(u-1)(u+1).
$$

Lean checks $2\ne 0$ in $\mathbb C$ by numerical normalization. A product in $\mathbb C$ vanishes exactly when a factor vanishes, so the difference vanishes precisely at $u=0$, $u=1$, and $u=-1$.

For the third assertion, the hypothesis limits the computation to $u\in\{0,1,-1\}\subset\mathbb C$. Lean substitutes each value and checks $3u^2-1\ne 0$ by numerical normalization. The expression is $-1$ at $0$ and $2$ at both $1$ and $-1$, so it is nonzero in all three cases.

The substitution defines a finite double cover because $\mathbb C[u,y]$, regarded as a $\mathbb C[x,y]$-algebra via $x\mapsto u^2-1$, has the presentation $\mathbb C[x,y][u]/(u^2-x-1)$ and is free with basis $1,u$. Each graph is isomorphic to the affine line by projection to $u$, with inverse $u\mapsto(u,\pm P(u))$, so both graphs are smooth rational curves. The common height is zero at all three intersection parameters, giving the points $(0,0)$, $(1,0)$, and $(-1,0)$ in the $(u,y)$-plane. The tangent slopes there are $P'(u)=3u^2-1$ and $-P'(u)$. The third assertion makes them distinct over $\mathbb C$, so the intersections are transverse.

## Lean statements

- `OMA.S_mo_344209.main` states the conjunction of the pullback equation's graph characterization, the characterization of the parameters where the graphs meet, and the nonvanishing condition at those parameters. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction. [Lean proof](proof.lean)
