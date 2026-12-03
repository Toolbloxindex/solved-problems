# A counterexample to a uniform bound for normalized holomorphic embeddings

## Source and exact scope

The [2019 MathOverflow problem](https://mathoverflow.net/questions/331719) asks whether, for every positive integer $n$, every injective entire $F:\mathbb C^n\to\mathbb C^n$ satisfying $F(0)=0$ and $DF(0)=I$, and every $D,\epsilon>0$, there is an entire automorphism $\phi$ satisfying the same normalization for which $\sup_{\|z\|_2=D}\|F(\phi(z))\|_2<D+\epsilon$. The norm in this assertion is Euclidean, and an entire automorphism has an entire inverse.

**Counterexample.** There is such an $F$ in dimension $2$ for which no normalized entire automorphism $\phi$ satisfies
$$
\sup_{\|z\|_2=4}\|F(\phi(z))\|_2<5.
$$

## Proof

Use the maximum norm for the construction of the embedding, and put
$$
H(x,y)=(u,y/2+u^2),\qquad u=x/2+y^2.
$$
This is a polynomial automorphism. From $(u,v)$ first recover $y=2(v-u^2)$ and then $x=2(u-y^2)$. If $r=\|(x,y)\|_\infty\le1/8$, then $|u|\le r/2+r^2\le5r/8$. Thus also $|y/2+u^2|\le r/2+r^2\le5r/8$, and subtracting the linear part gives
$$
\|H(z)\|_\infty\le \tfrac58 r,\qquad
\|H(z)-z/2\|_\infty\le r^2.
$$
Iterating and setting $P_j(z)=2^j H^j(z)$ gives
$$
\|P_{j+1}(z)-P_j(z)\|_\infty
\le 2r^2(25/32)^j .
$$
Indeed the difference is $2^{j+1}$ times the nonlinear remainder of $H$ at $H^j(z)$, which has norm at most $(5/8)^{2j}r^2$. Lean checked the numerical contraction bound $5/8$ and the geometric ratio $2(5/8)^2=25/32$.

The geometric estimate gives uniform convergence near zero. For $\|p\|_\infty<1/16$, the difference function $P_{j+1}-P_j$ has norm at most $(1/32)(25/32)^j$ on the ball of radius $1/16$ about $p$. Subtracting its value at $p$ doubles this bound. Cauchy's derivative estimate along complex lines then bounds the derivative difference at $p$ by $(25/32)^j$. Thus the derivatives converge uniformly there as well, and the limit $P$ is continuously complex differentiable, with derivative the limit of the derivatives. This last assertion follows by integrating the derivatives on line segments inside the ball and passing to the uniform limit. As $H(0)=0$ and $DH(0)=I/2$, we have $P(0)=0$ and $DP(0)=I$. Also $P_j(H(z))=P_{j+1}(z)/2$, hence $P(H(z))=P(z)/2$ near zero.

The complex inverse function theorem gives a local inverse $K$ with $K(0)=0$ and $DK(0)=I$. By shrinking to a ball if necessary, the conjugacy identity gives $K(w/2)=H(K(w))$, and $\|K(w)\|_\infty<1/8$ throughout that ball. The functions
$$
B(z)=H^{-j}(K(2^{-j}z))
$$
defined for $2^{-j}z$ in the ball agree on their overlaps: the identity for $K$ gives equality of the formulas at successive indices. The expanding balls cover $\mathbb C^2$. The resulting $B$ is entire, is normalized by its local formula $K$, and is injective because any two inputs can be compared on the same ball, on which the formula is a composition of injections.

The set $E=\{(x,y):|y|\ge 3,\ |x|\le2|y|\}$ is forward invariant under $H$. There $|u|\ge |y|^2-|y|\ge |y|$, so
$$
|y/2+u^2|\ge |u|^2-|y|/2\ge |u|\ge3 .
$$
This implies both inequalities defining $E$ at the image. Each $B(z)$ has a forward iterate in the small ball because $H^j B(z)=K(2^{-j}z)$ for large $j$. Since that ball misses $E$, the image of $B$ misses $E$ as well.

Regard the same coordinates as Euclidean coordinates and take $F=B$. Suppose a normalized $\phi$ achieved the proposed bound for $D=4,\epsilon=1$. The sphere is compact and the norm of the composition is continuous, so the supremum is finite and bounds each value on the sphere. The second coordinate $g(w)$ of $F(\phi(0,w))$ is entire and has derivative $1$ at zero by the chain rule. If $|g(w)|\le3$ on $|w|=4$, Cauchy's estimate gives $1\le3/4$, a numerical contradiction checked in Lean. Therefore some such $w$ has $|g(w)|>3$. At that same point the first coordinate of the composition has absolute value less than $5$ because it is bounded by the Euclidean norm. Since $5<2|g(w)|$, the image point is in $E$, a contradiction.

## Lean statements

`OMA.S_mo_331719.main` states the proposed bound for every allowed dimension, normalized injective map and positive radius and error tolerance. `OMA.disproof` proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-331719/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-331719/proof.lean)
