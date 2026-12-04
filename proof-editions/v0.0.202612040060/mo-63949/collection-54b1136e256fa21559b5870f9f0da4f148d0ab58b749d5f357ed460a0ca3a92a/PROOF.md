# Distance on the real line has first derivative one and second derivative zero to the right of the center

## Source and exact scope

ProbLe’s MathOverflow problem asks whether the sum of distance Hessians $\sum_{i=1}^{n}\operatorname{Hess} d_{x_i}(x)$ is nondegenerate for almost every tuple $(x,x_1,\ldots,x_n)$ in a product of pairwise disjoint geodesic balls contained in one strongly convex geodesic ball of a complete Riemannian manifold. Here $d_p$ is the Riemannian distance to $p$, and the reference measure is the standard volume measure on the product. [MathOverflow problem](https://mathoverflow.net/questions/63949)

The upstream repository records the statement submitted by @Genbox at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. Fix any point on the real line. At each point strictly to its right, the distance to the fixed point increases at unit rate, and the derivative of that rate is zero. Both derivatives are ordinary real derivatives in the standard coordinate. These identities are a supporting result for the source problem. The application below uses them to show that almost-everywhere nondegeneracy can fail with one distance on the Euclidean line.

**Theorem.** For every $p,x\in\mathbb R$ with $p<x$, let $d_p(z)=|z-p|$ for $z\in\mathbb R$. Then $d_p'(x)=1$ and $(d_p')'(x)=0$.

## Proof

### Derivatives of the distance

Fix $p,x\in\mathbb R$ with $p<x$. The open interval $(p,\infty)$ is a neighborhood of $x$. For every $z$ in this interval, $z-p>0$, so $|z-p|=z-p$. Functions that agree on a neighborhood of a point have the same derivative there whenever one is differentiable, since their difference quotients at that point agree for all sufficiently small nonzero increments. The affine function $z\mapsto z-p$ has derivative $1$, as its difference quotient is identically $1$. Thus $d_p'(x)=1$.

The same first-derivative calculation applies at every $z\in(p,\infty)$, since each such $z$ satisfies $p<z$. Consequently $d_p'$ agrees with the constant function $1$ on a neighborhood of $x$. That constant has derivative $0$ by its difference quotient, so the same local agreement gives $(d_p')'(x)=0$.

### Application to the source problem

Take $M=\mathbb R$ with its Euclidean metric and $n=1$. The line is complete, and $B(0,3)=(-3,3)$ is strongly convex because the unique minimizing geodesic segment between any two points in the interval stays in it. The balls

$$
B(1,1/4)=(3/4,5/4),\qquad B(-1,1/4)=(-5/4,-3/4)
$$

are disjoint and lie inside $B(0,3)$. For every tuple $(x,x_1)$ in their product, $x_1<x$. The function $d_{x_1}$ is affine near $x$ by the calculation above. In the Euclidean coordinate on the line, the coordinate tangent vector is parallel, so the Hessian is the bilinear form $(u,v)\mapsto d_{x_1}''(x)uv$. The theorem makes this form zero. Since $T_x\mathbb R$ has dimension one, the zero form is degenerate. The product of the two balls has Lebesgue measure $(1/2)(1/2)=1/4$, and degeneracy holds throughout it. Thus the almost-everywhere nondegeneracy asked for in the source problem fails for this choice of data.

## Lean statements

- `OMA.S_mo_63949.main` states the two real derivative identities for every $p<x$. [Lean statement](statement.lean)
- `mo63949_deriv_distance` proves the first derivative identity using agreement with the affine function on a neighborhood. `OMA.solution` has the type of `OMA.S_mo_63949.main`. It invokes the first derivative identity again throughout that neighborhood to identify the derivative function locally with the constant $1$, then takes its derivative. [Lean proof](proof.lean)
