# A derivative formula and lower bound for scalar parallel curvature

## Source and exact scope

The MathOverflow problem “Special property of flat spaces,” credited in the catalogue to eulershi, asks about a step in Eschenburg’s paper *Local convexity and nonnegative curvature — Gromov’s proof of the sphere theorem*. For a connected hypersurface $S$ in Euclidean space that is $\varepsilon$-convex with respect to its unit normal field $N$, the problem asks why the distance function $d$ satisfies

$$
D^2d(X,X)\ge (d+1/\varepsilon)^{-1}\|X\|^2
\qquad\text{for every }X\perp\nabla d
$$

on the region $M_+^{\prime}$, where $d$ is positive and smooth. Here $D^2d$ is the Euclidean Hessian. [MathOverflow problem](https://mathoverflow.net/questions/431828)

The statement submitted by @Genbox, recorded at upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, gives a supporting scalar result. Suppose the initial scalar curvature is at least a given positive threshold. At each nonnegative offset, the parallel-curvature function decreases at a rate equal to the square of its value. Its value is bounded below by the reciprocal of the sum of the offset and the reciprocal of the threshold.

To obtain the source problem’s bound from this estimate, one would also need to show that on $M_+^{\prime}$ the eigenvalues of the distance Hessian in directions perpendicular to $\nabla d$ are given by this scalar formula at offset $d$, with initial curvatures at least $\varepsilon$.

**Theorem.** For $\kappa\in\mathbb R$, define $p_\kappa(s)=\kappa/(1+s\kappa)$ for real $s$, using Lean’s convention that division by zero gives zero. For all $\varepsilon,\kappa,t\in\mathbb R$ with $0<\varepsilon$, $\varepsilon\le\kappa$, and $0\le t$, the ordinary derivative of $p_\kappa$ at $t$ exists and

$$
p_\kappa'(t)=-p_\kappa(t)^2,
\qquad
(t+1/\varepsilon)^{-1}\le p_\kappa(t).
$$

## Proof

Fix $\varepsilon,\kappa,t$ satisfying the three hypotheses. From $0<\varepsilon\le\kappa$ we get $\kappa>0$. Since $t\ge 0$, the denominator $1+t\kappa$ is at least $1$ and hence positive.

The constant numerator has derivative zero. The denominator has derivative $\kappa$, since multiplying the identity function by $\kappa$ scales its derivative by $\kappa$ and adding $1$ leaves the derivative unchanged. The quotient rule at $t$ gives

$$
p_\kappa'(t)
=\frac{0\cdot(1+t\kappa)-\kappa\cdot\kappa}{(1+t\kappa)^2}
=-\left(\frac{\kappa}{1+t\kappa}\right)^2
=-p_\kappa(t)^2.
$$

For the bound, $t+1/\varepsilon>0$ because $t\ge 0$ and $\varepsilon>0$. Both denominators in the desired inequality are positive, so cross multiplication reduces the bound to

$$
1+t\kappa\le \kappa(t+1/\varepsilon).
$$

Dividing $\varepsilon\le\kappa$ by the positive number $\varepsilon$ gives $1\le\kappa/\varepsilon$. Adding $t\kappa$ to both sides yields

$$
1+t\kappa\le \kappa/\varepsilon+t\kappa=\kappa(t+1/\varepsilon),
$$

as required.

## Lean statements

- `OMA.S_mo_431828.parallel` defines the real-valued scalar function $p_\kappa$. [Lean definition](statement.lean)
- `OMA.S_mo_431828.main` states the conjunction of the derivative formula and lower bound under the three real-variable hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_431828.main` by the quotient rule and cross multiplication with positive denominators. [Lean proof](proof.lean)
