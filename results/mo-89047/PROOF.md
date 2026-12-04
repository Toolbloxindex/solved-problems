# The expected product equals the product of the means plus the covariance

## Source and exact scope

The problem asks for a multivariate delta-method approximation to $\mathbb E[g(X,Y)]$ about the means of two dependent random variables. It seeks the order of the error in terms of the size $n$ of an i.i.d. sample of pairs and asks for a reference. It allows smooth, possibly unbounded $g$ and assumes sufficient moments. The problem text comes from the LeftToSolve API, and the catalogue credits madison54 for the source problem. [MathOverflow problem 89047](https://mathoverflow.net/questions/89047)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with the credit “statement submitted by @Genbox”.

On any probability space, take two real-valued functions such that each function and their product are integrable. The difference between the mean of their product and the product of their means is the mean of the product of their deviations from their respective means. The identity applies regardless of dependence. For $g(x,y)=xy$, the second-order Taylor expansion is exact and yields this identity. The identity is a supporting result for the source problem, which seeks a sample-size error estimate for general smooth $g$.

Write $\mathbb E_\mu[Z]=\int_\Omega Z\,d\mu$ for expectation under the probability measure $\mu$. All products of random variables are pointwise. For the variables in the theorem, covariance is the expectation of the product of their centered values, whose integrability is verified below.

**Theorem.** For every measurable space $(\Omega,\mathcal F)$, every probability measure $\mu$ on it, and every pair of functions $X,Y\colon\Omega\to\mathbb R$ such that $X$, $Y$, and $XY$ are integrable with respect to $\mu$,

$$
\mathbb E_\mu[XY]
=\mathbb E_\mu[X]\,\mathbb E_\mu[Y]
+\mathbb E_\mu\!\left[(X-\mathbb E_\mu[X])(Y-\mathbb E_\mu[Y])\right].
$$

## Proof

Set $a=\mathbb E_\mu[X]$ and $b=\mathbb E_\mu[Y]$. Multiplication by a real constant preserves integrability, so $Xb$ and $aY$ are integrable by the hypotheses on $X$ and $Y$, respectively. Closure under subtraction, first with $XY$ and $Xb$ and then with $aY$, shows that $XY-Xb$ and $XY-Xb-aY$ are integrable. The constant function with value $ab$ is integrable because $\mu$ has total mass one. Hence $XY-Xb-aY+ab$ is integrable.

For every $\omega\in\Omega$, the distributive law gives

$$
(X(\omega)-a)(Y(\omega)-b)
=X(\omega)Y(\omega)-X(\omega)b-aY(\omega)+ab.
$$

This proves integrability of the centered product as well. The pointwise equality holds $\mu$-almost everywhere, so the two sides have equal integrals. Applying additivity and subtraction to the integrable terms established above, and pulling out the constant factors, gives

$$
\begin{aligned}
\mathbb E_\mu[(X-a)(Y-b)]
&=\mathbb E_\mu[XY]-\mathbb E_\mu[X]b
  -a\mathbb E_\mu[Y]+ab\,\mu(\Omega)\\
&=\mathbb E_\mu[XY]-ab.
\end{aligned}
$$

The last equality uses $\mu(\Omega)=1$ and the definitions of $a$ and $b$. Adding $ab$ gives the claimed identity.

For $g(x,y)=xy$, the gradient at $(a,b)$ is $(b,a)$ and the Hessian has zero diagonal entries and off-diagonal entries equal to one. The second-order Taylor polynomial evaluated at $(a+u,b+v)$ is therefore $ab+bu+av+uv$, which equals $g(a+u,b+v)$ by multiplication. With $u=X-a$ and $v=Y-b$, the two linear terms have zero expectation because the increments are centered. The quadratic term has expectation equal to the covariance in the theorem.

## Lean statements

- `OMA.S_mo_89047.main` states the identity for integrable real functions on a probability space with an integrable product. [Lean statement](statement.lean)
- `OMA.solution` proves the same statement by expanding the centered product, integrating the terms, and simplifying using total mass one. [Lean proof](proof.lean)
