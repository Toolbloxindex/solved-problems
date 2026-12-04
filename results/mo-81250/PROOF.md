# Clipping to the unit interval minimizes finite weighted squared error

## Source and exact scope

Tom P’s MathOverflow problem asks when treating the values of $f\colon\mathbb R\to[0,1]$ as separate variables and setting the corresponding derivatives to zero can rigorously yield a minimum, at least locally, of an objective defined by several integrals of $f$. [MathOverflow problem](https://mathoverflow.net/questions/81250)

The Lean theorem uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). It gives a supporting result for coordinatewise minimization of a finite sum of independent quadratic terms. It proves optimality by comparing feasible values at each coordinate, including the endpoints of the interval. The index set $\operatorname{Fin}(n)$ consists of the integers $i$ with $0\le i<n$ and is empty when $n=0$.

For any finite number of real target values and any nonnegative real weights, move each target outside the unit interval to the nearest endpoint and keep the targets inside the interval. The resulting vector is feasible and has weighted squared error at most that of every other vector with entries in the unit interval.

**Theorem.** For every $n\in\mathbb N$ and every pair of functions $a,w\colon\operatorname{Fin}(n)\to\mathbb R$ with $w_i\ge0$ for all $i$, define $c_i=\min\{1,\max\{0,a_i\}\}$. Then $0\le c_i\le1$ for every $i$, and for every $f\colon\operatorname{Fin}(n)\to\mathbb R$ with $0\le f_i\le1$ for every $i$,

$$
\sum_{i\in\operatorname{Fin}(n)} w_i(c_i-a_i)^2
\le \sum_{i\in\operatorname{Fin}(n)} w_i(f_i-a_i)^2.
$$

## Proof

Fix $n,a,w$ with the stated weight condition. Both $1$ and $\max\{0,a_i\}$ are nonnegative, so their minimum $c_i$ is nonnegative. It is at most $1$ because $1$ is one of the two arguments of the minimum.

Let $f$ satisfy the interval constraints and fix an index $i$. We show that $(c_i-a_i)^2\le(f_i-a_i)^2$ by considering the position of $a_i$ relative to the endpoints.

- If $a_i\le0$, then $c_i=0$. Expanding both squares gives

  $$
  (f_i-a_i)^2-(c_i-a_i)^2=f_i(f_i-2a_i)\ge0.
  $$

  The first factor is nonnegative by feasibility, and the second is nonnegative since $f_i\ge0$ and $a_i\le0$.
- If $0<a_i\le1$, then $c_i=a_i$. The squared error at $c_i$ is zero, and $(f_i-a_i)^2$ is nonnegative because it is a real square.
- If $1<a_i$, then $c_i=1$. Expanding gives

  $$
  (f_i-a_i)^2-(c_i-a_i)^2=(1-f_i)(2a_i-1-f_i)\ge0.
  $$

  The first factor is nonnegative by $f_i\le1$. The second is nonnegative because $2a_i-1-f_i=2(a_i-1)+(1-f_i)$ and both terms are nonnegative.

In the endpoint cases Lean derives the sign of the second factor by linear arithmetic, then expands the nonnegative product to obtain the squared-error comparison. In the middle case it uses nonnegativity of the square directly. At each index the comparison is preserved on multiplying by $w_i$, by the weight hypothesis $w_i\ge0$. Monotonicity of finite sums now gives the claimed inequality. For $n=0$ the interval constraints are vacuous and both sums are zero.

## Lean statements

- `OMA.S_mo_81250.main` states feasibility of the clipped vector and the global comparison with every feasible vector, for arbitrary $n$, targets and nonnegative weights. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. It uses `mul_le_mul_of_nonneg_left` to weight the coordinate inequalities and `Finset.sum_le_sum` to combine them. [Lean proof](proof.lean)
