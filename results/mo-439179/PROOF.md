# Finite metric spaces admit ball covers with zero weighted diameter sum

## Source and exact scope

Ali Taghavi’s MathOverflow problem starts with a compact metric space and a positive continuous function $f$. It writes $\mathcal H^f(X)=0$ if, for every $\epsilon>0$, there is a finite cover by open balls $D_i$ for which $\sum_i (\operatorname{diam}D_i)^{f(t_i)}\le\epsilon$ for every choice of points $t_i\in D_i$. The problem takes the infimum of the positive continuous functions satisfying this condition and asks when the resulting dimension function is continuous and when it is constant with value equal to the ordinary Hausdorff dimension. [MathOverflow problem](https://mathoverflow.net/questions/439179)

The statement submitted by @Genbox at upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` gives a supporting result for the covering condition. Given any assignment of positive exponents to the points of a finite metric space, one can cover the space with a single open ball around each point. Each ball can be chosen to contain only its center, so the sum of the resulting diameter powers is zero. Finite metric spaces are compact, and every real-valued function on one is continuous because each singleton is open. Each ball offers only one choice of sample point, so the cover meets the source’s inequality for every positive tolerance.

Write $B(x,r)=\{y\in X:d(y,x)<r\}$ for an open ball. The sum is indexed by all points of $X$, with one term per center and with real exponentiation. The empty space is included, with empty sum zero.

**Theorem.** For every finite metric space $(X,d)$ and every function $f:X\to\mathbb R$ such that $f(x)>0$ for all $x\in X$, there exists a function $r:X\to\mathbb R$ such that $r(x)>0$ and $B(x,r(x))=\{x\}$ for every $x\in X$, and
$$
\sum_{x\in X}\bigl(\operatorname{diam} B(x,r(x))\bigr)^{f(x)}=0.
$$

## Proof

Fix $(X,d)$, $f$, and the hypothesis that $f(x)>0$ at every point. For any $x\in X$, the complement $X\setminus\{x\}$ is finite because $X$ is finite. Every finite subset of a metric space is closed, since points are closed and finite unions of closed sets are closed. Thus $X\setminus\{x\}$ is closed and $\{x\}$ is open.

As $x$ belongs to this open singleton, the metric characterization of open sets gives a radius $r>0$ with $B(x,r)\subseteq\{x\}$. Conversely, $d(x,x)=0<r$, so $\{x\}\subseteq B(x,r)$. Choose one such radius $r(x)$ for every $x$. The balls cover $X$ because each point belongs to its own ball.

For each $x$, the ball $B(x,r(x))$ is a singleton, so its diameter is zero. The positivity hypothesis gives $f(x)\ne 0$, and the real power of zero at this positive exponent is zero. Every summand is therefore zero, which gives the asserted sum by the finite-sum rule.

## Lean statements

- `OMA.S_mo_439179.main` states the existence of the radius function with positive radii, singleton balls, and a zero sum for any finite metric space and pointwise positive real-valued function. [Lean statement](statement.lean)
- `OMA.solution`, credited to @Toolbloxindex in the Lean file, proves the same proposition, deriving openness of the singletons from closedness of their finite complements and evaluating the sum term by term. [Lean proof](proof.lean)
