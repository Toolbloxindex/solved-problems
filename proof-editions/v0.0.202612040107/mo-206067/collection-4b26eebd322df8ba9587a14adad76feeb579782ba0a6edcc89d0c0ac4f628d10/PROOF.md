# Almost-everywhere initial convergence for real $L^2$ data on bounded open sets in $\mathbb R^d$, $d\ge 1$, with real kernels having measurable sections at positive times, nonnegativity and a Gaussian upper bound with positive constants for $0<t\le 1$, and mass tending to one almost everywhere

## Source and exact scope

The MathOverflow problem asks whether the $L^2$-contractive semigroup of a second-order elliptic operator on a bounded smooth domain, with Dirichlet or Neumann boundary conditions, converges pointwise almost everywhere to its initial data as time decreases to zero. The catalogue credits the problem to an anonymous author. [MathOverflow problem](https://mathoverflow.net/questions/206067)

The asker confirmed that the data are in $L^2$ and the convergence is almost everywhere. One comment points to Stein's arguments as a possible route to the semigroup convergence, and another states convergence almost everywhere along a subsequence of any sequence of times decreasing to zero. [Clarification on the data](https://mathoverflow.net/questions/206067#comment510884_206067) · [Clarification on convergence](https://mathoverflow.net/questions/206067#comment510905_206067) · [Comment on Stein](https://mathoverflow.net/questions/206067#comment510927_206067) · [Subsequence comment](https://mathoverflow.net/questions/206067#comment510976_206067)

On a bounded open set of positive-dimensional Euclidean space, the integrals of a real square-integrable function against a real kernel recover the function at almost every point as positive time tends to zero, provided the kernel meets three conditions. Its sections in the integration variable are measurable at positive times, its values are nonnegative and bounded above by a Gaussian with positive constants for positive times through time one, and its integral in the integration variable tends to one at almost every point. All integrals and almost-everywhere statements use Lebesgue measure restricted to the open set.

This kernel criterion is a supporting result for the problem. Applying it to a Dirichlet or Neumann semigroup requires a kernel representation, the stated measurability and bounds, and the mass limit.

Statement credited to @romechenko in the upstream repository at commit `19ad41fdc0677e0c307fcd500e6722f52e87c182`.

**Theorem.** Let $d$ be a positive integer and $\Omega\subseteq\mathbb R^d$ a bounded open set. Write $\mu=\mathrm{vol}|_\Omega$ for restricted Lebesgue measure, use the Euclidean norm, and take every time limit through positive real times. Let $K\colon\mathbb R\times\mathbb R^d\times\mathbb R^d\to\mathbb R$ and let $C,c>0$. Assume the following.

- For every $t>0$ and $x\in\Omega$, the function $y\mapsto K(t,x,y)$ on $\mathbb R^d$ is measurable.
- For every $0<t\le 1$ and $x,y\in\Omega$,
  $$
  0\le K(t,x,y)\le C t^{-d/2}\exp\!\left(-\frac{\|x-y\|^2}{ct}\right).
  $$
- For $\mu$-almost every $x$,
  $$
  \lim_{t\downarrow 0}\int K(t,x,y)\,d\mu(y)=1.
  $$

Then for every $f\colon\mathbb R^d\to\mathbb R$ that is $\mu$-almost everywhere strongly measurable and satisfies $\int |f|^2\,d\mu<\infty$, one has, for $\mu$-almost every $x$,
$$
\lim_{t\downarrow 0}\int K(t,x,y) f(y)\,d\mu(y)=f(x).
$$

## Proof

### Differentiation and ball integrals

The measure $\mu$ is finite because bounded sets have finite Euclidean volume, and $\mu\le\mathrm{vol}$ by restriction. On a finite measure space $L^2$ is contained in $L^1$, by Hölder's inequality with the constant function $1$. Thus $f$ is integrable and in particular locally integrable.

Mathlib's Besicovitch differentiation theorem for the closed-ball Vitali family of $\mu$ gives, for $\mu$-almost every $x$,
$$
\lim_{r\downarrow 0}\operatorname{Avg}_{\mu,\overline B(x,r)}\bigl(|f-f(x)|\bigr)=0.
$$
Here $\overline B(x,r)$ is the closed Euclidean ball, and $\operatorname{Avg}_{\mu,E}(g)$ is the integral of $g$ over $E$ divided by $\mu(E)$, with value zero when $\mu(E)=0$. The theorem applies to locally integrable functions for this measure on finite-dimensional Euclidean space. The shrinking closed balls centered at $x$ tend to the Vitali family filter at $x$ as $r\downarrow0$, so the differentiation limit holds along all such radii.

For the ball estimate, let $h\ge 0$ be integrable and suppose its closed-ball averages tend to zero at a fixed $x$. For each $\eta>0$ there is $B\ge 0$ such that for every $r>0$,
$$
\int_{\overline B(x,r)} h\,d\mu\le \eta r^d+B r^{d+1}. \qquad (1)
$$
Indeed, let $V=\mathrm{vol}(B(0,1))$ for the open unit ball. Translation and scaling of Euclidean volume give $\mathrm{vol}(\overline B(x,r))=V r^d$ for $r>0$, using equality of the volumes of the open and closed balls. For some $\delta>0$ and every $0<r<\delta$, the average of $h$ is at most $\eta/(V+1)$. Using $\mu(\overline B(x,r))\le V r^d$, multiplying by the ball's $\mu$-measure gives a bound of $V r^d\eta/(V+1)\le\eta r^d$. If the measure is zero, the integral is zero and the same bound holds. For $r\ge\delta$, set $B=(\int h\,d\mu)/\delta^{d+1}$. Nonnegativity bounds the ball integral by the total, which equals $B\delta^{d+1}\le Br^{d+1}$. Together these bounds prove (1).

### Integrating the Gaussian bound

Fix $x$, let $s>0$ and suppose a function $k$ satisfies
$$
0\le k(y)\le C s^{-d}\exp\!\left(-\frac{\|x-y\|^2}{cs^2}\right)
$$
for $\mu$-almost every $y$. Suppose $h$ satisfies (1) with $\eta,B\ge0$, with $h\ge0$ and both $h$ and $kh$ integrable. Put $q=\exp(-1/c)$, so $0<q<1$. Given $y$, set $z=\|x-y\|/s$ and $n=\lfloor z\rfloor$. Then $z<n+1$ and $z^2\ge n$. For $n=0$ the latter follows from nonnegativity of the square, and for $n\ge1$ it follows from $z^2\ge z\ge n$. Hence $y\in\overline B(x,(n+1)s)$ and $\exp(-z^2/c)\le q^n$.

Writing $R_n=(n+1)s$ and $A_n=Cs^{-d}q^n$, the single term indexed by this $n$ bounds $k(y)h(y)$ from above wherever the Gaussian bound holds. All terms are nonnegative, so
$$
k(y)h(y)\le \sum_{n=0}^{\infty} A_n\mathbf 1_{\overline B(x,R_n)}(y)h(y)
\quad\text{for }\mu\text{-almost every }y.
$$
Every term is almost everywhere measurable since $h$ is integrable and the balls are closed. Monotone convergence for nonnegative integrals allows termwise integration. By (1) and $n+1\ge1$, each term has integral at most
$$
\begin{aligned}
A_n(\eta R_n^d+B R_n^{d+1})
&=Cq^n\bigl(\eta(n+1)^d+Bs(n+1)^{d+1}\bigr)\\
&\le C(\eta+Bs)(n+1)^{d+1}q^n.
\end{aligned}
$$
The series $S=\sum_{n=0}^{\infty}(n+1)^{d+1}q^n$ is finite and nonnegative. The imported summability theorem for powers times a geometric sequence applies to $n^{d+1}q^n$ because $|q|<1$. Shifting the index by one and multiplying by $q^{-1}$ gives the series defining $S$. Thus the integrated upper bound is finite, and the nonnegative integral inequality gives the ordinary real integral estimate
$$
\int k(y)h(y)\,d\mu(y)\le CS(\eta+Bs). \qquad (2)
$$

### Initial-time limit

Fix $x$ in the full-$\mu$-measure set where $x\in\Omega$, the mass limit holds, and the differentiation limit holds. The first property follows because $\Omega$ is measurable and $\mu$ is its restricted volume. For every $0<t\le1$, the bounds apply at this $x$ for $\mu$-almost every $y$, since $y\in\Omega$ almost everywhere. The section $K(t,x,\cdot)$ is measurable and has absolute value bounded almost everywhere by $Ct^{-d/2}$, since the Gaussian factor is at most one. Multiplying it by any integrable function therefore gives an integrable function. In particular this applies to $f$, the constant function $f(x)$, their difference, and $h(y)=|f(y)-f(x)|$. The constant is integrable because $\mu$ is finite.

Take $s=\sqrt t$, so $s^2=t$ and $s^d=t^{d/2}$. The differentiation limit for $f$ supplies the vanishing ball averages of $h$. For every $\eta>0$ use (1) to choose $B$ and apply (2) to $k(y)=K(t,x,y)$. The triangle inequality for integrals and nonnegativity of $k$ almost everywhere give
$$
\left|\int K(t,x,y)(f(y)-f(x))\,d\mu(y)\right|
\le\int K(t,x,y)h(y)\,d\mu(y)
\le CS(\eta+B\sqrt t).
$$
Given $\varepsilon>0$, let $M=CS$ and choose $\eta=\varepsilon/(2(M+1))$. Then $M\eta\le\varepsilon/2$, and the right-hand bound tends to $M\eta$ as $t\downarrow0$, with $B$ fixed by this choice of $\eta$. Thus the error integral tends to zero. For $0<t\le1$, integrability and linearity give
$$
\int K(t,x,y)f(y)\,d\mu(y)
=
\int K(t,x,y)(f(y)-f(x))\,d\mu(y)
+f(x)\int K(t,x,y)\,d\mu(y).
$$
The mass hypothesis gives the limit $f(x)$ of the second term, so the sum tends to $f(x)$. The time range $0<t\le1$ contains all sufficiently small positive times, which proves the asserted limit for almost every $x$.

Lean checks the closed inequalities $-1<0$ in the reals for the sign of the exponent defining $q$ and $1\le 2$ in the extended nonnegative reals for the inclusion of $L^2$ in $L^1$ on a finite measure space.

## Lean statements

- `OMA.S_mo_206067.Point` is the Euclidean space of real vectors with $d$ coordinates.
- `OMA.S_mo_206067.main` states the kernel criterion with restricted volume, the positive-time measurability and small-time Gaussian hypotheses, and the two almost-everywhere limits. [Lean statement](statement.lean)
- `heat_ball_averages` obtains the closed-ball differentiation limit for integrable data, and `heat_ball_bounds` turns it into (1) for nonnegative integrands under a measure dominated by volume.
- `heat_ring_locate` locates each distance at scale $s$ and bounds its Gaussian factor by a geometric weight. `heat_weight`, `heat_weight_nonneg`, and `heat_weight_summable` define the weights in $S$ and establish their nonnegativity and summability.
- `heat_gaussian_integral_le` proves (2) by integrating the sum of ball indicators with their weights.
- `OMA.solution` has the type of `OMA.S_mo_206067.main` and proves the limit by combining the Gaussian error estimate with the mass hypothesis. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/206067>) — anonymous  
Formal statement — credited to @romechenko
