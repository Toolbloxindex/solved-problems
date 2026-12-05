# A truncation bound for sample averages of the exponential factor in a centered Gaussian density ratio with two positive-definite covariances in finite dimension, an assumed determinant-ratio mean, a nonempty i.i.d. sample from the denominator Gaussian, and positive cutoff and deviation thresholds

## Source and exact scope

The problem asks for a concentration inequality for the sample average of the exponential part of a ratio of two centered Gaussian densities. It gives the mean as the ratio of the square roots of the covariance determinants and proposes optional bounds on the maximum absolute entries of the covariances and the sum of absolute entries of the difference of their inverses. The catalogue credits Wuchen for the problem. The upstream repository records the statement credited to @marcusbuffett at commit `e4e9863cb11c7d92bd5dc51db23b154376b5e5a8`. [MathOverflow problem 244891](https://mathoverflow.net/questions/244891)

For two positive-definite covariance matrices in any finite dimension, take any positive number of independent draws from the centered Gaussian in the denominator. Assuming the given mean identity, the theorem bounds the chance that the sample average differs from that mean by at least a chosen positive amount. At any positive cutoff, the bound adds a term that decreases inversely with the sample size to a term given by the expected excess of the weight above the cutoff.

**Theorem.** Let $d,n$ be natural numbers with $n>0$, and let $P,Q$ be positive-definite real $d\times d$ matrices. Let $\nu$ be the centered Gaussian law with covariance $Q$ on $\mathbb R^d$, and let $\mu=\nu^{\otimes n}$ be the law of the independent sample $(x_1,\ldots,x_n)$. Define the weight $w$ and the mean parameter $m$ by
$$
w(x)=\exp\!\left(-\tfrac12 x^\top(P^{-1}-Q^{-1})x\right),
\qquad
m=\frac{\sqrt{\det P}}{\sqrt{\det Q}}.
$$
Assume $\int w\,d\nu=m$. Then for every $R>0$ and $t>0$,
$$
\mu\!\left\{(x_i)_{i=1}^n :
\left|\frac1n\sum_{i=1}^n w(x_i)-m\right|\ge t\right\}
\le
\frac{R^2}{nt^2}+
\frac4t\int \max\{w(x)-R,0\}\,d\nu(x).
$$
The event probability is taken as a real number.

## Proof

### Sample averages and the bounded estimate

Work first with a probability measure $\nu$ on any measurable space and let $\mu=\nu^{\otimes n}$. For a real function $f$ write $\overline f(x)=n^{-1}\sum_{i=1}^n f(x_i)$. A coordinate projection sends $\mu$ to $\nu$, so if $f$ is integrable under $\nu$, each $f(x_i)$ is integrable under $\mu$ and has integral $\int f\,d\nu$. Linearity gives
$$
\int \sum_{i=1}^n f(x_i)\,d\mu(x)=n\int f\,d\nu.
$$

Suppose first that $f$ is measurable and $0\le f\le R$. Put $X_i(x)=f(x_i)$ and $S=\sum_{i=1}^n X_i$. The $X_i$ are measurable and square integrable by boundedness on a probability space, and their finite sum is square integrable. The product law gives independence of the coordinate functions $X_i$. For $u_i=\int X_i\,d\mu$, the pointwise inequality $X_i^2\le R X_i$ gives
$$
\operatorname{Var}_\mu(X_i)
=\int X_i^2\,d\mu-u_i^2
\le R u_i-u_i^2
=\frac{R^2}{4}-(u_i-R/2)^2
\le\frac{R^2}{4}.
$$
The variance of $S$ is the sum of all pairwise covariances. Each off-diagonal covariance is zero by independence and square integrability, and each diagonal covariance is the corresponding variance. Thus $\operatorname{Var}_\mu(S)\le nR^2/4$.

The sum has mean $n\int f\,d\nu$. Since $n>0$, an absolute deviation of the average of at least $t/2$ gives an absolute deviation of $S$ from its mean of at least $nt/2$. Apply Chebyshev's inequality to the square-integrable sum at the positive threshold $nt/2$. Its bound is finite and nonnegative, so it also bounds the real-valued probability used here. We obtain
$$
\mu\!\left\{\left|\overline f-\int f\,d\nu\right|\ge t/2\right\}
\le \frac{n R^2/4}{(nt/2)^2}
=\frac{R^2}{nt^2}.
$$

### Truncation and the excess above the cutoff

Now take any nonnegative measurable integrable $f$. Define
$$
F=\min\{f,R\},\qquad G=\max\{f-R,0\},
\qquad a=\int F\,d\nu,\qquad b=\int G\,d\nu.
$$
The minimum and maximum preserve measurability and integrability here. In particular, $0\le F\le R$ and $0\le G\le f$. If $f(x)\le R$ then $F(x)=f(x)$ and $G(x)=0$. If $f(x)>R$ then $F(x)=R$ and $G(x)=f(x)-R$. Hence $f=F+G$, $\int f\,d\nu=a+b$, and $\overline f=\overline F+\overline G$.

By the triangle inequality and nonnegativity of both $\overline G$ and $b$,
$$
\left|\overline f-\int f\,d\nu\right|
\le |\overline F-a|+|\overline G-b|
\le |\overline F-a|+\overline G+b.
$$
If the left side is at least $t$, then $|\overline F-a|\ge t/2$ or $\overline G+b\ge t/2$, since otherwise the right side is strictly less than $t$. The bounded estimate applies to the first event because $0\le F\le R$.

For the second event, $H=\overline G+b$ is nonnegative and integrable under $\mu$. The coordinate integral formula gives $\int\overline G\,d\mu=b$, and the constant $b$ integrates to $b$ because $\mu$ is a probability measure. Markov's inequality at $t/2>0$ therefore gives
$$
\mu\{H\ge t/2\}\le\frac{\int H\,d\mu}{t/2}=\frac{4b}{t}.
$$
The union bound adds these two estimates and gives the stated bound with $f$ in place of $w$ and $\int f\,d\nu$ in place of $m$.

### Applying the estimate to the Gaussian weight

For fixed $P,Q$, the quadratic expression in $w$ is a finite sum of products of coordinate functions and real constants. It is continuous, and the exponential is continuous and nonnegative, so $w$ is measurable and nonnegative. Positive definiteness gives $\det P>0$ and $\det Q>0$, hence $m>0$. Lean's real integral is defined to be zero for a function that fails to be integrable. The assumed identity $\int w\,d\nu=m>0$ therefore implies integrability. Apply the truncation bound with $f=w$ and the Gaussian probability law $\nu$, then substitute $m$ for the mean.

## Lean statements

- `OMA.S_mo_244891.weight` defines the exponential factor of the density ratio.
- `OMA.S_mo_244891.main` states the Gaussian concentration bound under positive definiteness, positive sample size, the determinant-ratio mean identity, and positive $R$ and $t$. [Lean statement](statement.lean)
- In namespace `OMA.Mo244891Proof`, `sampleAverage` defines the empirical average. The lemmas `integrable_sample_coord` and `integral_sample_sum` give integrability of each coordinate evaluation and the integral formula for the sum under the product law.
- In the same namespace, `bounded_sample_bound` bounds deviations at $t/2$ for a measurable function taking values in $[0,R]$. The lemma `truncated_sample_bound` bounds deviations at $t$ for any nonnegative measurable integrable function by adding the expected-excess term.
- `OMA.solution` proves the type of `OMA.S_mo_244891.main` by applying `truncated_sample_bound` to the Gaussian weight. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/244891>) — Wuchen  
Formal statement — credited to @marcusbuffett
