# A one-coordinate counterexample to the norm-tail form of McDiarmid’s inequality

## Source and exact scope

Manuel Schmidt’s 2014 MathOverflow problem asks whether McDiarmid’s inequality extends to functions with values in a normed space when coordinate changes are bounded in norm. The scalar tail in the problem is one-sided, and the displayed denominator is $\sum_i c_i$. [MathOverflow problem](https://mathoverflow.net/questions/186728)

The source leaves the tail event for normed-space values unspecified. The upstream statement, credited to Brandon Bodily (@brandonbodily), uses the event $\|f-\mathbb E f\|>t$ and the standard squared denominator $\sum_i c_i^2$. The counterexample refutes this interpretation. The witness has $c_0=1$, so it also refutes the norm-tail bound with the denominator printed in the source.

The coordinates are indexed by $\mathrm{Fin}(n)=\{0,\ldots,n-1\}$, empty when $n=0$. Each coordinate has a probability law $\mu_i$ on the same measurable space $X$, and the joint law $P$ is their product. Write $x^{(i\leftarrow y)}$ for the point obtained from $x$ by replacing coordinate $i$ with $y$. The expectation is the Bochner integral with respect to $P$. The measure comparison is in the extended nonnegative reals, with the exponential embedded there. Lean takes division by zero to be zero, so a zero denominator gives a right-hand side of $1$.

**Counterexample.** The following universal assertion is false. For every $n\in\mathbb N$, measurable space $X$, family of probability measures $(\mu_i)_{i\in\mathrm{Fin}(n)}$ on $X$, complete real normed space $M$, strongly measurable function $f:X^{\mathrm{Fin}(n)}\to M$, and family of real numbers $(c_i)_{i\in\mathrm{Fin}(n)}$ satisfying

$$
\|f(x)-f(x^{(i\leftarrow y)})\|\le c_i
\qquad\text{for every }x\in X^{\mathrm{Fin}(n)},\ i\in\mathrm{Fin}(n),\ y\in X,
$$

the product law $P=\bigotimes_i\mu_i$ satisfies, for every real $t>0$,

$$
P\bigl(\{x:\|f(x)-\textstyle\int f\,dP\|>t\}\bigr)
\le \exp\!\left(\frac{-2t^2}{\sum_{i\in\mathrm{Fin}(n)} c_i^2}\right).
$$

## Proof

Take $n=1$, let $X=\{\mathrm{false},\mathrm{true}\}$ with the discrete measurable structure, and put the uniform law $\mu_0$ on $X$. This is a probability measure. Take $M=\mathbb R$, which is a complete real normed space with norm given by absolute value. Set $c_0=1$ and define

$$
f(x)=
\begin{cases}
\tfrac12 & \text{if }x_0=\mathrm{true},\\
-\tfrac12 & \text{if }x_0=\mathrm{false}.
\end{cases}
$$

This is a measurable simple function, since its two fibers are measurable in the discrete domain. In particular it is strongly measurable.

The only update index is $0$. If $y=x_0$, the norm of the change is $0$. If $y\ne x_0$, the change is from one of $\pm\tfrac12$ to the other, so its norm is $1$. Lean checks all four choices of $(x_0,y)\in X^2$, obtaining $0$ in the two matching cases and $1$ in the two differing cases. All four satisfy the required bound.

For each $b\in X$, the singleton containing the constant point $x_0=b$ is the product rectangle with its only factor equal to $\{b\}$. By the product measure formula on measurable rectangles, its $P$-mass is $\mu_0(\{b\})=1/2$. The integral of $f$ is a finite sum because $f$ is a simple function on this two-point probability space. Both values are finite and both masses are $1/2$, so $f$ is integrable. The finite-space integral formula gives

$$
\int f\,dP=\tfrac12\cdot\tfrac12+\tfrac12\cdot(-\tfrac12)=0.
$$

This arithmetic is machine-checked in Lean.

Take $t=1/4$. For each of the two values of $x_0$, Lean checks that $t<|f(x)-0|$ by evaluating the latter to $1/2$. The event is therefore the whole space and has probability $1$. The sum in the denominator has the sole term $c_0^2=1$. Lean checks $1/4>0$ and $-2(1/4)^2/1=-1/8<0$ by rational arithmetic. Since the exponential is strictly increasing and $\exp(0)=1$, the proposed bound is $\exp(-1/8)<1$. This strict inequality is preserved in the extended nonnegative reals because the exponential is positive. The claimed upper bound would thus make $1$ at most a number strictly below $1$.

## Lean statements

- `OMA.S_mo_186728.main` states the universal norm-tail inequality with the squared denominator. [Lean statement](statement.lean)
- `McDiarmidCounterexample.marginal` and `McDiarmidCounterexample.sample` define the one-coordinate uniform Boolean law and the real-valued function taking values $\pm 1/2$. An instance supplies the probability-measure property. [Lean proof](proof.lean)
- `McDiarmidCounterexample.measurable_sample` proves strong measurability, and `McDiarmidCounterexample.bounded_changes` proves the coordinate bound of $1$.
- `McDiarmidCounterexample.singleton_mass` computes the mass of each of the two points as $1/2$, and `McDiarmidCounterexample.mean_zero` computes the Bochner integral as $0$.
- `OMA.disproof` negates the type of `OMA.S_mo_186728.main` by applying the proposed inequality to this example at $t=1/4$.
