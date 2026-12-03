# Markov’s inequality bounds the upper tail of an integrable count

## Source and exact scope

Igor Rivin’s problem asks for a tail estimate for the number of real zeros of a degree-$N$ random polynomial with Gaussian coefficients and suggests exponential decay in the threshold $m$ in the original Kac case. [MathOverflow problem](https://mathoverflow.net/questions/200811)

The formal declaration is the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). It gives a supporting result for Rivin’s problem. For a random polynomial with an integrable real-zero count, it bounds the tail by the expected count divided by $m$. Applying the theorem to get an estimate in terms of the degree $N$ requires a degree-dependent bound on that expectation.

On any probability space, take a nonnegative integer-valued count whose real-valued version is integrable. For every positive real threshold, the probability of reaching or exceeding it is at most the expected count divided by that threshold.

Write $\mathbb N=\{0,1,2,\ldots\}$ and interpret $Z$ as real-valued inside the integral and the threshold comparison. Write $\mu^{\mathrm{real}}(A)$ for the real value of the measure of $A$, which is finite for every subset here because $\mu$ is a probability measure. Integrability here includes almost-everywhere measurability. The threshold event therefore agrees with a measurable event up to a null set, and its real measure is its probability in the completion of $\mu$.

**Theorem.** For every measurable space $\Omega$ equipped with a probability measure $\mu$, every function $Z:\Omega\to\mathbb N$ whose real-valued version is integrable with respect to $\mu$, and every real $m>0$,

$$
\mu^{\mathrm{real}}\bigl(\{\omega\in\Omega : m\le Z(\omega)\}\bigr)
\le \frac{1}{m}\int_\Omega Z(\omega)\,d\mu(\omega).
$$

## Proof

Let $f$ be the real-valued version of $Z$ and put $A=\{\omega\in\Omega : m\le f(\omega)\}$. Since $m>0$, multiplying the desired inequality by $m$ and commuting the factors on the left gives the equivalent inequality

$$
m\,\mu^{\mathrm{real}}(A)\le \int_\Omega f\,d\mu.
$$

This is the form of Markov’s inequality supplied by Mathlib’s `mul_meas_ge_le_integral_of_nonneg`. The lemma uses integrability and almost-everywhere nonnegativity. Integrability is a hypothesis, and $f$ is nonnegative at every point because $Z$ takes values in $\mathbb N$.

To see the measure comparison in the lemma, take a measurable representative $g$ of $f$, which exists by integrability. The measurable event $B=\{\omega\in\Omega : m\le g(\omega)\}$ agrees with $A$ outside a null set. Each event is contained in the union of the other event with a null set, so monotonicity and subadditivity give equal measures. The integrals of $f$ and $g$ agree by almost-everywhere equality. On $B$ we have $m\le g$, and off $B$ we have $0\le g$ almost everywhere. Thus $m\mathbf{1}_B\le g$ almost everywhere, where $\mathbf{1}_B$ equals one on $B$ and zero elsewhere. The indicator times $m$ is integrable because $\mu$ is finite. Monotonicity of the integral gives

$$
m\,\mu^{\mathrm{real}}(A)
= \int_\Omega m\mathbf{1}_B\,d\mu
\le \int_\Omega g\,d\mu
= \int_\Omega f\,d\mu.
$$

Dividing by $m>0$ gives the stated bound.

## Lean statements

- `OMA.S_mo_200811.main` states the probability bound for an integrable natural-number-valued count at every positive real threshold. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. It clears the positive denominator using `le_div_iff₀`, commutes the factors using `mul_comm`, and applies `mul_meas_ge_le_integral_of_nonneg` with the given integrability and the almost-everywhere nonnegativity supplied by `Nat.cast_nonneg` and `Filter.Eventually.of_forall`. [Lean proof](proof.lean)
