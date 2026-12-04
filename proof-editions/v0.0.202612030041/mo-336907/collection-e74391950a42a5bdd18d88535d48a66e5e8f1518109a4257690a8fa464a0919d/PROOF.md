# A lower-tail bound at $l/16$ for a squared function

## Source and exact scope

The MathOverflow problem asks how to lower-bound the least eigenvalue of the sample covariance $X^\top X/n$ by a constant times the least eigenvalue of the population covariance $\Sigma$. It quotes Wainwright's lower-tail bound for the normalized least singular value of $X$, whose threshold includes the trace correction $\sqrt{\operatorname{tr}(\Sigma)/n}$, and asks whether a similar result holds for subgaussian random vectors. The supplied LeftToSolve API entry credits aurora_borealis for the problem. [MathOverflow problem](https://mathoverflow.net/questions/336907)

This supporting result proves the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. When the trace parameter is at most one quarter of $nl$, every function value that meets or exceeds the input threshold is large enough for its square to reach one sixteenth of $l$. The measure of the event that the square falls below that level is bounded by the same $p$ assumed for the original lower tail. The theorem applies to an arbitrary measure and real-valued function, with $n$ a positive real parameter and $p$ an extended nonnegative real. Both event measures are defined without assuming that the function or events are measurable.

For sample covariance, the intended parameters are $l=\lambda_{\min}(\Sigma)$, $t=\operatorname{tr}(\Sigma)$, and $n$ the sample size, with $s$ the least singular value of $X$ divided by $\sqrt n$. The threshold specializes the quoted formula to $\delta=1/4$. The covariance application also needs an external concentration estimate at that threshold and the identity $s^2=\lambda_{\min}(X^\top X/n)$ in the applicable matrix setting. A subgaussian application would likewise require an estimate for the input event.

**Theorem.** For any measurable space $\Omega$, measure $\mu$ on $\Omega$, function $s\colon\Omega\to\mathbb R$, real parameters $l,t,n$, and $p\in[0,\infty]$, assume $l>0$, $t\ge 0$, $n>0$, and $4t\le nl$. Set

$$
T=\sqrt l\left(1-\frac14\right)-\sqrt{\frac tn}.
$$

If $\mu(\{\omega\in\Omega:s(\omega)\le T\})\le p$, then $s(\omega)^2\ge l/16$ for every $\omega\in\Omega$ with $s(\omega)\ge T$, and $\mu(\{\omega\in\Omega:s(\omega)^2<l/16\})\le p$.

## Proof

Since $n>0$, dividing $4t\le nl$ by $4n$ gives $t/n\le l/4$. Monotonicity of the real square root gives $\sqrt{t/n}\le\sqrt{l/4}$. The identity $(\sqrt l)^2=l$ gives $l/4=(\sqrt l/2)^2$. Since $\sqrt l/2\ge 0$, it follows that $\sqrt{l/4}=\sqrt l/2$. Consequently,

$$
T\ge \frac34\sqrt l-\frac12\sqrt l=\frac14\sqrt l.
$$

Suppose $T\le s(\omega)$. Then $0\le \sqrt l/4\le s(\omega)$. Squaring preserves order on nonnegative reals, and $(\sqrt l/4)^2=l/16$, so $l/16\le s(\omega)^2$.

Now suppose $s(\omega)^2<l/16$. The pointwise implication just proved rules out $T\le s(\omega)$, so $s(\omega)<T$ and hence $s(\omega)\le T$. This proves inclusion of the event where the square is below $l/16$ in the assumed lower-tail event. By monotonicity of measure under inclusion,

$$
\mu(\{\omega:s(\omega)^2<l/16\})
\le \mu(\{\omega:s(\omega)\le T\})
\le p.
$$

## Lean statements

- `OMA.S_mo_336907.main` states the pointwise implication and measure bound under the trace condition and the assumed tail bound. [Lean statement](statement.lean)
- `mo336907_threshold` is the private lemma showing that $T\ge\sqrt l/4$ from $l>0$, $n>0$, and $4t\le nl$. Lean's real square root is monotone on all real arguments, so the lemma can be stated without $t\ge 0$.
- `OMA.solution` proves the type of `OMA.S_mo_336907.main` using the threshold lemma, monotonicity of squaring on nonnegative reals, and monotonicity of measure. [Lean proof](proof.lean)
