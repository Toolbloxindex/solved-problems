# A sparse distributional exponential series vanishing on an interval has zero coefficients

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/487650) (2025).

**Theorem.** Let $\Lambda\subset\mathbb R$ be discrete, with $\limsup_{R\to\infty}\#(\Lambda\cap[-R,R])/(2R)=0$, interpreting infinite counts as $+\infty$. Let $(c_\lambda)_{\lambda\in\Lambda}$ be square summable. Suppose $\sum_\lambda c_\lambda e^{i\lambda x}$ converges as a net of finite partial sums against every complex Schwartz test to the pairings of a tempered distribution. If this distribution vanishes on some nonempty open interval, every coefficient is zero.

## Proof

Fix a frequency $a$. Choose a smooth bump $g$ of integral one supported strictly inside the interval of vanishing, and choose $L>0$ so that the support of $g(\cdot-t)$ stays in the interval for $|t|<L$. For $b=\lambda-a$, set $d_b=c_\lambda\int e^{ibx}g(x)\,dx$. Testing with $e^{-iax}g(x-t)$ gives $\sum_b d_b e^{ibt}=0$ for $|t|<L$. At $t=0$ the net of finite partial sums of $\sum_b d_b$ converges. Unconditional summability of complex numbers implies absolute summability, so the new series converges uniformly. The chosen normalization gives $d_0=c_a$.

The density hypothesis implies every bounded interval has finite count and the normalized counts tend to zero. This also holds after translating the frequency set, since a centered interval of radius $R$ in the translated set lies in one of radius $R+|a|$ in the original set.

For $R>0$, set $T_R=\{b:0<|b|\le R\}$ and $n=\lfloor LR/8\rfloor$. Apply $n$ centered averages over $[-2/R,2/R]$ to the series. Then, for each $b\in T_R$, apply the operator
$$
f(x)\longmapsto\frac{f(x+1/R)-e^{ib/R}f(x)}{1-e^{ib/R}}.
$$
The value at zero of the final function is zero for large $R$. All evaluations come from within distance $2n/R+\#T_R/R<L$ of zero. Each operator preserves constant functions, and the difference for $b$ kills frequency $b$.

For $|b|>R$, each average contributes the multiplier $\sin(2b/R)/(2b/R)$ of absolute value at most $1/2$. The difference operators together contribute at most
$$
P_R=\prod_{b\in T_R}\frac{2}{|1-e^{ib/R}|}.
$$
This product is $\exp(o(R))$. To see this, on $|b|\le R$ the denominator is bounded below by a fixed positive multiple of $|b|/R$. With $N(t)=\#\{b:0<|b|\le t\}=o(t)$, the sum of $\log(R/|b|)$ over $T_R$ is $\int_0^R N(t)\,dt/t$. There is a positive smallest distance from zero if nonzero frequencies exist, and for each $\varepsilon>0$ the part of the integral beyond a sufficiently large fixed bound is at most $\varepsilon R$. The initial part is finite. Including the constant factor per term therefore gives $\log P_R=o(R)$.

Absolute summability justifies applying the operators term by term. The vanished value at zero is the sum of $d_0$ and the remaining high-frequency terms, so
$$
|d_0|\le 2^{-n} P_R \sum_b |d_b|\longrightarrow 0.
$$
This coefficient is zero. Since $a$ was arbitrary, the original series has all coefficients zero.

## Lean statements

- `OMA.S_mo_487650.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-487650/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-487650/proof.lean).
