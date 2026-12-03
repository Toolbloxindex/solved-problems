# An interval of vanishing for a sparse exponential series

Let $\Lambda\subset\mathbb R$ be discrete with $\#(\Lambda\cap[-R,R])=o(R)$, and let $(c_\lambda)_{\lambda\in\Lambda}$ be square summable. If the distribution $\sum_\lambda c_\lambda e^{i\lambda x}$ vanishes on an open interval, every coefficient is zero.

Fix a frequency $a$ whose coefficient is to be tested. Translate and modulate the distribution so that the gap is centered at zero and the frequency $a$ moves to zero. Convolve with a smooth compactly supported function of integral one, with support small enough to leave a gap $(-L,L)$ for some $L>0$. Convolution preserves the coefficient at zero. Its Fourier multiplier decreases faster than any power, so the counting bound and Cauchy–Schwarz make the new coefficients absolutely summable. Write these coefficients as $d_b$, where $b\in\Lambda-a$.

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

[Source problem](https://mathoverflow.net/questions/487650)
