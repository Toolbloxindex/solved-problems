# Globally Lipschitz functions vanishing at zero induce Lipschitz superposition maps on $L^2$

## Source and exact scope

The MathOverflow problem *Superposition operator from Sobolev space to Lebesgue space*, credited in the catalogue to Saj_Eda, asks for conditions on a function $f\colon\mathbb R\to\mathbb R$ under which $F(w)(x,y)=f(w(x,y))$ is well defined and under which it is differentiable as a map from $H^1(\Omega)$ to $L^2(\Omega)$. The source takes $\Omega$ to be a bounded, connected set in $\mathbb R^2$ with smooth boundary. [Source problem](https://mathoverflow.net/questions/310304)

The upstream repository contains the statement submitted by @Genbox at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. On any measure space, applying a globally $K$-Lipschitz real function that vanishes at zero to the values of a square-integrable function again gives a square-integrable function. On $L^2$ equivalence classes, the output distance is at most $K$ times the input distance.

This is a supporting result for the well-posedness question. With Lebesgue measure on the source domain, the inclusion $H^1(\Omega)\subseteq L^2(\Omega)$ allows the superposition map to be restricted to $H^1(\Omega)$. This gives a sufficient condition for well-posedness. The differentiability question is outside the scope of the theorem.

Here $\operatorname{MemLp}(u,2,\mu)$ means that $u$ is almost everywhere strongly measurable and has finite $L^2(\mu)$ norm. The space $L^2(\mu)$ consists of the corresponding almost-everywhere equivalence classes.

**Theorem.** Let $\Omega$ be any type equipped with a measurable space structure, let $\mu$ be any measure on it, and let $K\ge 0$. Suppose $f\colon\mathbb R\to\mathbb R$ satisfies $f(0)=0$ and $|f(a)-f(b)|\le K|a-b|$ for all $a,b\in\mathbb R$. Then for every $u\colon\Omega\to\mathbb R$ with $\operatorname{MemLp}(u,2,\mu)$, one has $\operatorname{MemLp}(f\circ u,2,\mu)$. Moreover, the induced map $T_f\colon L^2(\mu)\to L^2(\mu)$ given by $T_f([u])=[f\circ u]$ satisfies
$$
\|T_f(U)-T_f(V)\|_{L^2(\mu)}
\le K\|U-V\|_{L^2(\mu)}
\qquad\text{for all }U,V\in L^2(\mu).
$$

## Proof

Write $h_f$ for the global Lipschitz hypothesis and $h_0$ for $f(0)=0$. Given $u$ with $\operatorname{MemLp}(u,2,\mu)$, take a strongly measurable function that equals $u$ almost everywhere. Composing it with the continuous function $f$ gives a strongly measurable function that equals $f\circ u$ almost everywhere. Applying $h_f$ to $u(x)$ and $0$ and using $h_0$ gives $|f(u(x))|\le K|u(x)|$ for every $x$. Squaring and integrating gives
$$
\int_\Omega |f(u(x))|^2\,d\mu(x)
\le K^2\int_\Omega |u(x)|^2\,d\mu(x)<\infty.
$$
This is the preservation of $\operatorname{MemLp}$ supplied by Mathlib's `LipschitzWith.comp_memLp`, applied to $h_f$, $h_0$, and the hypothesis on $u$.

If two representatives agree almost everywhere, their compositions with $f$ agree on the same set of full measure. Together with preservation of $\operatorname{MemLp}$, this gives the map on equivalence classes, implemented by Mathlib's `LipschitzWith.compLp`. For representatives $u$ and $v$ of $U$ and $V$, the hypothesis $h_f$ gives
$$
|f(u(x))-f(v(x))|^2\le K^2|u(x)-v(x)|^2.
$$
Integrating and taking square roots gives the asserted norm inequality, since the norms of the two differences are computed from these representatives. The Lean proof applies Mathlib's `LipschitzWith.lipschitzWith_compLp` with $h_f$ and $h_0$ to obtain this Lipschitz bound for the induced map, then packages the two conclusions as a conjunction.

## Lean statements

- `OMA.S_mo_310304.main` states preservation of `MemLp` at exponent $2$ and the Lipschitz bound for the induced $L^2$ map with the same constant $K$. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction with the two Mathlib composition lemmas. [Lean proof](proof.lean)
