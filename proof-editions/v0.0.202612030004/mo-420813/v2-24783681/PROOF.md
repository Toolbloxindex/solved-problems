# A counterexample to a fourth-power variance bound for Brownian embeddings

## Source and exact scope

[Dor's MathOverflow problem (2022)](https://mathoverflow.net/questions/420813) asks whether coupling a centered square-integrable random variable to a standard normal within distance $\varepsilon$ almost surely yields a Brownian stopping-time embedding with variance at most $C\varepsilon^4$. The audited statement allows a new probability space for the embedding, asks for equality in law, and requires a finite nonnegative stopping time in $L^2$. The Brownian motion is adapted to the stopping-time filtration and its future increments are independent of the past $\sigma$-algebra.

**Counterexample.** There is no universal $C>0$ with this property: for every centered square-integrable real $X$ and $\varepsilon\ge0$ admitting a joint law of $(X,Z)$ with $Z$ standard normal and $|X-Z|\le\varepsilon$ almost surely, there is such an embedding $B_\tau$ with $\operatorname{Var}(\tau)\le C\varepsilon^4$.

## Proof

### A coupled law with a first-order sine moment

Let $Z$ be standard normal and $a=\exp(-1/2)$. Define
$$
X_\varepsilon=Z+\frac{\varepsilon}{2}(\cos Z-a).
$$
The Gaussian characteristic function gives $\mathbb E\cos Z=a$, $\mathbb E\sin Z=0$ and $\mathbb E\cos(2Z)=\exp(-2)$. Consequently $X_\varepsilon$ is centered. It is square-integrable because its difference from $Z$ is bounded by $\varepsilon$, as $0<a<1$ and $|\cos Z|\le1$. Their joint law gives the required coupling.

For $|h|\le\varepsilon$, the derivative bound on cosine gives $|\sin(x+h)-\sin x-h\cos x|\le h^2/2\le\varepsilon^2$. Applying it with $h=\varepsilon(\cos Z-a)/2$ and using $\cos^2 Z=(1+\cos(2Z))/2$ yields
$$
\mathbb E\sin X_\varepsilon\ge b\varepsilon-\varepsilon^2,\qquad
b=\tfrac14(1-\exp(-1))^2>0.
$$

### The sine moment of a stopped Brownian motion

Let $\tau$ be a candidate stopping time and put $m=\mathbb E\tau$, $T=m+1$ and $\sigma=\min(\tau,T)$. Set $M_t=\exp((t-m)/2)\sin B_t$. For $s\le t$, the sine addition formula and the Gaussian law of $B_t-B_s$ give
$$
\mathbb E[\sin B_t\mid\mathcal F_s]
=\exp(-(t-s)/2)\sin B_s.
$$
Here independence from $\mathcal F_s$ factors the sine and cosine terms, with the increment's sine expectation zero. Therefore $M$ has the martingale identity at deterministic times.

In the checked argument, integrate this identity over $\{\tau>jd\}\in\mathcal F_{jd}$ at successive mesh points $jd$ for a uniform mesh of size $d=T/N$. The random time $d\min(j,\lceil\tau/d\rceil)$ changes to the next grid point at step $j$ exactly on $\{\tau>jd\}$. Each step leaves the expected payoff unchanged. At the initial time it is zero since $B_0=0$ almost surely. Thus $\mathbb E M_{d\min(N,\lceil\tau/d\rceil)}=0$. These times converge to $\sigma$ as $N\to\infty$ because their distance from $\sigma$ is at most $d$. Almost-sure path continuity and the uniform bound $\exp((T-m)/2)$ on the payoffs yield $\mathbb E M_\sigma=0$ by dominated convergence.

The difference $|\sin B_\tau-\sin B_\sigma|$ vanishes for $\tau\le T$ and is at most $2\le2|\tau-m|$ otherwise. Since $|\sigma-m|\le|\tau-m|$ and $(\sigma-m)/2\le1/2$, the mean value theorem gives
$$
|\sin B_\sigma-M_\sigma|\le \exp(1)|\tau-m|.
$$
Taking expectations and using the zero payoff at $\sigma$ gives $|\mathbb E\sin B_\tau|\le K\,\mathbb E|\tau-m|$ for $K=2+\exp(1)$.

### Contradiction for each proposed constant

Given $C>0$, take $\varepsilon=b/[2(1+K(1+C))]$. If $\operatorname{Var}(\tau)\le C\varepsilon^4$, apply $|z|\le z^2/\varepsilon^2+\varepsilon^2$ to $z=\tau-m$. Expanding $(|z|-\varepsilon^2)^2\ge0$ gives the stronger bound $2|z|\le z^2/\varepsilon^2+\varepsilon^2$. After integration it gives $\mathbb E|\tau-m|\le(1+C)\varepsilon^2$. Equality in law of $X_\varepsilon$ and $B_\tau$ then gives
$$
b\varepsilon-\varepsilon^2\le K(1+C)\varepsilon^2.
$$
Dividing by $\varepsilon$ and rearranging would give $b\le(1+K(1+C))\varepsilon=b/2$, contradicting $b>0$.

## Lean statements

`OMA.S_mo_420813.main` states the uniform embedding bound. Within the same namespace, `quant_witness` verifies the coupled law and its sine moment, and `quant_stopped_sine` proves the bound for all candidate stopping times. `OMA.disproof` uses them to refute the universal constant. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-420813/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-420813/proof.lean)
