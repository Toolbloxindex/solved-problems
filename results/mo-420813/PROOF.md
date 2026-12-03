# A fourth-power variance bound fails for Brownian embeddings

Even when a centered law can be coupled to a standard normal random variable within $\varepsilon$ almost surely, there need not be a Brownian stopping-time embedding with variance at most $C\varepsilon^4$ for a universal constant $C$.

## An asymmetric perturbation of a Gaussian

Let $Z$ be standard normal, set $a=e^{-1/2}$, and define
$$
X_\varepsilon=Z+\frac{\varepsilon}{2}(\cos Z-a).
$$
This variable is centered because $\mathbb E\cos Z=a$, has finite second moment, and satisfies $|X_\varepsilon-Z|\le\varepsilon$. The sine of the perturbed variable detects the asymmetry. Taylor's inequality for sine gives
$$
\mathbb E\sin X_\varepsilon
\ge \frac{\varepsilon}{2}\bigl(\mathbb E\cos^2 Z-a^2\bigr)-\varepsilon^2
= b\varepsilon-\varepsilon^2,
\qquad b=\frac{(1-e^{-1})^2}{4}>0.
$$
Here $\mathbb E\sin Z=0$ and $\mathbb E\cos^2 Z=(1+e^{-2})/2$.

## A bound for any embedding with finite time variance

Let $B$ be Brownian motion relative to the filtration of a stopping time $\tau$ with finite second moment. Put $m=\mathbb E\tau$ and $\sigma=\min(\tau,m+1)$. Gaussian increments independent of the past give a martingale
$$
M_t=e^{(t-m)/2}\sin B_t.
$$
Indeed the conditional expectation of $\sin B_t$ at time $s\le t$ is $e^{-(t-s)/2}\sin B_s$. Bounded optional stopping gives $\mathbb E M_\sigma=0$.

The difference $|\sin B_\tau-\sin B_\sigma|$ is zero when $\tau\le m+1$ and is bounded by $2|\tau-m|$ otherwise. Also,
$$
|\sin B_\sigma-M_\sigma|
\le e\,|\tau-m|,
$$
by $|\sigma-m|\le|\tau-m|$ and the mean value estimate for the exponential at arguments at most $1/2$. Consequently
$$
|\mathbb E\sin B_\tau|\le(2+e)\mathbb E|\tau-m|.
$$
Under the proposed variance bound, $\mathbb E|\tau-m|\le\sqrt C\,\varepsilon^2$ by Cauchy–Schwarz. If $B_\tau$ has the law of $X_\varepsilon$, the two bounds therefore give
$$
b\varepsilon-\varepsilon^2\le(2+e)\sqrt C\,\varepsilon^2.
$$
This fails for sufficiently small positive $\varepsilon$ for each fixed $C$.

[Source problem](https://mathoverflow.net/questions/420813)
