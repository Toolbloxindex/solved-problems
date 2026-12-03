# A counterexample to first-order localization of the exterior heat norm

## Source and exact scope

Léo Monsaingeon asked whether the first variation of the heat evolution in $L^p$ is concentrated on the initial support. Equation (1) of the source divides the exterior $L^p$ norm itself by time. The formal statement takes the closed essential support to be the support of Lebesgue measure restricted to the nonzero set of the datum. [MathOverflow 145067 (2013)](https://mathoverflow.net/questions/145067).

**Counterexample.** There are $d\ge1$, $1<p<\infty$, a closed set $E\subset\mathbb R^d$ of positive finite Lebesgue measure, and a nonnegative almost everywhere function $u_0\in L^1\cap L^p$ with essential support $E$, for which
$$
\frac{\|G_t*u_0\|_{L^p(\mathbb R^d\setminus E)}}{t}
$$
fails to tend to zero as $t\downarrow0$, where $G_t(z)=(4\pi t)^{-d/2}\exp(-\|z\|^2/(4t))$.

## Proof

Identify one-dimensional Euclidean space with $\mathbb R$ by its single coordinate, which preserves distances and Lebesgue measure. Take $d=1$, $p=2$, and $u_0=\mathbf 1_{[-1,0]}$. This nonnegative function is in $L^1\cap L^2$. The support of Lebesgue measure restricted to $[-1,0]$ is contained in the interval. Every interior point belongs to the support because every neighborhood meets the interval in positive measure. By closedness the support is $E=[-1,0]$, of measure one.

Put $c=e^{-1}/\sqrt{4\pi}>0$. Fix $0<t\le1$ and $x\in(0,t]$. For $y\in[-t,0]$, we have $u_0(y)=1$ and $|x-y|\le2t$. Thus $(x-y)^2/(4t)\le t\le1$, and $G_t(x-y)\ge c/\sqrt t$. At fixed $t>0$ the Gaussian is bounded by $(4\pi t)^{-1/2}$, so its product with the datum in the convolution is integrable. The integrand is nonnegative, and integration over the length-$t$ interval $[-t,0]$ gives $(G_t*u_0)(x)\ge c\sqrt t$.

The interval $(0,t]$ lies in $E^c$ and has measure $t$. The norm of $G_t*u_0$ on $E^c$ is therefore at least that of $c\sqrt t\,\mathbf 1_{(0,t]}$, which in $L^2$ is $c\sqrt t\,\sqrt t=ct$. The quotient stays at least $c>0$ for all $0<t\le1$. This excludes convergence to zero, including with the extended nonnegative norm used in the formal statement.

## Lean statements

`OMA.S_mo_145067.main` states the universal localization limit, and `OMA.disproof` refutes it. `HeatLeak145067.kernel_lower`, `HeatLeak145067.evolution_lower`, and `HeatLeak145067.norm_lower` establish the three lower bounds. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030006/results/mo-145067/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030006/results/mo-145067/proof.lean).
