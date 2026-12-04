# An indicator and the nonintegrable weighted square of its Hardy average

## Source and exact scope

The problem, credited to user124297, asks for conditions on an N-function $\Phi$ and a weight $u$ that ensure $\rho_{\Phi,u}(Hf^*)\le C\rho_{\Phi,u}(f^*)$ with a finite constant $C$ independent of $f$. Here $f^*$ is the nonincreasing rearrangement of a nonnegative measurable function on the positive real axis, and $Hg(t)=t^{-1}\int_0^t g(s)\,ds$ for $t>0$. The gauge $\rho_{\Phi,u}(g)$ is the infimum of the $\lambda>0$ for which $\int_0^\infty \Phi(|g(t)|/\lambda)u(t)\,dt\le 1$, with the empty infimum taken as $+\infty$. The problem assumes that $\Phi(2s)$ is comparable to $\Phi(s)$ for large $s$ and that $u(\infty)=\infty$. [MathOverflow problem 371955](https://mathoverflow.net/questions/371955)

The checked theorem is a supporting result for this problem. It treats a single indicator and the weight $u(t)=t$. The integral of the indicator from zero stays at one once the endpoint reaches one. Its weighted square has integral one half on the unit interval, and the weighted square of its Hardy average is nonintegrable beyond one. Under the local integrability reading of the source's weight condition, these identities give an example where the proposed gauge inequality fails despite the stated growth assumptions.

The statement submitted by @Genbox is recorded in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** Let $f\colon\mathbb R\to\mathbb R$ be the indicator of $(-\infty,1]$. With Lebesgue measure, for every real $t\ge 1$,

$$
\int_0^t f(s)\,ds=1.
$$

Also,

$$
\int_0^1 t f(t)^2\,dt=\frac12,
$$

and the function $t\mapsto t\left(t^{-1}\int_0^t f(s)\,ds\right)^2$ is not Lebesgue integrable on $(1,\infty)$.

## Proof

Fix $t\ge 1$. Since $0\le t$, the interval integral from $0$ to $t$ is the Lebesgue integral over $(0,t]$. Integrating the indicator there gives the measure of $(0,t]\cap(-\infty,1]$. Every point of the intersection is positive and at most $1$, and every point of $(0,1]$ is at most $t$. The intersection is therefore $(0,1]$, whose Lebesgue measure is $1-0=1$.

For $0\le t\le 1$, we have $f(t)=1$, so $t f(t)^2=t$ throughout $[0,1]$. The interval integrals agree, and integrating the identity function gives $(1^2-0^2)/2=1/2$.

For $t>1$, the first identity gives $Hf(t)=1/t$. Since $t\ne 0$, the weighted square simplifies to $t(1/t)^2=t^{-1}$. If the weighted square were integrable on $(1,\infty)$, its pointwise equality there with $t^{-1}$ would make $t^{-1}$ integrable on the same interval. The power integrability criterion `integrableOn_Ioi_rpow_iff` says that for a real cutoff $a>0$ and a real exponent $p$, the function $t\mapsto t^p$ is integrable on $(a,\infty)$ exactly when $p<-1$. Taking $a=1$ and $p=-1$ would give $-1<-1$, a contradiction.

For the application to the source problem, take $\Phi(s)=s^2$ for $s\ge 0$ and $u(t)=t$ for $t>0$. The function $\Phi$ has the required integral representation with $\phi(s)=2s$. It is convex, vanishes at zero and is positive for $s>0$. The ratio $\Phi(s)/s=s$ tends to zero as $s$ decreases to zero and tends to infinity as $s$ increases, so $\Phi$ is an N-function. The identity $\Phi(2s)=4\Phi(s)$ gives the required comparability. The weight is positive and locally integrable and tends to infinity. Its total integral is infinite since $\int_0^R t\,dt=R^2/2$ for $R>0$.

The restriction of $f$ to the positive axis is measurable and nonincreasing and agrees almost everywhere with its own nonincreasing rearrangement. Its strict superlevel sets have measure $1$ at levels from $0$ up to but excluding $1$, and are empty at levels at least $1$. These are the superlevel measures of the indicator of the initial interval of length $1$.

For every $\lambda>0$, the integral defining the input gauge is $1/(2\lambda^2)$ by the weighted energy identity and the vanishing of $f$ beyond $1$. This integral is at most one exactly when $\lambda\ge 1/\sqrt{2}$, so the input gauge is $1/\sqrt{2}$. The integrand for the gauge of $Hf$ on $(1,\infty)$ is the nonnegative measurable function $\lambda^{-2}t^{-1}$. Its extended integral is infinite because $t^{-1}$ is nonintegrable on that interval and $\lambda^{-2}>0$. The full gauge integral is therefore infinite for every $\lambda>0$, giving $\rho_{\Phi,u}(Hf)=+\infty$. The inequality fails for every finite $C$ for this choice of $\Phi$, $u$ and $f$.

## Lean statements

- `OMA.S_mo_371955.main` states the integral identity for every real $t\ge 1$, the weighted energy on $[0,1]$ and the tail nonintegrability for the fixed indicator. [Lean statement](statement.lean)
- `OMA.solution` proves all three assertions using the interval intersection, the integral of the identity function and the criterion for integrability of a real power on a positive tail. [Lean proof](proof.lean)
