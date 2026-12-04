# The unit circle parametrization has speed integral $2\pi$

## Source and exact scope

The source problem asks how to express the volume of an $(n-m)$-dimensional submanifold $M\subseteq\mathbb R^n$ in terms of the polynomials $P_1,\ldots,P_m$ whose common zero set defines it. The catalogue credits DeltaTron for the source problem. [MathOverflow problem 430877](https://mathoverflow.net/questions/430877)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

This supporting result concerns the plane polynomial $P(x,y)=x^2+y^2-1$. For every real parameter, the path with cosine and sine coordinates lies on the zero set of $P$. Its velocity has minus sine as its first coordinate and cosine as its second. Integrating its speed from $0$ to $2\pi$ gives $2\pi$. A geometric length calculation by this route would also need to relate the parametrization to the entire zero set and apply an arc-length formula.

**Theorem.** For every $t\in\mathbb R$, $\cos^2 t+\sin^2 t=1$, and the functions $\cos$ and $\sin$ are differentiable at $t$ with derivatives $-\sin t$ and $\cos t$, respectively. Moreover, with the usual oriented real interval integral,

$$
\int_0^{2\pi}\sqrt{(-\sin t)^2+(\cos t)^2}\,dt=2\pi.
$$

## Proof

Fix $t\in\mathbb R$. The real trigonometric identity $\cos^2 t+\sin^2 t=1$ gives $P(\cos t,\sin t)=0$. The standard real derivative formulas for cosine and sine apply at every real point, so they give the asserted derivatives at this $t$. This proves all three assertions for arbitrary $t$.

The speed in the integral is the Euclidean norm of the pair of coordinate derivatives. Squaring removes the minus sign from $-\sin t$, so the radicand is $\sin^2 t+\cos^2 t$, which equals $1$ by the same trigonometric identity with the summands reversed. The real square root of $1$ is $1$. Thus the integrand is identically $1$.

The interval integral of a real constant $c$ from $a$ to $b$ is $(b-a)c$. Applying this formula to $c=1$, $a=0$, and $b=2\pi$ gives $(2\pi-0)\cdot 1=2\pi$, as claimed.

## Lean statements

- `OMA.S_mo_430877.main` states the trigonometric identity and both derivative formulas at every real parameter, together with the speed integral equality. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction. It uses `Real.cos_sq_add_sin_sq`, `Real.hasDerivAt_cos`, and `Real.hasDerivAt_sin` for the pointwise assertions. For the integral it uses `neg_sq`, `Real.sin_sq_add_cos_sq`, and `Real.sqrt_one` to reduce the integrand to $1$, then `intervalIntegral.integral_const` to evaluate the integral. The remaining simplifications subtract zero, express real scalar multiplication as multiplication, and remove the factor $1$. [Lean proof](proof.lean)
