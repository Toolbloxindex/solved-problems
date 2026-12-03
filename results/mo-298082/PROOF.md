# The weighted second-difference integral vanishes for constant functions on additive groups

## Source and exact scope

The catalogue credits Kernel with the MathOverflow problem. The problem defines an operator on test functions on the $d$-dimensional torus $\mathbb{T}^d$ by integrating the second difference $u(x+y)+u(x-y)-2u(x)$ against $dy$, with denominator $d_{\mathbb{T}^d}(x,y)^{d+\alpha}$, where $d_{\mathbb{T}^d}$ is the canonical Riemannian distance and $0<\alpha<2$. It asks for precise eigenvalue asymptotics and whether the kernel consists exactly of the constant functions. [MathOverflow problem](https://mathoverflow.net/questions/298082)

The Lean theorem uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

For a real-valued constant function, integrating its second difference divided by a power of the distance gives zero. This holds at every point, for every real exponent and every measure on an additive group with a pseudometric and a measurable structure. With the torus distance, the measure $dy$ and the exponent $d+\alpha$, the identity shows that every constant function belongs to the kernel. This is a supporting result for the problem. The reverse inclusion and precise eigenvalue asymptotics are outside the scope of the theorem.

The formal integral is the real-valued Bochner integral with respect to the specified measure. Powers of the distance use real exponentiation, and division is total under Lean's real-number convention, with $a/0=0$.

**Theorem.** Let $X$ be an additive group with a pseudometric and a measurable structure, and let $\mu$ be any measure on that measurable space. For every $x\in X$ and all $c,p\in\mathbb{R}$, define $u\colon X\to\mathbb{R}$ by $u(z)=c$ for all $z\in X$. Then

$$
\int_X \frac{u(x+y)+u(x-y)-2u(x)}{\operatorname{dist}(x,y)^p}\,d\mu(y)=0.
$$

## Proof

Fix $X$, $\mu$, $x$, $c$ and $p$ as in the theorem. For every $y\in X$, the three values $u(x+y)$, $u(x-y)$ and $u(x)$ are all $c$. Since $2c=c+c$, the numerator equals $(c+c)-(c+c)=0$. The identity $0/a=0$ holds for every real denominator $a$ under the stated division convention, including when $\operatorname{dist}(x,y)^p=0$. Thus the integrand is the zero function on all of $X$.

Since the integrand equals the zero function pointwise, its Bochner integral is zero.

## Lean statements

- `OMA.S_mo_298082.main` states the integral identity for an arbitrary additive group with a pseudometric and a measurable structure, an arbitrary measure and point, and arbitrary real constant and exponent. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. The proof uses `two_mul` to rewrite $2c$ as $c+c$, `sub_self` to cancel the numerator, `zero_div` to obtain the zero integrand and `MeasureTheory.integral_zero` to integrate it. [Lean proof](proof.lean)
