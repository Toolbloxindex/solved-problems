# The black soliton stability-index integral equals $-1+\frac{8}{5}\varepsilon^4$

## Source and exact scope

The source problem asks whether the black soliton is orbitally stable for the family of regularized defocusing nonlinear Schrödinger equations studied by Dmitry E. Pelinovsky and Michael Plum. The paper establishes a spectral stability threshold and leaves orbital stability open, citing a mismatch between the function spaces associated with energy and momentum conservation. [Dynamics of the black soliton in a regularized nonlinear Schrödinger equation](https://arxiv.org/abs/2304.04823)

Using the statement from LeftToSolve's open-math-agents repository (commit 08aa66f4de98f295d7f83f4f4cb2e288c4c444b9), this theorem formalizes a supporting result from the paper’s spectral stability analysis. The Lean statement identifies it as the stability-index calculation in the proof of Lemma 3.2. For every real parameter, the displayed product is absolutely integrable with respect to Lebesgue measure on the real line. Its integral is eight fifths of the fourth power of the parameter, minus one.

**Theorem.** For every $\varepsilon\in \mathbb R$, define $f_\varepsilon\colon \mathbb R\to \mathbb R$ by
$$
f_\varepsilon(x)=
\bigl((1-4\varepsilon^2)s(x)+6\varepsilon^2s(x)^2\bigr)
\biggl(-\frac{1+2\varepsilon^2}{2}+\frac32\varepsilon^2s(x)\biggr),
\qquad s(x)=\frac{1}{\cosh^2 x}.
$$
Then $f_\varepsilon\in L^1(\mathbb R,dx)$ and
$$
\int_{\mathbb R} f_\varepsilon(x)\,dx=-1+\frac85\varepsilon^4.
$$

## Proof

### Absolute integrability

Since $\cosh x>0$, the function $s$ is continuous and nonnegative. The quotient rule for $\tanh x=\sinh x/\cosh x$, using $\sinh'=\cosh$ and $\cosh'=\sinh$, gives
$$
(\tanh x)'=\frac{\cosh^2 x-\sinh^2 x}{\cosh^2 x}=s(x).
$$
The identity $\cosh^2 x-\sinh^2 x=1$ also gives $s(x)=1-\tanh^2 x$, so $0\le s(x)\le 1$.

For $T>0$, continuity gives interval integrability on $[-T,T]$. The fundamental theorem of calculus on that interval yields
$$
\int_{-T}^T |s(x)|\,dx=\tanh T-\tanh(-T)<2,
$$
since $-1<\tanh x<1$ for every real $x$. Lean uses the criterion that a locally integrable function is integrable on $\mathbb R$ when its norm integrals over intervals whose endpoints tend to $-\infty$ and $+\infty$ are uniformly bounded for all sufficiently large values of the endpoint parameter. Here the endpoints are $-T$ and $T$ as $T\to+\infty$, and the bound is $2$. In this case the criterion follows by monotone convergence along $T=1,2,\ldots$, since the intervals exhaust the real line. Thus $s$ is integrable.

For each integer $k\ge 1$, $s^k$ is continuous and hence measurable, and $|s(x)^k|=s(x)^k\le s(x)$. Domination by $s$ proves that each of these powers is integrable. Expanding the defining product gives
$$
f_\varepsilon
=\left(-\frac12+\varepsilon^2+4\varepsilon^4\right)s
+\left(-\frac32\varepsilon^2-12\varepsilon^4\right)s^2
+9\varepsilon^4s^3.
$$
This finite linear combination of integrable functions is integrable for every real $\varepsilon$.

### Primitive and endpoint limits

Fix $\varepsilon\in \mathbb R$ and put
$$
P_\varepsilon(u)=
\left(-\frac12-\frac{\varepsilon^2}{2}+\varepsilon^4\right)u
+\left(\frac{\varepsilon^2}{2}-2\varepsilon^4\right)u^3
+\frac95\varepsilon^4u^5.
$$
Differentiating $P_\varepsilon(\tanh x)$ by the chain rule gives $s(x)P_\varepsilon'(\tanh x)$. With $u=\tanh x$ and $s(x)=1-u^2$, the polynomial derivative factors as
$$
\begin{aligned}
P_\varepsilon'(u)
&=-\frac12-\frac{\varepsilon^2}{2}+\varepsilon^4
+\left(\frac32\varepsilon^2-6\varepsilon^4\right)u^2
+9\varepsilon^4u^4\\
&=(1+2\varepsilon^2-6\varepsilon^2u^2)
  \left(-\frac12+\frac{\varepsilon^2}{2}-\frac32\varepsilon^2u^2\right).
\end{aligned}
$$
Under $u^2=1-s(x)$ the first factor becomes $1-4\varepsilon^2+6\varepsilon^2s(x)$, and the second becomes $-(1+2\varepsilon^2)/2+(3/2)\varepsilon^2s(x)$. Multiplying by $s(x)$ therefore gives exactly $f_\varepsilon(x)$.

The exponential formula for $\tanh$, after rewriting with negative exponents, gives
$$
\tanh x=\frac{1-(e^{-x})^2}{1+(e^{-x})^2}.
$$
As $x\to+\infty$, $e^{-x}\to 0$. The denominator tends to $1$, so the quotient tends to $1$. Oddness of $\tanh$ then gives $\tanh x\to-1$ as $x\to-\infty$. Since $P_\varepsilon$ is continuous, the primitive $P_\varepsilon(\tanh x)$ has limits $P_\varepsilon(-1)$ and $P_\varepsilon(1)$ at the respective ends.

The fundamental theorem of calculus on the real line applies to a differentiable primitive with an integrable derivative and finite limits at both ends. On $[-T,T]$ the integral of the derivative equals the difference of the primitive values. As $T\to+\infty$, dominated convergence gives convergence to the integral on $\mathbb R$, since the integrand restricted to $[-T,T]$ is bounded in absolute value by the integrable function $|f_\varepsilon|$. The primitive values converge to the two endpoint limits. Since $P_\varepsilon$ is odd, the result is
$$
\begin{aligned}
\int_{\mathbb R} f_\varepsilon(x)\,dx
 &=P_\varepsilon(1)-P_\varepsilon(-1)\\
 &=2\left(-\frac12-\frac{\varepsilon^2}{2}+\varepsilon^4
   +\frac{\varepsilon^2}{2}-2\varepsilon^4+\frac95\varepsilon^4\right)\\
 &=-1+\frac85\varepsilon^4.
\end{aligned}
$$

## Lean statements

- `OMA.S_arxiv_2304_04823.sechSq` and `OMA.S_arxiv_2304_04823.indexIntegrand` define $s$ and $f_\varepsilon$. `OMA.S_arxiv_2304_04823.main` states integrability and the evaluation for every real $\varepsilon$. [Lean statement](statement.lean)
- In the namespace `OMA.S_arxiv_2304_04823`, `index_hasDerivAt_tanh`, `index_sechSq_eq`, `index_sechSq_nonneg`, and `index_continuous_sechSq` establish the derivative of $\tanh$, the identity $s=1-\tanh^2$, nonnegativity, and continuity. The declarations `index_integrable_sechSq`, `index_integrable_sechSq_pow_succ`, and `index_integrable` prove integrability of $s$, its positive integer powers, and $f_\varepsilon$.
- In the same namespace, `index_tanh_atTop` and `index_tanh_atBot` give the limits of $\tanh$ at the two ends of the real line. `indexPrimitivePolynomial` defines $P_\varepsilon$, and `index_hasDerivAt_primitive` proves that $P_\varepsilon\circ\tanh$ has derivative $f_\varepsilon$. The declaration `OMA.solution` proves the type of `OMA.S_arxiv_2304_04823.main` using the integral theorem `integral_of_hasDerivAt_of_tendsto` and the endpoint calculation. [Lean proof](proof.lean)
