# Sine and cosine give Dirichlet and Neumann modes with the same eigenvalue on an interval

## Source and exact scope

The MathOverflow problem asks which conditions on a bounded domain $\Omega\subset\mathbb R^n$ with smooth boundary ensure that the first Dirichlet eigenvalue of the positive Laplacian is at most the second Neumann eigenvalue. The supplied source text comes from the LeftToSolve API, and the catalogue credits Landauer for the problem. [MathOverflow problem 355256](https://mathoverflow.net/questions/355256)

The Lean statement submitted by @Genbox comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. On an interval the positive Laplacian acts as $-d^2/dx^2$, using ordinary real derivatives.

For each length $L>0$, the scaled sine vanishes at both ends of $[0,L]$ and equals one at the midpoint. The scaled cosine has zero slope at both ends and equals one at the left endpoint. On the whole real line, the negative second derivative multiplies both functions by $(\pi/L)^2$. This supporting result leaves the spectral indices of the two modes and the ordered eigenvalue comparison undetermined.

**Theorem.** For every real $L>0$, set $k=\pi/L$ and define $u,v\colon\mathbb R\to\mathbb R$ by $u(x)=\sin(kx)$ and $v(x)=\cos(kx)$. Then

$$
u(0)=u(L)=0,\qquad u(L/2)=1,
$$

$$
v'(0)=v'(L)=0,\qquad v(0)=1,
$$

and for every $x\in\mathbb R$,

$$
u''(x)=-k^2u(x),\qquad v''(x)=-k^2v(x).
$$

## Proof

Fix a real $L>0$. Since $L\ne 0$, cancellation gives $kL=\pi$. Also $k(L/2)=(kL)/2=\pi/2$.

The identity function has derivative $1$, so by the constant multiple rule the map $x\mapsto kx$ has derivative $k$ at every real point. The checked proof uses the derivatives of sine and cosine at $kx$ and composes each with this linear map. The chain rule gives, for every real $x$,

$$
u'(x)=\cos(kx)k,\qquad v'(x)=-\sin(kx)k.
$$

These are identities of functions because the derivative formulas hold at every point.

For the endpoint and normalization values, $k\cdot 0=0$ and $kL=\pi$. The identities $\sin(0)=\sin(\pi)=0$ give $u(0)=u(L)=0$ and, by the formula for $v'$, give $v'(0)=v'(L)=0$. The midpoint value is $u(L/2)=\sin(\pi/2)=1$, and $v(0)=\cos(0)=1$.

To differentiate $u'$, apply the constant multiple rule to $x\mapsto\cos(kx)$ with the constant factor $k$. For $v'$, use the derivative of $x\mapsto\sin(kx)$, then apply the rules for negation and multiplication by $k$. At every real $x$ this gives

$$
\begin{aligned}
u''(x)&=(-\sin(kx)k)k=-k^2u(x),\\
v''(x)&=-(\cos(kx)k)k=-k^2v(x).
\end{aligned}
$$

The last equalities use associativity of multiplication, the rule for moving a minus sign across a product, and $k^2=k\cdot k$.

## Lean statements

- `OMA.S_mo_355256.main` states the endpoint values, the two nonzero values, and the two second-derivative identities for each real $L>0$. [Lean statement](statement.lean)
- `mo355256_hasDerivAt_scale` gives the derivative $k$ of the map $y\mapsto ky$ at any real point for every real $k$.
- `mo355256_hasDerivAt_sin` and `mo355256_hasDerivAt_cos` give the pointwise first derivatives of the scaled sine and cosine for arbitrary real $k$.
- `OMA.solution` proves the type of `OMA.S_mo_355256.main` using these three private derivative lemmas. [Lean proof](proof.lean)
