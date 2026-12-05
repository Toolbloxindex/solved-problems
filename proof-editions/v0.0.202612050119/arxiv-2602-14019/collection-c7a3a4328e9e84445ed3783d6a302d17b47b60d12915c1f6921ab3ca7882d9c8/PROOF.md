# A weighted Gronwall bound on the nonnegative half-line for continuous nonnegative functions satisfying the integral inequality with $0\le\mu<1/2$, $A,C,D\ge0$, and $B>0$

## Source and exact scope

The source problem from Fei Hou, Huicheng Yin, and Meng Yuan concerns global existence or the maximal existence time of small-data smooth solutions of two-dimensional quadratic quasilinear wave equations in exterior domains with homogeneous Neumann boundary conditions. [Source paper](https://arxiv.org/abs/2602.14019)

This weighted Gronwall estimate is a supporting result for the lifespan problem. The upstream Lean statement identifies it as the paper's lemma `lem-Gronwall-1`. The upstream Lean repository records the statement credited to @yhay81 at commit `ae27933512517071023c18255fd9dbc80e5a1c98`.

For every choice of parameters in the ranges below, the theorem applies to a function that is continuous and nonnegative on the nonnegative time axis and obeys the weighted integral inequality at every time there. It bounds the function's value at each such time by the sum of the constant and power terms at that time, multiplied by the stated exponential factor. Powers are real powers, and every integral is an interval integral starting at zero.

**Theorem.** Let $\mu,A,B,C,D\in\mathbb R$ satisfy $0\le\mu<1/2$, $A\ge0$, $B>0$, $C\ge0$, and $D\ge0$. Let $f\colon\mathbb R\to\mathbb R$ be continuous on $[0,\infty)$ and satisfy $f(t)\ge0$ for every $t\ge0$. Suppose that for every $t\ge0$,

$$
f(t)\le A+B\int_0^t\frac{f(s)}{(1+s)^{1/2-\mu}}\,ds+C(1+t)^D.
$$

Then for every $t\ge0$,

$$
f(t)\le
\exp\!\left(\frac{B}{\mu+1/2}(1+t)^{\mu+1/2}\right)
\bigl(A+C(1+t)^D\bigr).
$$

## Proof

Fix $t\ge0$. Put $k=\mu+1/2>0$ and $g=A+C(1+t)^D\ge0$. For $x\in[0,t]$, define

$$
w(x)=(1+x)^{1/2-\mu},\qquad
F(x)=\int_0^x\frac{f(s)}{w(s)}\,ds,\qquad
M(x)=g+BF(x).
$$

The weight $w$ is strictly positive on $[0,\infty)$ because its base is positive there. For $0\le x\le t$, monotonicity of the real power with exponent $D\ge0$ on positive bases gives $(1+x)^D\le(1+t)^D$. Multiplying by $C\ge0$ and using the assumed integral inequality at $x$ gives $f(x)\le M(x)$.

Define the exponent and the product

$$
E(x)=\frac{B}{k}(1+x)^k,\qquad
\psi(x)=M(x)\exp(-E(x)).
$$

The quotient $f/w$ is continuous on $[0,\infty)$ by continuity of real powers at positive bases and the nonvanishing of $w$. It is therefore integrable on each compact interval $[0,x]$ with $x\ge0$. The interval-integral primitive of an integrable function on $[0,t]$ is continuous there, so $F$ is continuous on $[0,t]$, and hence so are $M$, $E$, and $\psi$.

For $0<x<t$, the fundamental theorem of calculus for the variable upper endpoint gives $F'(x)=f(x)/w(x)$. Its hypotheses hold because the integrand is integrable on $[0,x]$ and continuous on the open positive half-line, which gives continuity and strong measurability near $x$. Differentiation of the real power at the positive base $1+x$ gives

$$
E'(x)=\frac{B}{k}\,k(1+x)^{k-1}=\frac{B}{w(x)},
$$

since $k-1=-(1/2-\mu)$ and a negative exponent on a positive base gives the reciprocal power. The chain and product rules now give

$$
\psi'(x)
=\left(B\frac{f(x)}{w(x)}-M(x)\frac{B}{w(x)}\right)\exp(-E(x))
=\frac{B}{w(x)}\bigl(f(x)-M(x)\bigr)\exp(-E(x))
\le0.
$$

Here $B/w(x)>0$ and the exponential is positive, while $f(x)\le M(x)$ by the preceding comparison. By the mean value theorem, continuity on the closed interval, differentiability in its interior, and the derivative sign make $\psi$ nonincreasing on $[0,t]$. This conclusion also holds for the singleton interval when $t=0$.

At the left endpoint $F(0)=0$, so $\psi(0)=g\exp(-E(0))$. Since $B>0$, $k>0$, and $1^k=1$, we have $E(0)=B/k\ge0$. Thus $\exp(-E(0))\le1$, and $g\ge0$ gives $\psi(t)\le\psi(0)\le g$. Finally,

$$
f(t)\le M(t)=\psi(t)\exp(E(t))\le g\exp(E(t)).
$$

Substituting the definitions of $g$, $E$, and $k$ gives the bound.

## Lean statements

- `OMA.S_arxiv_2602_14019.main` states the weighted Gronwall bound with the parameter ranges, half-line continuity and nonnegativity hypotheses, and integral inequality above. [Lean statement](statement.lean)
- `OMA.solution` proves that same statement by freezing the inhomogeneous term at the final time and showing that the product with the integrating factor is nonincreasing. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2602.14019>) — Fei Hou, Huicheng Yin, Meng Yuan  
Formal statement — credited to @yhay81
