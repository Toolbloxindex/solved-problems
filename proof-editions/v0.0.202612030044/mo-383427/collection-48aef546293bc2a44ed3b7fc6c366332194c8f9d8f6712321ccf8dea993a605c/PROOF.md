# The characteristic formula for $a(x)=1+x$ satisfies the transport equation on $\mathbb R$

## Source and exact scope

The MathOverflow problem *Weighted translation semigroup* asks for minimal assumptions on a strictly positive coefficient $a\colon[0,1]\to\mathbb R$ and an exponent $1\le p<\infty$ under which a restriction of $A_m f=-(af)'$ generates a strongly continuous semigroup on $L^p([0,1])$. The maximal domain consists of the profiles $f\in L^p([0,1])$ for which $af\in W^{1,p}([0,1])$, and the derivative in $A_m$ is a weak derivative. The catalogue credits Malik Amine for the source problem. The supplied source text comes from the LeftToSolve API. [MathOverflow problem](https://mathoverflow.net/questions/383427)

The upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` credits the Lean statement as “statement submitted by @Genbox”. The theorem is a supporting result for that problem. Starting from any differentiable profile on the real line, the characteristic formula gives an evolution whose rate of change in time is the negative of the spatial derivative of its flux with coefficient $a(x)=1+x$. Both derivatives exist at every real time and position. The result is a pointwise calculation on $\mathbb R$. The interval problem asks for a generating domain in $L^p([0,1])$ and a semigroup generation argument.

**Theorem.** Let $f,g\colon\mathbb R\to\mathbb R$ and suppose that $f$ has derivative $g(z)$ at every $z\in\mathbb R$. Define

$$
u(s,y)=e^{-s}f\bigl((1+y)e^{-s}-1\bigr)\qquad(s,y\in\mathbb R).
$$

For every $t,x\in\mathbb R$, there exist $U,V\in\mathbb R$ such that $s\mapsto u(s,x)$ has derivative $U$ at $t$, $y\mapsto (1+y)u(t,y)$ has derivative $V$ at $x$, and $U+V=0$.

## Proof

Fix $t,x\in\mathbb R$ and write $E=e^{-t}$ and $z=(1+x)E-1$. The exponential has derivative equal to itself at every real argument. Since the identity has derivative $1$, its negative has derivative $-1$. The chain rule gives the derivative $-E$ of $s\mapsto e^{-s}$ at $t$.

At fixed $x$, the inner map $s\mapsto (1+x)e^{-s}-1$ takes value $z$ at $t$ and has derivative $-(1+x)E$ there. Since $f$ has derivative $g(z)$ at $z$, the chain rule gives derivative $g(z)(-(1+x)E)$ for the composition. The product rule with the prefactor $e^{-s}$ gives the time derivative

$$
U=-E f(z)+E\bigl(g(z)(-(1+x)E)\bigr).
$$

At fixed $t$, the function $y\mapsto 1+y$ has derivative $1$. The inner map $y\mapsto (1+y)E-1$ takes value $z$ at $x$ and has derivative $E$ there. The chain rule and multiplication by the constant prefactor $E$ give derivative $E(g(z)E)$ for $y\mapsto u(t,y)$ at $x$. Applying the product rule to the flux yields

$$
V=E f(z)+(1+x)\bigl(E(g(z)E)\bigr).
$$

In $U+V$, the terms involving $f(z)$ cancel. By associativity and commutativity of real multiplication, the remaining terms are $-(1+x)E^2g(z)$ and $(1+x)E^2g(z)$, which cancel as well. Lean uses these derivative values as witnesses and checks their sum by ring normalization.

## Lean statements

- `OMA.S_mo_383427.main` states the existence of the two derivatives and the vanishing of their sum for every profile with the specified derivative and every real time and position. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement by the chain and product rules and the final algebraic cancellation. [Lean proof](proof.lean)
