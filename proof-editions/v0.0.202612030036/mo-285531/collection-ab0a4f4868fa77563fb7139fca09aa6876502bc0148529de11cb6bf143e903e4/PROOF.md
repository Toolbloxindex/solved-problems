# A counterexample to substituting the current displacement into the wave memory integral

## Source and exact scope

Gustave’s MathOverflow problem asks for advice or references on applying nonautonomous semigroup methods to the wave equation

$$
u_{tt}(t)-\Delta u(t)+\int_0^t g(s)\Delta u(s)\,ds=0.
$$

In the proposed first-order Cauchy system, the time integral of the operator $g(s)\Delta$ acts on the current displacement $u(t)$. This gives $\bigl(\int_0^t g(s)\,ds\bigr)\Delta u(t)$ in place of the integral over past displacements. [MathOverflow problem](https://mathoverflow.net/questions/285531)

The Lean proof uses the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

The checked declaration provides a supporting result about the proposed substitution. For one smooth history on the real line with weight identically one, it says that at time one and position zero, integrating the past profiles’ spatial second derivatives gives a different value from multiplying the current profile’s spatial second derivative by the integrated weight. The declaration assumes no wave equation or initial data for this history. The source problem’s request for a semigroup treatment remains unanswered by this result.

**Counterexample.** Take $u(s,x)=sx^2$ for $s,x\in\mathbb R$ and let $g(s)=1$. With $\partial_x^2$ denoting the second derivative in the spatial variable, the history term and its proposed replacement differ at time $1$ and position $0$.

$$
\int_0^1 \partial_x^2 u(s,0)\,ds
\ne
\left(\int_0^1 1\,ds\right)\partial_x^2 u(1,0).
$$

## Proof

The history is smooth because it is a polynomial in $(s,x)$. In one spatial dimension, the Laplacian is the second derivative in $x$.

Fix $s\in\mathbb R$. The identity function has derivative $1$ at every real $x$. Applying the power rule and then the constant multiple rule gives $\partial_x u(s,x)=s(2x)$ for every $x$. Lean uses this pointwise equality to identify the first derivative as a function. Applying the constant multiple rule to the identity twice, with multipliers $2$ and $s$, gives $\partial_x^2 u(s,0)=2s$.

The functions $s\mapsto 2s$ and $s\mapsto 1$ are continuous on $[0,1]$, so the interval integrals exist. Pulling out the factor $2$ and using the interval integral formula for the identity function gives

$$
\int_0^1 2s\,ds=2\frac{1^2-0^2}{2}=1.
$$

The integral of $1$ is $1-0=1$, and the second derivative formula at $s=1$ gives $\partial_x^2 u(1,0)=2$. The right side is therefore $1\cdot 2=2$. Lean’s numerical normalization evaluates the left integral’s endpoint expression to $1$ and verifies the resulting inequality $1\ne 2$, with both calculations over $\mathbb R$.

## Lean statements

- `OMA.S_mo_285531.main` states the inequality for the fixed history $u(s,x)=sx^2$. [Lean statement](statement.lean)
- `mo285531_second_deriv` is the private lemma giving the spatial second derivative at zero as $2s$ for every real $s$.
- `OMA.solution` proves the type of the main declaration using the derivative lemma and the two interval integral formulas. [Lean proof](proof.lean)
