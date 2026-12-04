# Counterexample to preservation of real derivatives under precomposition by a homeomorphism of the real line

## Source and exact scope

Hair80's 2021 MathOverflow problem *On Choquet's characterization of antiderivatives* asks for an example of a function that has an antiderivative and loses that property after a bicontinuous change of variable. It also asks for a book on the subject. [MathOverflow problem](https://mathoverflow.net/questions/391126)

The April 25, 2021 answer suggested Andrew M. Bruckner's *Differentiation of Real Functions*. [MathOverflow answer](https://mathoverflow.net/a/391131)

An April 30, 2021 comment cites Bruckner's example from page 14. For $V(x)=x^2\sin(1/x^2)$ at $x\ne0$ and $V(0)=0$, the function $q=(V')^2$ is Baire class one, has the intermediate value property, and has no antiderivative. Choquet's characterization as cited in the problem gives a homeomorphism $\phi$ of the real line for which $q\circ\phi$ has an antiderivative. Composing $q\circ\phi$ with $\phi^{-1}$ recovers $q$, so the comment already yields the existence result via that characterization. [MathOverflow comment](https://mathoverflow.net/questions/391126#comment998629_391131)

This edition uses the statement from LeftToSolve's open-math-agents repository (commit e13e88fea0bdc54dcb91a0d9aed5270ae6acb0ed). The proof answers the example request by constructing an everywhere differentiable function on the real line and a continuous bijection of the line with continuous inverse. Evaluating the derivative at the points given by that bijection yields a function with no antiderivative on the whole real line.

**Counterexample.** There exist functions $f,F\colon\mathbb R\to\mathbb R$ and a homeomorphism $h\colon\mathbb R\to\mathbb R$ such that $F$ is differentiable at every $x\in\mathbb R$ with $F'(x)=f(x)$, and no function $G\colon\mathbb R\to\mathbb R$ is differentiable at every $x\in\mathbb R$ with $G'(x)=f(h(x))$.

## Proof

### The derivative and the change of variable

For $a\in\mathbb R$, define $U_a(0)=0$ and $U_a(x)=x^2\sin(a/x)$ for $x\ne0$. At zero the difference quotient has absolute value at most $|x|$, since it equals $x\sin(a/x)$ for $x\ne0$. The squeeze theorem gives $U_a'(0)=0$. For $x\ne0$, the product and chain rules, using $(1/x)'=-1/x^2$, give
$$
U_a'(x)=2x\sin(a/x)-a\cos(a/x).
$$
Take $F=U_1$ and $f=U_1'$. For $x\ne0$, the inequality $|\sin t|\le |t|$ gives $|x\sin(1/x)|\le1$. Together with $\cos(1/x)\le1$, this yields $f(x)\ge-3$. The bound also holds at zero, where $f(0)=0$.

Set $K(x)=x+F(x)/4$. Since $K'(x)=1+f(x)/4\ge1/4$ everywhere, the mean value theorem gives strict increase on $\mathbb R$. It also gives monotonicity of $L(x)=K(x)-x/4$, whose derivative is nonnegative everywhere. As $L(0)=0$, for $r\ge0$ this gives
$$
K(-r)\le-r/4,\qquad K(r)\ge r/4.
$$
For any $y\in\mathbb R$, choose $r=4|y|+1$. Then $K(-r)<y<K(r)$, and $K$ is continuous on $[-r,r]$ by differentiability. The intermediate value theorem gives a preimage of $y$. Thus $K$ is a strictly increasing bijection, hence an order isomorphism of the real line. An order isomorphism and its inverse take open intervals to open intervals, so $K$ is a homeomorphism. Use $h=K^{-1}$.

### Why the square has no antiderivative

Suppose $Q'(x)=f(x)^2$ for every $x\in\mathbb R$. Define $B(x)=x/4-U_2(x)/4$. The formulas for $U_2'$ give $B'(0)=1/4$ and, for $x\ne0$,
$$
B'(x)=\tfrac14-\tfrac{x}{2}\sin(2/x)+\tfrac12\cos(2/x).
$$
Write $t=1/x$ for $0<x<1/32$. By $\cos(2t)=2\cos^2t-1$ and the formula for $f$,
$$
(Q-B)'(x)
=(2x\sin t)^2-4x\sin t\cos t+\tfrac14+\tfrac{x}{2}\sin(2t).
$$
The square is nonnegative, $|\sin t\cos t|\le1$, and $\sin(2t)\ge-1$. Because $x>0$, the derivative is bounded below by $1/4-4x-x/2$, which is positive for $x<1/32$ since $9/64<1/4$.

The function $Q-B$ is continuous on $[0,1/32]$ by differentiability and has nonnegative derivative on $(0,1/32)$. The mean value theorem therefore makes it nondecreasing on the closed interval. In particular, the difference quotient at zero is nonnegative for each $x\in(0,1/32]$. Zero is an accumulation point of these positive $x$, so the derivative at zero, which exists by the formulas for $Q'$ and $B'$, must be nonnegative. But
$$
(Q-B)'(0)=f(0)^2-B'(0)=-\tfrac14.
$$
This contradiction shows that $f^2$ has no antiderivative.

### The obstruction after changing variables

Suppose $G'(x)=f(h(x))$ everywhere. Since $h(K(x))=x$, the chain rule gives
$$
(G\circ K)'(x)=f(x)\bigl(1+f(x)/4\bigr).
$$
Subtracting $F$ and multiplying by four would give the function $Q(x)=4(G(K(x))-F(x))$ with $Q'(x)=f(x)^2$ at every real $x$. This contradicts the preceding argument and proves the assertion for the displayed choices of $f$, $F$, and $h$.

## Lean statements

- `OMA.S_mo_391126.main` states the existence of $f$, $F$, and $h$ with the two antiderivative properties. `OMA.solution` proves that statement.
- `Choquet391126.oscillation` defines $U_a$. `Choquet391126.oscillation_zero` and `Choquet391126.oscillation_deriv` give its derivatives at zero and away from zero, respectively.
- `Choquet391126.oscillationDeriv` defines $f$, `Choquet391126.oscillation_one` verifies $U_1'=f$ everywhere, and `Choquet391126.oscillationDeriv_lower` gives the lower bound $f\ge-3$.
- `Choquet391126.oscillating_homeomorph` constructs the homeomorphism $K$ with $K(x)=x+U_1(x)/4$.
- `Choquet391126.no_square_primitive` proves that $f^2$ has no antiderivative by comparing a hypothetical primitive with $B$.
- `Choquet391126.changed_derivative` proves the chain-rule calculation in general. If $F'=f$, $G'=f\circ h$, and $h^{-1}(x)=x+cF(x)$ for a real constant $c$, then $(G\circ h^{-1}-F)'=cf^2$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
