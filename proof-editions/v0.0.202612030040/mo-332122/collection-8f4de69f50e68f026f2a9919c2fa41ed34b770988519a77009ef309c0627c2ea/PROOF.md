# A nonzero function invariant under simultaneous unit shifts and zero on the unit square

## Source and exact scope

R. N. Marley’s MathOverflow problem asks about Gagliardo–Nirenberg inequalities for complex-valued functions in $H^1_{\mathrm{loc}}(\mathbb R^n,\mathbb C)$ satisfying $\psi(x_1+T,\ldots,x_n+T)=\psi(x_1,\ldots,x_n)$. It gives a squared norm formed by adding the integrals of $|\psi|^2$ and $|\nabla\psi|^2$ over $[0,T]^n$. [MathOverflow problem](https://mathoverflow.net/questions/332122)

The checked construction uses two coordinates and shift length one. Moving both coordinates forward by one preserves the function’s value everywhere. The function agrees with zero throughout the closed unit square and takes the value one at $(2,0)$. This is a supporting result about the displayed periodicity condition. Sobolev membership and the existence of a Gagliardo–Nirenberg inequality are outside the scope of the checked theorem.

The formal-conjectures statement submitted by @Genbox appears in commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

**Theorem.** Define $f\colon\mathbb R^2\to\mathbb R$ by

$$
f(x,y)=\bigl(\max\{x-y-1,0\}\bigr)^2.
$$

For every $x,y\in\mathbb R$, $f(x+1,y+1)=f(x,y)$. For every $x,y\in\mathbb R$ satisfying $0\le x\le 1$ and $0\le y\le 1$, $f(x,y)=0$. Also, $f(2,0)=1$.

## Proof

For arbitrary $x,y\in\mathbb R$, we have

$$
(x+1)-(y+1)-1=x-y-1.
$$

Taking the maximum with zero and squaring gives $f(x+1,y+1)=f(x,y)$. Lean proves the identity by ring normalization and rewrites with it.

On the closed unit square, $x\le 1$ and $0\le y$ imply $x-y-1\le x-1\le 0$. Lean derives $x-y-1\le 0$ by linear arithmetic, then uses $\max\{a,b\}=b$ when $a\le b$ to replace the maximum with zero. This reduces the vanishing claim to $0^2=0$.

At $(2,0)$, the first entry of the maximum is $2-0-1=1$, so $f(2,0)=\max\{1,0\}^2=1$. Numerical normalization in Lean checks the two constant equalities over $\mathbb R$, namely $0^2=0$ after the maximum on the square has been rewritten, and $\max\{2-0-1,0\}^2=1$ at the single point $(2,0)$.

## Lean statements

- `OMA.S_mo_332122.main` states the conjunction of simultaneous unit-shift invariance, vanishing on the closed unit square, and the value one at $(2,0)$ for the displayed function. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction by unfolding the local definition of $f$ and verifying each of the three properties. [Lean proof](proof.lean)
