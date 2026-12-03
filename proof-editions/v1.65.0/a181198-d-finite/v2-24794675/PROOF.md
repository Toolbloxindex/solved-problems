# D-finiteness of the four-row tableau sequence A181198

## Source and exact scope

[OEIS A181198](https://oeis.org/A181198) counts the four-row rectangles in [Kauers and Koutschan, §6.4 (2023)](https://arxiv.org/abs/2303.02793). Let $a_n$ count fillings of a $4\times n$ rectangle by $1,\ldots,4n$, each used once, increasing to the right, down, down-right and down-left. The generating function starts at column count one.

**Theorem.** The sequence $(a_n)_{n\ge1}$ satisfies a nonzero homogeneous linear recurrence with coefficients in $\mathbb Q[n]$. Its ordinary generating function $F(z)=\sum_{n\ge1}a_nz^n$ satisfies a nonzero homogeneous linear differential equation with coefficients in $\mathbb Q[z]$.

## Proof

The generating-function argument below is a written proof using the recurrence conjunct of the separately Lean-checked companion result.

The checked four-row recurrence gives
$$
C(n)a_{n+2}+B(n)a_{n+1}+A(n)a_n=0\qquad(n\ge1),
$$
where
$$
\begin{aligned}
A(n)&=-64(2n-1)^2(2n+1)(4n-1)(4n+1)(4n+3)(4n+5)(7n^2+14n+6),\\
B(n)&=-8(n+1)(2n+1)(4n+3)(4n+5)
 (364n^5+84n^4-1025n^3-534n^2+157n+54),\\
C(n)&=3(n+1)(2n+3)(3n+4)(3n+5)(7n^2-1)(n+2)^3 .
\end{aligned}
$$
The companion theorem counts arrays with exactly the four comparisons above, and the polynomial $C$ is nonzero. Its recurrence therefore proves the first assertion. [Companion proof of the recurrence](https://github.com/Toolbloxindex/solved-problems/blob/v1.72.0/results/a181198-order-two/PROOF.md)

Set $\theta=z\,d/dz$, so $\theta z^m=mz^m$. Multiplying the recurrence by $z^{n+2}$ and summing over $n\ge1$ gives
$$
\bigl(C(\theta-2)+zB(\theta-1)+z^2A(\theta)\bigr)F(z)
 = C(-1)a_1z+\bigl(C(0)a_2+B(0)a_1\bigr)z^2.
$$
The right side comes from the terms of degree below three in the two shifted sums. For all sufficiently large $m$, the coefficient of $z^m$ when the operator on the left acts on $z^m$ is $C(m-2)\ne0$. Taking three derivatives annihilates the right side and gives a nonzero differential operator. Indeed for large $m$ the coefficient of $z^{m-3}$ in its value on $z^m$ is $m(m-1)(m-2)C(m-2)$, with the other two summands contributing only higher degrees. The resulting equation proves D-finiteness.

## Lean statements

- `OMA.S_oeis_a181198.claim` states the order-two recurrence for these counts and the separate Pochhammer formula. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.72.0/results/a181198-order-two/FourRowSource.lean)
- `OMA.solution` proves that claim. The first conjunct supplies the recurrence used here. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.72.0/results/a181198-order-two/Solution.lean)
