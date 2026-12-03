# Signs of the great-circle Dirichlet mode formula for $\pi<L<2\pi$

## Source and exact scope

MathOverflow problem 313235 asks when removing a ball from an embedded closed minimal submanifold preserves its Morse index. It starts with the observation that a nearly complete great-circle arc on the unit round sphere $S^2$ and the closed great circle both have index one. It then proposes removing a small disc from the totally geodesic $S^2$ in $S^3$ as a possible analogue. The catalogue credits JSCB for the problem. [MathOverflow problem 313235](https://mathoverflow.net/questions/313235)

The statement submitted by @Genbox appears in upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

On the unit round sphere, the standard Dirichlet mode formula for the normal Jacobi operator of a great-circle arc with fixed endpoints is $(n\pi/L)^2-1$, with the modes numbered by positive integers. For an arc longer than a semicircle and shorter than a full circle, the formula gives a negative value at the first mode and a value of zero or greater at every higher mode. The theorem checks these signs for the given formula. This is a supporting result for the arc side of the source problem's comparison. Establishing that the index is preserved requires geometric information about both the arc and the closed circle.

**Theorem.** For every real $L$ with $\pi<L<2\pi$,
$$
\left(\frac{\pi}{L}\right)^2-1<0,
$$
and for every natural number $n\ge 2$,
$$
0\le \left(\frac{n\pi}{L}\right)^2-1,
$$
where $n$ is interpreted as a real number in the formula.

## Proof

Fix $L$ with $\pi<L<2\pi$. Since $\pi>0$, we have $L>0$. Squaring preserves weak and strict order on nonnegative real numbers. For $0\le a\le b$, the difference $b^2-a^2=(b-a)(b+a)$ is nonnegative, and if $a<b$, both factors are positive.

Dividing $\pi<L$ by $L$ gives $\pi/L<1$. Since $\pi/L\ge 0$, squaring gives $(\pi/L)^2<1$, and subtracting $1$ yields the first inequality. Lean uses strict monotonicity of powers on nonnegative bases. The `decide` step checks the single proposition $2\ne 0$ in $\mathbb{N}$ and returns true, supplying the nonzero exponent required by the lemma.

Now take any natural number $n\ge 2$. The inclusion of the natural numbers into the reals preserves order, so $n\ge 2$ holds in $\mathbb{R}$. Multiplying by the nonnegative number $\pi$ gives $2\pi\le n\pi$. Combining $L\le 2\pi$ with this inequality gives $L\le n\pi$. Dividing by $L>0$ yields $1\le n\pi/L$. Both sides are nonnegative, so squaring gives $1\le (n\pi/L)^2$, and subtracting $1$ yields the second inequality.

## Lean statements

- `OMA.S_mo_313235.main` states the two sign inequalities for every real $L$ in the open interval $(\pi,2\pi)$, with the second inequality quantified over all natural numbers $n\ge 2$. [Lean statement](statement.lean)
- `OMA.solution` proves the proposition stated by `OMA.S_mo_313235.main`. [Lean proof](proof.lean)
