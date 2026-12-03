# A family of positive semidefinite symmetric solutions to $X^3-X=0$ on $\mathbb{R}^2$

## Source and exact scope

The problem asks for closed-form solutions or a way to find the roots of $u_3A_3X^3B_3+u_2A_2X^2B_2+u_1A_1XB_1+u_0C=0$, where the $u_i$ are real scalars and $A_i$, $B_i$, and $C$ are given linear operators on potentially infinite-dimensional Hilbert spaces. The problem describes the desired solution as positive semidefinite, self-adjoint, and trace class. The catalogue credits Septimus Boshoff for the source problem. [MathOverflow, “Closed form solutions to polynomial operator equations”](https://mathoverflow.net/questions/460581)

The upstream Lean statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` carries the credit “statement submitted by @Genbox”.

In the special case on the real Euclidean plane with $u_3=1$, $u_2=u_0=0$, $u_1=-1$, and $A_3=B_3=A_1=B_1=I$, the equation reduces to $X^3-X=0$. The theorem gives one closed-form family of solutions for this space and these coefficients. For every unit vector in the plane, the orthogonal projection onto its line is symmetric, satisfies the cubic, and has a nonnegative quadratic form on every vector. Symmetry gives self-adjointness in this real inner product space, and every operator on the plane is trace class.

**Theorem.** For all $a,b\in\mathbb{R}$ with $a^2+b^2=1$, let
$$
P=\begin{pmatrix}a^2&ab\\ ab&b^2\end{pmatrix},
$$
with rows and columns indexed by $\{0,1\}$. Then $P^{\mathsf T}=P$, $P^3-P=0$ with ordinary matrix multiplication, and for every $v=(v_0,v_1)\in\mathbb{R}^2$,
$$
0\leq \sum_{i=0}^1\sum_{j=0}^1 v_iP_{ij}v_j.
$$

## Proof

Write $s=a^2+b^2$, so the unit-length hypothesis gives $s=1$. The matrix sends $v$ to $(av_0+bv_1)(a,b)$ by the matrix-vector product rule. Since $(a,b)$ is a unit vector and $av_0+bv_1$ is its inner product with $v$, this is the orthogonal projection onto its span.

Lean checks symmetry and idempotence entry by entry at $(0,0),(0,1),(1,0),(1,1)$, the four row and column pairs in $\{0,1\}^2$. Transposition preserves the diagonal entries and exchanges the two entries equal to $ab$, so each symmetry equality holds directly. For idempotence, the rule for matrix multiplication gives
$$
P^2=\begin{pmatrix}
a^4+a^2b^2 & a^2(ab)+(ab)b^2\\
(ab)a^2+b^2(ab) & a^2b^2+b^4
\end{pmatrix}
=\begin{pmatrix}
a^2s & (ab)s\\
(ab)s & b^2s
\end{pmatrix}.
$$
The entrywise differences from $P$ are $a^2(s-1)$, $ab(s-1)$, $ab(s-1)$, and $b^2(s-1)$ in row order. These vanish by the hypothesis, giving $P^2=P$. Substituting idempotence twice gives $(P^2)P-P=P^2-P=P-P=0$.

Finally take any $v=(v_0,v_1)\in\mathbb R^2$. Expanding both index sums over $\{0,1\}$ gives
$$
\sum_{i=0}^1\sum_{j=0}^1 v_iP_{ij}v_j
= a^2v_0^2+2abv_0v_1+b^2v_1^2
= (av_0+bv_1)^2.
$$
The last identity follows by expanding the square in the real numbers. Every real square is nonnegative, so the required inequality holds for every $v$.

## Lean statements

- `OMA.S_mo_460581.main` states symmetry, the cubic equation, and nonnegativity of the quadratic form for every real pair satisfying the unit-length hypothesis. [Lean statement](statement.lean)
- `mo460581_projection_idempotent` proves that the same matrix satisfies $P^2=P$ under the unit-length hypothesis.
- `OMA.solution` proves the type of `OMA.S_mo_460581.main`, using the idempotence lemma for the cubic equation. [Lean proof](proof.lean)
