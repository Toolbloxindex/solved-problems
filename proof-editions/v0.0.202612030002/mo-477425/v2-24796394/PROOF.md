# A counterexample to graded Jacobson radical splitting over $\mathbb F_2(t)$

## Source and exact scope

The [2024 MathOverflow problem](https://mathoverflow.net/questions/477425) asks whether a $\mathbb Z$-graded algebra with finite-dimensional homogeneous components splits over its graded Jacobson radical. The ground field may be arbitrary. The graded radical is the intersection of maximal proper homogeneous left ideals. The proposed complement is a unital subalgebra, with no grading condition, and the proposed splitting is a direct sum of vector spaces over the ground field.

**Counterexample.** Over $K=\mathbb F_2(t)$, the algebra $A=K[X]/((X^2-t)^2)$ with its entire grading in degree zero has no $K$-subalgebra $S$ with $A=S\oplus J$, where $J$ is its graded Jacobson radical.

## Proof

Put $f=X^2-t$. It is a monic quadratic and has no root in $K$. Indeed, if $a^2=t$, then $a\ne0$. For a nonzero rational function, define its degree as the degree of its numerator minus that of its denominator. Degrees add under multiplication, so $2\deg a=\deg t=1$, which is impossible for an integer degree. Any factorization of a quadratic into nonconstant factors has a linear factor, so $f$ is irreducible. The quotient $E=K[X]/(f)$ is therefore a field. Lean checked that the quadratic has degree two and that a doubled integer cannot equal one.

Give $A$ the grading $A_0=A$ and $A_j=0$ for every nonzero $j$. This is a unital algebra grading, since every element equals its degree-zero component and the only possible nonzero products occur in degree zero. The monic polynomial $f^2$ has degree four and division by it gives representatives of degree at most three. Hence $A_0$ is finite-dimensional, and so is each zero component. Every ideal is homogeneous in this grading.

The natural map $\pi:A\to E$ sends the class of a polynomial modulo $f^2$ to its class modulo $f$, and is onto. Its kernel is a maximal proper ideal, so $J\subseteq\ker\pi$. If $z\in\ker\pi$, any representative of $z$ is divisible by $f$, and its square is divisible by $f^2$. Thus $z^2=0$. Conversely every square-zero element lies in $J$, because every maximal proper ideal of this commutative algebra has field quotient and so contains every square-zero element. This gives $J=\ker\pi$.

Write $r$ for the class of $X$ and $q=r^2-t$ for the class of $f$. Then $q^2=0$, while $q\ne0$ because the nonzero polynomial $f$ of degree two is not divisible by $f^2$ of degree four. If a complement $S$ existed, we could write $r=s+z$ with $s\in S$ and $z\in J$. In the commutative algebra of characteristic two,
$$
r^2=s^2+2sz+z^2=s^2.
$$
It follows that $q=s^2-t$ belongs to $S$, because $S$ is a $K$-subalgebra. Also $q\in J$ because $q^2=0$. This gives a nonzero element of $S\cap J$, contradicting the direct sum.

## Lean statements

OMA.S_mo_477425.main states the proposed complement for every ground field and every grading with finite-dimensional components. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-477425/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030016/results/mo-477425/proof.lean)
