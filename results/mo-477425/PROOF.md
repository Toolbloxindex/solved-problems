# A graded-finite algebra whose radical has no algebra complement

There is a finite-dimensional algebra concentrated in degree zero whose graded Jacobson radical has no complementary subalgebra over the ground field. Thus the complement need not exist over an arbitrary field.

## Proof

Let $K=\mathbb F_2(t)$ and put $p(X)=X^2-t$. It is irreducible because the valuation at $t=0$ of a square is even and that of $t$ is one. Set $A=K[X]/(p^2)$ and let $r$ be the image of $X$. The ideal $J=(p)/(p^2)$ is square-zero and the quotient by it is the field $K[X]/(p)$. Therefore $J$ is the Jacobson radical. Give $A$ the grading concentrated in degree zero. All its ideals are graded, so the graded Jacobson radical is again $J$.

Suppose a $K$-subalgebra $S$ complements $J$ as a vector space. Then $r=s+j$ with $s\in S$ and $j\in J$. In this commutative algebra of characteristic two, $r^2=s^2+j^2=s^2$. The nonzero element $r^2-t$ belongs to $J$, but it equals $s^2-t$ and therefore also belongs to $S$. This contradicts $S\cap J=0$.

[Source problem on MathOverflow](https://mathoverflow.net/questions/477425)
