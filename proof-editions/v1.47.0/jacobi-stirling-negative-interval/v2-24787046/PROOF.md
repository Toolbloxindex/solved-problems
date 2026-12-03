# The sharp negative Jacobi–Stirling cutoff and the double zero at parameter minus one

## Source and exact scope

[Lin and Zeng, §2 (2013)](https://arxiv.org/html/1309.4237v2#S2) use the second-kind Jacobi–Stirling diagonals $D_k(n)=\mathrm{JS}(n+k,n;u)$ with weight $n(n+u)$. Thus $D_0(n)=1$, $D_k(0)=0$ for $k\ge1$, and $D_k(n+1)=D_k(n)+(n+1)(n+1+u)D_{k-1}(n+1)$. The source normalization is
$$
A_k(x;u)=(1-x)^{3k+1}\sum_{n\ge0}D_k(n)x^n.
$$
This edition concerns real splitting of the numerators in the negative parameter range. Write $\Delta(u)$ for the discriminant of $A_2(x;u)/x$, the cubic
$$
(1+u)^2+(14+10u)x+(21-6u-3u^2)x^2+2(2-u)(1-u)x^3.
$$

**Theorem.** There exists $\ell\in(-121/100,-6/5)$ with $\Delta(\ell)=0$ such that, for every $u<0$, all the series $A_k(x;u)$, $k\ge1$, are represented by splitting real polynomials if and only if $\ell\le u$. At $u=-1$, each numerator is $x^2p_k(x)$ with $p_k$ splitting and $p_k(0)>0$.

## Proof outline

The complete checked argument is in Lean. In particular, it proves the two gap-counting steps below, the quantitative estimates for the odd step, and the separate initialization at rank three.

### The rank-two test and the range from minus one to zero

The proof constructs projective polynomials $P_0(y)=1+u+2y$ and $P_{m+1}=L_{1,m+3}L_{1+u,m+3}P_m$, with $L_{a,b}p=y(1+y)p'+(a+by)p$. In the binomial basis their coefficient sum against $\binom{n+m+1}{m+2+i}$ gives $D_{m+1}(n)$. This is proved by Pascal's identity and the two multiplications by $n+1$ and $n+1+u$ under the operators. Summing the binomial series gives the polynomial representative $x(1-x)^{2m+1}P_m(x/(1-x))$. It is unique by injectivity of polynomial inclusion into the series ring. Evaluating this formula at $m=1$ gives the above cubic after division by $x$.

For $u<0$ the cubic has nonzero leading coefficient and splits exactly when its discriminant is nonnegative. One factors out a real root and uses the quadratic discriminant, with a separate case when that quadratic shares the factored root. Lean verifies a positive expansion of $\Delta$ on $[-1,2]$ in the basis $t^j(1-t)^{6-j}$ for $t=(u+1)/3$. For $e\ge0$, it checks
$$
\Delta(-1-e)=6144-25600e-18176e^2-19200e^3-9344e^4-3520e^5-720e^6.
$$
Strict decrease in $e$ and the evaluated opposite signs at $u=-121/100,-6/5$ give the lower cutoff by continuity. If all ranks split then rank two passes this test.

For $-1<u<0$, the first projective polynomial has one negative root and each subsequent step has $0<a<b$. Dividing $L_{a,b}p$ by $y(1+y)p$ gives simple fractions with positive residues at the distinct nodes of the augmented polynomial. Between successive nodes the reciprocal sum changes sign, so the polynomial of cofactors splits, and the repeated-node factors supply the remaining roots. All are negative. The inverse change preserves splitting. At $u=-1$, the initial projective polynomial has a factor $y$, and $L_{a,b}(yp)=yL_{a+1,b+1}p$. After extracting this factor the other polynomial continues to split with negative roots, and its positive constant term is multiplied by a positive scalar at every step. The extra outer factor $x$ in the source normalization yields exactly $x^2$ with a splitting quotient positive at zero.

### The negative flank

Write $u=-1-e$ with $\ell\le u<-1$, so $0<e\le21/100$. Work in the original coordinate with $p=A_k/x$. If $M=3k+1$, the next reduced numerator is obtained by applying, in order, $\mathcal D_{-e,M+e}$ and $\mathcal D_{1,M}$, where $\mathcal D_{a,b}p=x(1-x)p'+(a+bx)p$. The conversion from the projective step is proved on monomials. The leading coefficients and evaluation at $0,1$ are controlled by this recurrence.

The induction state from rank three on is that the reduced numerator has simple real roots, none zero and all less than one, with exactly one positive root at odd rank and none at even rank. At rank three the proof counts signs from the rank-two cubic, including the case of its double root at discriminant zero. Subsequent root counts use the values of $\mathcal D_{a,b}p$ at an old zero $r$, namely $r(1-r)p'(r)$, together with the signs at the two ends of the intervals. At even ranks the all-negative state gives the next odd state by these alternating signs.

For the odd-to-even step, the ordinary alternating signs alone leave the last gap between the largest negative root and zero unresolved. Factor the reduced odd polynomial as its constant term times one positive-root factor $1-\lambda x$ and negative-root factors $1+s_i x$, with $\lambda>0$ and all $s_i>0$. Put $g=D_k(2)/e^k$ and $t=3e/g$. The coefficient estimates in the checked proof give $g>0$, show that $-t$ lies between the largest negative root and zero, and give $\mathcal D_{-e,M+e}p(-t)<0$. At the two ends of the gap the first-step polynomial is positive, so there is one root on each side of $-t$. The second operator and the signs in the other gaps then give the full degree's worth of distinct negative roots. This closes the induction and proves splitting for all ranks on the flank, including at the cutoff.

## Lean statements

JacobiNegativeGap.sharp_negative_source_series states the classification in the formal series normalization. JacobiNegativeGap.sourceNumerator_at_negOne states the exact factorization at minus one. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.47.0/results/jacobi-stirling-negative-interval/JacobiNegativeSource.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.47.0/results/jacobi-stirling-negative-interval/JacobiNegativeSource.lean)
