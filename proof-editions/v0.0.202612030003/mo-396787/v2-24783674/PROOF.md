# Continuous Fejér–Riesz factorization on the circle

## Source and exact scope

Stefano Rossi asked whether Fejér–Riesz factorization extends to Laurent polynomials whose coefficients vary continuously over a compact parameter space. Nonnegativity on the unit circle means the values are real and at least zero. The checked statement asks for a factor with a finite two-sided exponent bound and continuous complex coefficients. It assumes compactness of the parameter space, with no separation hypothesis. [MathOverflow 396787 (2021)](https://mathoverflow.net/questions/396787).

**Theorem.** Let $X$ be a compact topological space, let $N$ be a nonnegative integer, and let $c_k:X\to\mathbb C$ be continuous for $-N\le k\le N$. If $p_x(z)=\sum_{k=-N}^N c_k(x)z^k$ is real and nonnegative for all $x\in X$, $|z|=1$, then there are a nonnegative integer $M$ and continuous $d_k:X\to\mathbb C$ for $-M\le k\le M$ such that
$$
p_x(z)=\left|\sum_{k=-M}^M d_k(x)z^k\right|^2
\qquad(x\in X,\ |z|=1).
$$

## Proof

### Factorization on the real axis

For real $t$, put $z(t)=(t+i)/(t-i)$. Define the polynomial
$$
P_x(T)=\sum_{k=-N}^N c_k(x)(T+i)^{N+k}(T-i)^{N-k}.
$$
It has degree at most $2N$, its evaluations vary continuously with $x$, and $P_x(t)=(1+t^2)^N p_x(z(t))$ is real and nonnegative. For a polynomial $P$, write $P^*$ for coefficientwise conjugation. Since $P_x$ and $P_x^*$ agree on the real axis, they are equal.

For each $x$ there is a factor $Q_x$ with $P_x=Q_xQ_x^*$, with no roots in the open upper half-plane if nonzero, and with $Q_x(i)$ real and nonnegative. To construct it, a nonnegative constant polynomial has its nonnegative square root as factor. For higher degree, take a root $r$ in the closed lower half-plane, conjugating a root if necessary. If $r$ is nonreal, $P_x=P_x^*$ also gives the conjugate root. If $r$ is real and $P_x=(T-r)A$, then $A$ has real coefficients and is nonpositive to the left of $r$ and nonnegative to the right, so $A(r)=0$. In either case remove the pair $(T-r)(T-\bar r)$. Its values on the real axis are positive away from at most one point. The quotient has real coefficients by cancellation and is nonnegative on the real axis by continuity. Induct on degree and multiply the resulting factor by $T-r$. Normalize the nonzero factor by multiplication by $|Q_x(i)|/Q_x(i)$, which preserves the product. For a nonzero factor the degree identity $2\deg Q_x=\deg P_x$ gives $\deg Q_x\le N$.

The normalized factor is unique. In a product $QQ^*$ of the required form each lower-half-plane root belongs wholly to $Q$, and at each real root the multiplicity in $Q$ is half that in the product. Equal products therefore give the same roots with multiplicity and factors differing just by a constant. That constant has absolute value one by the product identity, and equals one by positivity at $i$. The zero product forces the zero factor.

### Continuity of the normalized factors

For polynomials $Q$ of degree at most $N$, the restriction on roots, allowing $Q=0$, is a closed condition on the coefficients. In fact it is equivalent to all inequalities
$$
|Q(v)|\le \left(1+\frac{|v-z|}{\operatorname{Im}z}\right)^N|Q(z)|
\qquad(\operatorname{Im}z>0,\ v\in\mathbb C).
$$
For each root $r$ in the closed lower half-plane, $|z-r|\ge\operatorname{Im}z$, and the triangle inequality bounds $|v-r|/|z-r|$ by the displayed factor. Multiply over all roots. Conversely, an upper-half-plane root forces every value of $Q$ to be zero by the inequalities. The normalization at $i$ is closed as well.

Regard the coefficient vector $q_x$ of $Q_x$ as an element of $\mathbb C^{N+1}$. On its compact closed unit ball let $P_u$ denote the polynomial with coefficient vector $u$, and put $a(u)=1-\|u\|$. Consider the set of pairs $(x,u)$ for which $P_u$ has the root restriction and normalization, and for every real $t$,
$$
|P_u(t)|^2=a(u)^2 P_x(t).
$$
This set is closed, by the root inequalities and continuity of evaluation, the norm, and $P_x(t)$ in $x$. Its fiber over $x$ contains $u_x=q_x/(1+\|q_x\|)$. Every point of the fiber has $\|u\|<1$: if $a(u)=0$ then $P_u$ vanishes on all real numbers, giving $u=0$ and contradicting $\|u\|=1$. Dividing $P_u$ by the positive $a(u)$ gives the unique normalized factor of $P_x$, so $u=a(u)q_x$. The identity $a(u)=1-\|u\|$ then forces $u=u_x$. Projection from a product with a compact space is closed. For any closed subset of the unit ball, intersect the closed graph with its inverse image under the second projection and project to $X$. This shows that $x\mapsto u_x$ is continuous, and $q_x=u_x/a(u_x)$ is continuous as well.

### Return to the circle

Write $Q_x(T)=\sum_{j=0}^N q_{x,j}T^j$. The inverse substitution gives $t/(t-i)=(z(t)+1)/2$ and $1/(t-i)=(z(t)-1)/(2i)$. Therefore the polynomial
$$
R_x(z)=\sum_{j=0}^N q_{x,j}
\left(\frac{z+1}{2}\right)^j
\left(\frac{z-1}{2i}\right)^{N-j}
$$
equals $Q_x(t)/(t-i)^N$ at $z=z(t)$ and has continuous coefficients. Its absolute square at those points is $P_x(t)/(1+t^2)^N=p_x(z(t))$. The points $z(t)$ fill the circle minus $1$, a dense subset, so the identity holds everywhere by continuity. Take the coefficients of $R_x$ with $M=N$, using zeros for negative powers.

## Lean statements

`OMA.S_mo_396787.main` states the Laurent polynomial factorization, and `OMA.solution` proves it. `Mo396787.mo_exists_normal` and `Mo396787.mo_norm_unique` give the normalized polynomial factor, `Mo396787.mo_cont_factor` proves continuity through the compact ball, and `Mo396787.mo_back_eval` gives the reverse substitution. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-396787/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-396787/proof.lean).
