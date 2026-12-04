# Volume gain bounds for nonnegative-radius thickenings of compact convex sets with positive-radius inscribed and enclosing balls in finite-dimensional Euclidean space

## Source and exact scope

Peter El Ghazal's 2025 MathOverflow problem asks for bounds on the volume gained when a compact convex body is thickened by a Euclidean ball. It seeks estimates using simple quantities such as the original volume, the dimension, the inradius, and the circumradius. It also asks about the literature, asymptotics in several regimes, and extremal bodies. [MathOverflow problem](https://mathoverflow.net/questions/504633)

Statement from LeftToSolve's open-math-agents repository (commit f1ed72bf6de0ad647955bde740bfd5f03774a60e).

Write $B(c,s)$ for the closed Euclidean ball of radius $s$ centered at $c$. The Minkowski sum $A+B$, written $A\oplus B$ in the problem, consists of all sums $a+b$ with $a\in A$ and $b\in B$. Thickening by radius $r$ means adding $B(0,r)$. The theorem uses ordinary Euclidean volume, represented in Lean by the real value of the volume measure on compact sets.

In every finite Euclidean dimension, the theorem applies to a compact convex set that contains a ball of positive radius and lies inside another ball of positive radius. The two centers may be chosen independently. At any nonnegative thickening radius, the enclosing radius gives a lower bound on the volume gain and the inscribed radius gives an upper bound. Each bound multiplies the original volume by a factor that depends on the dimension, the thickening radius, and the radius of the corresponding ball. The pair of inequalities is a supporting result for the problem's request for bounds. For a convex body, the largest inscribed ball and the smallest enclosing ball give the bounds in terms of its inradius and circumradius.

The source comments suggest the Brunn–Minkowski inequality and discuss the first-order term at small thickening radii for smooth bodies. [Brunn–Minkowski comment](https://mathoverflow.net/questions/504633#comment1315551_504633) [Small-radius comment](https://mathoverflow.net/questions/504633#comment1315561_504633)

**Theorem.** For every $n\in\mathbb N$, suppose $K\subseteq\mathbb R^n$ is compact and convex. Take any $c,d\in\mathbb R^n$ and $r,\rho,R\in\mathbb R$ such that

$$
r\ge 0,\qquad \rho>0,\qquad R>0,\qquad B(c,\rho)\subseteq K\subseteq B(d,R).
$$

Writing $V=V_n(K)$ and $W=V_n(K+B(0,r))$ for the original and thickened volumes, respectively, we have

$$
\bigl((1+r/R)^n-1\bigr)V
\ \le\ W-V\ \le\
\bigl((1+r/\rho)^n-1\bigr)V.
$$

## Proof

If $r=0$, then $B(0,r)=\{0\}$ and $K+B(0,r)=K$. Both bounds and the volume gain are zero. Assume from now on that $r>0$.

### Dilation about the enclosing ball's center

Put $u=r/R$ and define $D_d(x)=(1+u)x-ud$. For each $x\in K$, the enclosing-ball hypothesis gives $\|x-d\|\le R$. Since $u\ge 0$ and $R>0$,

$$
\|u(x-d)\|=u\|x-d\|\le uR=r.
$$

Thus $D_d(x)=x+u(x-d)$ is the sum of a point in $K$ and a point in $B(0,r)$. This proves $D_d(K)\subseteq K+B(0,r)$.

### Dilation about the inscribed ball's center

Put $t=r/\rho>0$ and define $D_c(y)=(1+t)y-tc$. Take any $z\in K+B(0,r)$ and write $z=x+b$ with $x\in K$ and $\|b\|\le r$. The point $p=c+t^{-1}b$ satisfies

$$
\|p-c\|=t^{-1}\|b\|\le t^{-1}r=\rho,
$$

so $p\in K$ by the inscribed-ball hypothesis. The coefficients $1/(1+t)$ and $t/(1+t)$ are nonnegative and sum to one. Convexity therefore gives

$$
y=\frac{1}{1+t}x+\frac{t}{1+t}p\in K.
$$

Substitution yields $D_c(y)=x+tp-tc=x+b=z$. Hence $K+B(0,r)\subseteq D_c(K)$.

### Volume comparison

The volume measure is translation invariant, and the Haar measure scaling law in dimension $n$ multiplies volume by $a^n$ under scalar dilation by a nonnegative factor $a$. The checked proof applies these facts to affine images $x\mapsto ax+v$, the composition of scalar dilation and translation. Both factors used here, $1+u$ and $1+t$, are positive.

The thickened set is compact because it is the image of the product of $K$ and the compact ball $B(0,r)$ under continuous addition. The affine images of $K$ are compact by continuity as well. In particular, the larger set in each inclusion has finite volume, so monotonicity of the volume measure gives the same inequalities after passing to real values. Applying the affine volume formula gives

$$
(1+r/R)^n V\le W\le (1+r/\rho)^n V.
$$

Subtracting $V$ and factoring it out of each bound gives the claimed inequalities.

## Lean statements

- `OMA.S_mo_504633.main` states the two real-valued volume gain bounds for compact convex subsets of Euclidean space with the specified ball inclusions and radii. [Lean statement](statement.lean)
- `volume_affine_mo504633` gives the real-valued volume formula for the image of a set under nonnegative scalar dilation followed by translation.
- `outer_dilation_mo504633` puts the dilation about the enclosing ball's center inside the thickened set. It uses the enclosing-ball inclusion and the radius hypotheses.
- `inner_dilation_mo504633` puts the thickened set inside the dilation about the inscribed ball's center. It uses convexity and the inscribed-ball inclusion for positive thickening radius.
- `OMA.solution` proves the type of `OMA.S_mo_504633.main`, handling radius zero separately and combining the two inclusions with volume scaling and monotonicity for positive radius. [Lean proof](proof.lean)
