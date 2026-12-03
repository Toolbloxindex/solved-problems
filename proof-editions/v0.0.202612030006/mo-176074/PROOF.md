# Holomorphic rational restrictions need not be dense on an open Stein set

There is an open Stein subset of $\mathbb C^2$ on which the restrictions of ambient rational functions that are holomorphic there are not dense in the compact-open topology. The example is disconnected.

## Proof

Use coordinates $(z,w)$ and set

$$
U=(\mathbb C\times\{\operatorname{Re}w>0\})\cup
  (\mathbb C^\times\times\{\operatorname{Re}w<0\}).
$$

Both pieces are products of Stein open sets in the complex line, hence Stein, and their disjoint union is Stein. Let $f$ be zero on the right-half-plane component and $1/z$ on the left-half-plane component.

Suppose $g$ is a holomorphic restriction of $P(z,w)/Q(z,w)$, with $Q\ne0$. Regard the two polynomials as polynomials in $z$ with coefficients in $\mathbb C[w]$. On every right-half-plane slice where the leading coefficient of $Q$ is nonzero, the specialized rational function extends holomorphically to the whole $z$-plane. Each zero of the specialized denominator must then cancel with its full multiplicity, so the specialized denominator divides the specialized numerator.

Divide $P$ by $Q$ as polynomials in $z$ over $\mathbb C(w)$. The coefficients of the remainder are rational functions of $w$ with possible poles only among the finitely many zeros of a common denominator. The remainder vanishes on the right-half-plane slices outside this finite set, so it vanishes identically. Thus for generic $w$ in the left half-plane, the restriction of $g$ to the punctured $z$-slice agrees with a polynomial in $z$.

Fix the compact set $K=\{|z|=1\}\times\{|w+1|\le1/2\}$ in $U$. Choose $w$ in the interior disk avoiding the finite exceptional set for the given rational function. If $g$ approximated $f$ on $K$ within $1/2$, the polynomial $r$ on that slice would satisfy $|zr(z)-1|<1/2$ on the unit circle. The maximum modulus principle would give the same bound at zero, where the modulus is one. Hence no such approximation is possible.

[Source problem on MathOverflow](https://mathoverflow.net/questions/176074)
