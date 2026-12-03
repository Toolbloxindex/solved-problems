# A cyclic cubic extension in which the prescribed element becomes a norm

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/298362) (2018).

**Theorem.** Let $E/K$ be Galois of degree six with group $S_3$, let $s_1,s_2$ be distinct transpositions, and set $s=s_1$ and $\sigma=s_1s_2$. Suppose both transpositions send $x\in E$ to $x^{-1}$ and $x$ is outside the norm image $y\mapsto y\sigma(y)\sigma^2(y)$ on $E$. There is a degree-three extension $L/E$ such that $L/K$ is Galois, with group isomorphic to $C_3\times S_3$ and restriction to $E$ given by projection to $S_3$. For the lift $\widetilde\sigma$ given by this splitting there is $y\in L$ with $y\widetilde\sigma(y)\widetilde\sigma^2(y)=x$. This includes the case of characteristic three.

## Proof

### A division ring of matrices

We have $x\ne0$, $\sigma(x)=x$, and $s\sigma s^{-1}=\sigma^{-1}$. On $E^3$ define the $\sigma$-semilinear map

$$
T(v_0,v_1,v_2)=(x\sigma(v_2),\sigma(v_0),\sigma(v_1))
$$

and the $s$-semilinear map $S(v_0,v_1,v_2)=(s(v_0),x^{-1}s(v_2),x^{-1}s(v_1))$. Let $D$ be the ring of $E$-linear endomorphisms commuting with both. It contains the scalar matrices over $K$. Since $T^3=x\,\mathrm{id}$, a $T$-invariant line spanned by $v$ would give $Tv=yv$ and hence $x=y\sigma(y)\sigma^2(y)$. If a nonzero matrix in $D$ were singular, either its kernel or its image would be a $T$-invariant line. All nonzero matrices in $D$ are therefore invertible, and their inverses commute with the same maps.

Pick $t$ outside $K$ in the cubic fixed field of $s$. Since the fixed fields of $s$ and of $\sigma$ intersect in $K$, $\sigma$ moves $t$. If the characteristic is three, set $a=1$. Otherwise set $a=(3t-t-\sigma t-\sigma^2t)^{-1}$. The denominator is nonzero since $t\notin K$, and has sum zero under the three powers of $\sigma$. In characteristic three the choice $a=1$ also gives $\sum_{i=0}^2\sigma^i(a^{-1})=0$. Multiplying this identity by $a\sigma(a)\sigma^2(a)$ gives $a\sigma(a)+a\sigma^2(a)+\sigma(a)\sigma^2(a)=0$. Both choices of $a$ are fixed by $s$.

The diagonal matrix with entries $t,\sigma(t),\sigma^2(t)$ and the matrix

$$
d=\begin{pmatrix}
0&a&ax\\
\sigma(a)&0&\sigma(a)\\
x^{-1}\sigma^2(a)&\sigma^2(a)&0
\end{pmatrix}
$$

belong to $D$. For a matrix $M$ the two commutations are $M C_T=C_T\sigma(M)$ and $M C_S=C_S s(M)$, where $C_T,C_S$ are the coefficient matrices of $T,S$ and the automorphisms act entrywise. Substitution uses $\sigma(x)=x$, $s(x)=x^{-1}$ and $s\sigma=\sigma^{-1}s$. They do not commute, by comparing the first row and second column. The characteristic polynomial of $d$ is $X^3-a\sigma(a)\sigma^2(a)(x+x^{-1})$, since the terms of degree one cancel by the identity for $a$. Hence $d^3$ is scalar, and conjugation by $d$ defines a nontrivial $K$-linear automorphism $\phi$ of $D$ with $\phi^3=1$.

### A cyclic cubic polynomial

There is $b\in D$ with $u=\phi(b)-b\ne0$ such that $z=u^{-1}\phi(u)$ is outside $K$. Otherwise every nonzero vector in the $K$-linear image of $\phi-1$ would be an eigenvector of $\phi$ with eigenvalue in $K$, so the restriction would be multiplication by a single scalar $c$. The relation $u+\phi(u)+\phi^2(u)=0$ gives $c^2+c+1=0$. If $c\ne1$, then $(\phi-1)(u^{-1})=(c^{-1}-1)u^{-1}$, so $u^{-1}$ belongs to the image of $\phi-1$ and has eigenvalue $c^{-1}$, a contradiction since $c^{-1}\ne c$. If $c=1$, the characteristic is three and $(\phi-1)^2=0$. But for $u=\phi(b)-b\ne0$ we then have $(\phi-1)^2(b^2)=2u^2\ne0$, again a contradiction.

For this $z$, cyclic summation gives $\phi(z)=-z^{-1}-1$. The characteristic polynomial $P$ of $z$ is defined over $K$ because its coefficients are fixed by $s$ and $\sigma$: each entrywise conjugate of $z$ is similar to $z$ by the defining semilinear commutations. If $P$ had a root $c$ in $K$, then $z-cI$ would be a nonzero singular element of $D$. Thus the cubic $P$ is irreducible over $K$.

If $r$ is a root, similarity of $z$ with $-z^{-1}-1$ makes $m(r)=-r^{-1}-1$ a root too. The map $m$ has order three away from $0,-1$, neither of which can be a root. A fixed point satisfies $r^2+r+1=0$, impossible for a root of the irreducible cubic. The three roots are therefore exactly $r,m(r),m^2(r)$. If a root belonged to $E$, each transposition would permute these roots and commute with $m$. A permutation commuting with this three-cycle and of order dividing two is the identity. Both transpositions would fix the root, placing it in $K$, a contradiction. So $P$ remains irreducible over $E$.

### The extension and the norm

Take $L=E(r)$. All three roots lie in $K(r)$ and are distinct, giving a cyclic cubic extension over $K$ inside $L$. Since $P$ is irreducible over $E$, the two extensions have compositum of degree $18$ over $K$. The automorphisms that send $r$ around its three-cycle and fix $E$ commute with the automorphisms that act on $E$ and fix $r$. Together they give $C_3\times S_3$ and the required splitting.

Extend the matrix $z$ to $L$ and extend $T$ by replacing $\sigma$ with its lift $\widetilde\sigma$, which fixes $r$. The $r$-eigenspace is a line because the three eigenvalues are distinct. It is $T$-invariant because $z$ commutes with the extended semilinear map and $r$ is fixed. On a nonzero vector $v$ of that line write $Tv=yv$ and compare $T^3v=xv$ with the iterated semilinear action. This gives the desired norm identity.

## Lean statements

- `OMA.S_mo_298362.main` states the norm obstruction over $E$ and the desired splitting and norm over $L$. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-298362/statement.lean).
- `OMA.solution` constructs the cubic extension and proves the norm identity. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-298362/proof.lean).
