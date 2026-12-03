# Each of two distinct linear forms is larger somewhere on the unit sphere

## Source and exact scope

The MathOverflow problem [Symmetry on a sphere](https://mathoverflow.net/questions/181824) is the source. The upstream statement, submitted by @Genbox, treats the linear case of the example described in its header, in which a function on the sphere is compared with its composition with a rotation.

We use the real Euclidean inner product $\langle a,x\rangle$ on $\mathbb R^3$ and its norm $\|x\|$. The sphere is the unit sphere centered at the origin. For the linear function $u(x)=\langle a,x\rangle$ and a rotation $R$, orthogonality gives $u(Rx)=\langle R^{-1}a,x\rangle$. Thus the rotation comparison fits the theorem with $b=R^{-1}a$ when $R^{-1}a\ne a$. The formal statement takes any two distinct coefficient vectors and gives the comparison on all of $\mathbb R^3$, with a witness on the unit sphere for each strict ordering.

**Theorem.** For every $a,b\in\mathbb R^3$ with $a\ne b$, the following hold.

1. For every $x\in\mathbb R^3$, $\langle a,x\rangle>\langle b,x\rangle$ if and only if $0<\langle a-b,x\rangle$.
2. There exists $x\in\mathbb R^3$ with $\|x\|=1$ and $\langle a,x\rangle>\langle b,x\rangle$.
3. There exists $x\in\mathbb R^3$ with $\|x\|=1$ and $\langle a,x\rangle<\langle b,x\rangle$.

## Proof

Fix $a\ne b$ and write $v=a-b$. For any $y\in\mathbb R^3$, linearity of the real inner product in its first argument gives
$$
\langle a,y\rangle-\langle b,y\rangle=\langle v,y\rangle.
$$
A difference of real numbers is positive exactly when its first term is greater than its second. This proves the equivalence. On the unit sphere, it identifies the region of strict greater-than comparison as the open hemisphere cut out by $\langle v,y\rangle>0$.

Since $a\ne b$, we have $v\ne 0$, and positive definiteness of the norm gives $\|v\|>0$. Take $x=\|v\|^{-1}v$. The inverse is positive, so homogeneity of the norm gives
$$
\|x\|=\big|\|v\|^{-1}\big|\,\|v\|=\|v\|^{-1}\|v\|=1.
$$
By linearity in the second argument and the identity $\langle v,v\rangle=\|v\|^2$, we have
$$
\langle v,x\rangle=\|v\|^{-1}\langle v,v\rangle
=\|v\|^{-1}\|v\|^2>0,
$$
because both factors are positive. The equivalence now gives $\langle a,x\rangle>\langle b,x\rangle$.

For the other strict ordering, take $-x$. Its norm is $\|x\|=1$, and linearity in the second argument gives $\langle v,-x\rangle=-\langle v,x\rangle<0$. The difference identity above at $y=-x$ then gives $\langle a,-x\rangle-\langle b,-x\rangle<0$, which means $\langle a,-x\rangle<\langle b,-x\rangle$.

## Lean statements

- `OMA.S_mo_181824.main` states the equivalence for all vectors and the two unit-sphere existence claims for distinct coefficients in `EuclideanSpace ℝ (Fin 3)`. [Lean statement](statement.lean)
- `OMA.solution` proves that statement by using the inner-product difference identity and taking the normalized difference and its negative as witnesses. [Lean proof](proof.lean)
