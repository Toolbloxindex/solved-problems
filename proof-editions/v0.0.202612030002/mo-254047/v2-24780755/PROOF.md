# Flatness descends from dual monoid algebras for nested sharp rational cones

## Source and exact scope

Fred Rohrer asked about the inclusion of the lattice points of the duals of nested sharp rational polyhedral cones. A lattice $N$ is the integer span of a real basis of the finite-dimensional space $V$, and $M$ is its dual lattice of real linear forms integral on $N$. A rational polyhedral cone here is cut out by finitely many homogeneous inequalities with covectors in $M$, and sharp means that $x$ and $-x$ can both lie in the cone only for $x=0$. For a cone $C$, write $C^\vee_M$ for the additive monoid of forms in $M$ nonnegative on $C$. [MathOverflow 254047 (2016)](https://mathoverflow.net/questions/254047).

**Theorem.** Let $\sigma\subseteq\tau$ be sharp rational polyhedral cones as above, and let $u:A=\tau^\vee_M\hookrightarrow B=\sigma^\vee_M$. If $R[B]$ is flat over $R[A]$ via $u$ for some nonzero commutative ring $R$ with identity, then $u$ is flat as a monoid map. Explicitly, for all $b,b'\in B$ there exist $c\in B$ and $d,d'\in A$ with $u(d)+c=b$ and $u(d')+c=b'$. Also, if $u(a)+b=u(a')+b$ with $a,a'\in A$ and $b\in B$, then there are $c\in B$ and $d\in A$ with $u(d)+c=b$ and $a+d=a'+d$.

## Proof

### A common translate

Write $\tau=\{x:m(x)\ge0\text{ for all }m\in F\}$ for a finite set $F\subseteq M$. If a vector annihilates all of $F$, it and its negative belong to $\tau$, so it is zero by sharpness. Finite-dimensional duality now gives $\operatorname{span}_{\mathbb R}F=V^*$.

For $b,b'\in B$ write $b-b'=\sum_{m\in F}k_m m$ with real coefficients and put $s=\sum_{m\in F}m$. Choose a natural number $n$ at least $\sum_{m\in F}\max(0,-k_m)$. Both $a=ns$ and $a'=ns+(b-b')$ are integral on the lattice. Both are nonnegative on $\tau$, since $n\ge0$ and $n+k_m\ge0$ for every $m$. Thus $a,a'\in A$ and $u(a)+b=u(a')+b'$.

### From the translate to a common predecessor

Write $X^e$ for the basis monomial with exponent $e$ in either monoid algebra. The last equality gives a relation $X^a X^b-X^{a'}X^{b'}=0$ in $R[B]$, with the factors from $R[A]$ acting through $u$. By flatness, the pair $(X^b,X^{b'})$ is the image of an element of $\ker(X^a,-X^{a'})\otimes_{R[A]}R[B]$, where the kernel is taken in $R[A]^2$. In other words, there are finitely many $P_j,Q_j\in R[A]$ and $W_j\in R[B]$ such that
$$
X^b=\sum_j u_*(P_j)W_j,\qquad
X^{b'}=\sum_j u_*(Q_j)W_j,\qquad
X^aP_j=X^{a'}Q_j\quad\text{for every }j.
$$
This is the relation criterion for module flatness, obtained by tensoring the kernel sequence.

The coefficient of $X^b$ on the left of the first equality is $1\ne0$. Some summand on the right therefore has nonzero coefficient at $b$. In the convolution giving that coefficient, some term uses an exponent $u(d)$ of $u_*(P_j)$ and an exponent $c$ of $W_j$ with $u(d)+c=b$. Injectivity of $u$ makes the coefficient of $P_j$ at $d$ nonzero. Since translations in $A$ are injective, the coefficient of $X^aP_j$ at $a+d$ is exactly that coefficient. The equality with $X^{a'}Q_j$ then gives an exponent $d'$ of $Q_j$ with $a+d=a'+d'$. Applying $u$ and adding $c$ gives
$$
u(a')+u(d')+c=u(a)+u(d)+c=u(a)+b=u(a')+b'.
$$
Cancel $u(a')$ in $B$ to obtain $u(d')+c=b'$. For the parallel-arrow condition, cancel $b$ in $u(a)+b=u(a')+b$ and use injectivity of $u$ to get $a=a'$. Then $c=b,d=0$ satisfy the required identities.

## Lean statements

`OMA.S_mo_254047.main` states descent of flatness and `OMA.solution` proves it. `mo254047_common_translate` constructs $a,a'$ using the defining covectors, while `mo254047_common_predecessor` extracts $c,d,d'$ from the algebra relation. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-254047/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-254047/proof.lean).
