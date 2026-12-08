# An infinite family of solvable counterexamples to Moretó’s global picky conjectures

In infinitely many solvable groups, three picky elements give 1,100 irreducible characters globally and 1,148 in the Sylow normalizer.

## Result

For each odd positive integer $m$, let $E_m$ be the extraspecial Heisenberg group of order $3^{2m+1}$. Let $Q_8$ act on it by the same quaternion action on each two-dimensional symplectic summand. In the cyclic wreath product $(E_m\rtimes Q_8)\wr C_3$, the three elements $(z,z,i)$, $(z,z,j)$ and $(z,z,ij)$ of $P=Q_8^3$ each have $P$ as their unique Sylow 2-subgroup. In the full group 1,100 irreducible characters are nonzero on at least one of the three. In the Sylow normalizer 1,148 are nonzero on at least one. Every singleton gives 932 on both sides, and every pair gives 1,040 on both sides.

## Source and scope

Alexander Moretó’s Conjecture 2.4 asks for equality on every set of picky elements of one Sylow subgroup. The three-element discrepancy disproves it and its strengthening, Conjecture 2.5. Equality on single picky elements is a separate problem. [Moretó, Conjectures 2.4 and 2.5](https://arxiv.org/pdf/2605.11988v3#page=7).

## Proof

Write $E_m=V\times\mathbb F_3$ for the Heisenberg group with product

$$
(v,t)(w,s)=(v+w,t+s+\tfrac12\omega(v,w)),
$$

where $V=(\mathbb F_3^2)^m$ and $\omega$ is the sum of the standard alternating forms. On each plane, take the matrices
$$
i=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
j=\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
They square to $-I$ and anticommute. Each nonidentity quaternion element fixes only the zero vector, so its centralizer in $E_m$ is the center $Z_m$. The Sylow 2-subgroups of $E_m\rtimes Q_8$ are the conjugates of $Q_8$ by $E_m$. If a conjugate contains a nonidentity $u\in Q_8$, then its conjugator centralizes $u$, since the conjugate of $u$ has unchanged image in the quotient by $E_m$. It follows that $u$ is picky and the normalizer of $Q_8$ is $B=Z_m\times Q_8$. Sylow 2-subgroups of the cyclic wreath product lie in its base. Each witness has three nonidentity coordinates, so it lies only in the product of the original quaternion subgroups. The Sylow normalizer is the cyclic wreath product of $B$.

Let $T_m=E_m\rtimes Q_8$. Divide each character's values at $i,j,k$ by its value at $z$ whenever the latter is nonzero. The twelve sign rows of $B$ give the four triples of product $+1$, each three times. For odd $m$, the sign rows of $T_m$ have every triple of product $+1$ once and every triple of product $-1$ twice. Each factor has three additional rows with value nonzero at $z$ and zero at $i,j,k$. In $T_m$, the negative products come from the extensions of the two nonlinear Heisenberg characters. In one plane the extension restricts to the sum of a linear and the degree-two quaternion character. Its value at $z$ is $-1$, while its values at $i,j,k$ have product $+1$. The odd tensor powers preserve these signs. The paper derives the extension and lists all relevant characters.

A nonconstant triple of factor characters induces one character per cyclic orbit. At $(z,z,u)$, its normalized value is the sum of the three normalized values at $u$. The 608 characters arising from three sign rows, including the extensions of constant triples, and the 108 arising from one sign row are supported on every nonempty subset. With two sign rows, place the unique zero row last. The induced character vanishes on the selected columns exactly when the two sign rows are opposite there. There are $144/2^s$ such ordered pairs per zero row for a set of $s=1$ or $s=2$ columns on either side. For all three columns there are sixteen opposite ordered pairs in $T_m$ per zero row and none in $B$, because negating a sign triple reverses its product. Thus $48$ cancellations give $1100$ characters in the group and $1148$ in its Sylow normalizer.

## Verification

The odd family is covered by the written argument and a separate Lean 4.33.1 formalization. Independent GAP checks reproduce the counts for the first two odd parameters. See the paper and the replay archive for the named declarations, checksums and commands. Human expert review is pending.
