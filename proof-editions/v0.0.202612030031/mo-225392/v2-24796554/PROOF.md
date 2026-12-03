# The upper and lower triangular subgroups of $\mathrm{SL}_2(\mathbb Q)$ are distinct and intersect in the diagonal subgroup

## Source and exact scope

MathOverflow problem 225392 asks whether two parabolic subgroups $P_1$ and $P_2$ of a reductive algebraic group with equal split-component Lie algebras $\mathfrak a_1=\mathfrak a_2$ must have equal adelic point groups $P_1(\mathbb A)=P_2(\mathbb A)$. Here $\mathbb A$ denotes the adeles of $\mathbb Q$, and $\mathfrak a_i$ is the Lie algebra of the split component in the Langlands decomposition for $P_i$. The catalogue credits Elias for the source problem. [MathOverflow problem 225392](https://mathoverflow.net/questions/225392)

At upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, the statement submitted by @Genbox concerns $2\times 2$ rational matrices of determinant one. Let $U$ be the set of such matrices with zero lower-left entry, $L$ the set with zero upper-right entry, and $T$ the set with both off-diagonal entries zero. These are the rational points of the upper and lower triangular parabolics of $\mathrm{SL}_2$ and their diagonal split torus, respectively.

A determinant-one rational matrix is both upper and lower triangular exactly when it is diagonal. The two triangular sets are distinct, and placing any nonzero rational number and its reciprocal on the diagonal gives a matrix in both sets. This is a supporting result for the source problem, limited to rational points. The adelic point groups and the hypothesis on split-component Lie algebras lie outside the theorem’s scope.

**Theorem.** With $U$, $L$, and $T$ as defined above, $U\cap L=T$ and $U\ne L$. Moreover, for every $t\in\mathbb Q$ with $t\ne 0$,
$$
\begin{pmatrix}t&0\\0&t^{-1}\end{pmatrix}\in U\cap L.
$$

## Proof

By set extensionality, it suffices to compare membership in $U\cap L$ and $T$ for an arbitrary rational $2\times 2$ matrix $m$. If $m\in U\cap L$, membership in $U$ gives $\det m=1$ and a zero lower-left entry, and membership in $L$ gives a zero upper-right entry. Thus $m\in T$. Conversely, if $m\in T$, its determinant condition together with the lower-left zero gives $m\in U$, and the same determinant condition together with the upper-right zero gives $m\in L$. This proves $U\cap L=T$.

To distinguish the two sets, take
$$
u=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
The formula $ad-bc$ for the determinant of a $2\times 2$ matrix with rows $(a,b)$ and $(c,d)$ gives $\det u=1\cdot 1-1\cdot 0=1$. The lower-left entry is zero and the upper-right entry is $1$. Lean verifies the two membership tests with `norm_num` on the single rational matrix $u$. Membership in $U$ is true and membership in $L$ is false. If $U=L$, then $u\in U$ would imply $u\in L$, a contradiction.

Finally, fix $t\in\mathbb Q$ and assume $t\ne 0$. The displayed diagonal matrix has both off-diagonal entries zero and determinant $tt^{-1}-0\cdot 0=1$. The last equality uses the multiplicative inverse identity in $\mathbb Q$, which applies because $t\ne 0$. Thus the matrix belongs to $T$, and the intersection identity puts it in $U\cap L$. Lean first rewrites the intersection as $T$, then uses `norm_num` with the nonzero hypothesis to verify the determinant and off-diagonal entries.

## Lean statements

- `OMA.S_mo_225392.Mat` is the type of $2\times 2$ rational matrices. Both indices start at zero.
- `OMA.S_mo_225392.upper`, `OMA.S_mo_225392.lower`, and `OMA.S_mo_225392.torus` define $U$, $L$, and $T$, respectively.
- `OMA.S_mo_225392.main` states the intersection equality, the inequality of the triangular sets, and the membership claim for every nonzero rational parameter. [Lean statement](statement.lean)
- `OMA.solution` proves the type of `OMA.S_mo_225392.main`. [Lean proof](proof.lean)
