# A compact Lie group with a homogeneous metric not isometric to a left-invariant metric

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/420270) (2022).

**Counterexample.** There is a compact connected Lie group with a smooth Riemannian metric whose smooth isometries act transitively, and no diffeomorphism pulls back any left-invariant metric for the given group law to this metric.

## Proof

### Two group laws on the same manifold

Write $Q$ for the unit quaternions. Use the same manifold $\mathbb T^2\times Q$ to define two Lie groups. The group $H$ has the direct product law. In $G$, the second circle remains a direct factor and the first circle acts on $Q$ by rotating the $j,k$ plane. The action of $e^{i\theta}$ is conjugation by $e^{i\theta/2}\in Q$, well defined because the sign of the latter quaternion has no effect on conjugation.

These groups are not isomorphic. In $G$, the element made from the circle element $-1$ and the quaternion $i$ is central. The action of $-1$ is conjugation by $i$, and the two conjugations cancel. Its square is the quaternion $-1$, which is nontrivial and is the commutator of $i$ and $j$. In $H$, a central element whose square is a commutator must have trivial square. A central quaternion commutes with both $i$ and $j$, so it is real and is $1$ or $-1$. Its square is $1$, and the torus component of any commutator is trivial.

### A metric on the direct product

At the identity of $H$, let $u=(1,0,i)$ and $v=(0,1,j)$ in the Lie algebra. Choose the inner product that makes $u,v$ orthonormal, makes the quaternion Lie algebra orthogonal to them, and gives that Lie algebra any positive definite inner product. Extend by left translation. The metric duals of the resulting unit fields $U,V$ are the respective angular one-forms of the two projections to the circle. Their flows are right multiplication by $\exp(tu)$ and $\exp(tv)$, of period $2\pi$.

An isometry $f$ sufficiently close to the identity preserves both fields. For example, on an entire $U$-orbit $\gamma$, choose the smooth real angle of the ratio between the first circle coordinates of $f(\gamma(t))$ and $\gamma(t)$. Closeness ensures a single branch along the orbit, so this angle is periodic. Its derivative is
$$
\langle U_{f(\gamma(t))},df_{\gamma(t)}U_{\gamma(t)}\rangle-1\le0
$$
since both vectors are unit. A nonincreasing periodic function is constant, so equality holds and $df(U)=U$. The second circle proves $df(V)=V$.

An isometry preserving both fields commutes with their flows. To see the two one-parameter subgroups generate $H$, denote their elements at time $t$ by $A(t),B(t)$. The commutator of $B(\pi/2)$ and $A(-t/2)$ has trivial torus component and quaternion component $e^{it}$, since conjugation by $j$ reverses the $i$ axis. Interchanging $A,B$ gives the pure quaternions $e^{jt}$. These generate every unit quaternion. Indeed any such quaternion is $z+w j$ with complex coordinates in the $i$ plane, and $e^{ia}e^{j\theta}e^{ib}$ has coordinates $z=\cos\theta\,e^{i(a+b)}$ and $w=\sin\theta\,e^{i(a-b)}$. Choose $\theta$ from the moduli and $a,b$ from the two phases, choosing any phase for a zero coordinate. Canceling the quaternion portions of $A(t),B(t)$ now gives both pure circle factors. An isometry commuting with all right multiplications is left multiplication by its value at the identity.

### Transport to the other group law

Transport this metric from $H$ to $G$ by the identity of the underlying manifolds. The common manifold $\mathbb T^2\times Q$ is compact and connected. The metric is homogeneous because the left translations of $H$ act transitively. Suppose a diffeomorphism $d:H\to G$ takes the metric of $H$ to a left-invariant metric of $G$. Then $F_a(x)=d^{-1}(a\,d(x))$ is an isometry of $H$ for each $a\in G$. For $a$ close to the identity, $F_a$ is uniformly close to the identity of $H$ by joint continuity and compactness. By the preceding argument these $F_a$ are left translations. The set of such $a$ is a subgroup because $F_{ab}=F_a F_b$, and it contains a neighborhood of the identity. Its cosets are open, so connectedness of $G$ makes it all of $G$. The map $a\mapsto F_a(1_H)=d^{-1}(a\,d(1_H))$ is then a group homomorphism, and it is bijective by its formula. This contradicts the central-square property.

## Lean statements

- `OMA.S_mo_420270.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-420270/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-420270/proof.lean).
