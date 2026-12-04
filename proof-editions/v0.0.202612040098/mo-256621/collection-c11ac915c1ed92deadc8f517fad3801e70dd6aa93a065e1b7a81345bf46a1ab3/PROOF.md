# Counterexample to essential self-adjointness of $TT^*$ on $T(\mathbb R)$ for an injective bounded real-linear $T\colon\mathbb R\to\mathbb R^2$ with $T^*T$ the essentially self-adjoint identity on all of $\mathbb R$

## Source and exact scope

Delio Mugnolo's 2016 MathOverflow problem asks whether $TT^*$ on $\widetilde D=T(D)$ is essentially self-adjoint as an operator in $Y$. Here $D$ is a dense linear subspace of a Hilbert space $X$, $T\colon D\to Y$ is linear, $T^*T$ on $D$ is essentially self-adjoint, the semigroup it generates preserves $D$, and $T^*(\widetilde D)\subseteq D$. The problem imposes no density condition on $\widetilde D$ in $Y$. [MathOverflow problem](https://mathoverflow.net/questions/256621)

The Lean statement comes from the upstream repository at commit `c3d1ffe3b0b85c0ca273a404042f69853f67f044` (statement credited to @marcusbuffett). It uses the real line and the Euclidean plane with their usual inner products. For a partially defined operator, essential self-adjointness means that the operator is closable and its graph closure is self-adjoint in the ambient Hilbert space. In Lean, the domain of the partial adjoint consists of the vectors $y$ for which $x\mapsto\langle y,Ax\rangle$ is continuous on the domain of $A$ with its inherited norm. Self-adjointness requires equality with that adjoint, including equality of domains.

The example embeds the real line in the Euclidean plane by an injective bounded real-linear map. Applying the map and then its adjoint returns every point of the line unchanged, giving an essentially self-adjoint operator on the whole line. Composing in the reverse order and using the image of the line as the domain gives an operator that fails to be essentially self-adjoint in the plane. The example satisfies the problem's semigroup and domain assumptions with $D=X=\mathbb R$, so it refutes the implication as posed.

**Counterexample.** There exists an injective bounded real-linear map $T\colon\mathbb R\to\mathbb R^2$ with $T^*T=I_{\mathbb R}$. For this map, $T^*T$ with domain $\mathbb R$ is essentially self-adjoint in $\mathbb R$, and $TT^*$ with domain $T(\mathbb R)$ fails to be essentially self-adjoint in $\mathbb R^2$.

## Proof

Two facts about partially defined operators give the closure and domain comparisons used below. First, the graph of a linear operator on a linear subspace of a finite-dimensional normed space $E$ is a linear subspace of $E\times E$. It is finite-dimensional and hence closed, by the closedness theorem for finite-dimensional subspaces of normed spaces. The operator is therefore closable, and its graph closure is the operator itself, since a graph determines both the domain and the values.

Second, if $B$ is a bounded linear operator on a real Hilbert space $E$ and $A$ is its restriction to a subspace $M$, then every $y\in E$ belongs to the domain of $A^*$ under the stated convention. Indeed, the inclusion $M\hookrightarrow E$, the map $B$, and the functional $z\mapsto\langle y,z\rangle$ are continuous. Their composition is the functional defining membership in the adjoint domain. In particular, if $A$ is self-adjoint, its domain must be all of $E$.

Take $T(x)=(x,0)$. This map is linear and bounded since $\|T(x)\|=|x|$. For each $x\in\mathbb R$, the adjoint identity for bounded linear maps gives
$$
(T^*T)x
=\langle 1,(T^*T)x\rangle_{\mathbb R}
=\langle T(1),T(x)\rangle_{\mathbb R^2}
=x.
$$
Thus $T^*T=I_{\mathbb R}$. Since $T^*$ is a left inverse, $T$ is injective.

The identity with domain all of $\mathbb R$ is its own graph closure by the first fact. Its adjoint also has full domain by the second fact. The domain of the identity is dense, so the adjoint value at a given $y$ is uniquely determined by the adjoint pairing against all domain vectors. For the identity, $y$ itself satisfies the pairing, since $\langle y,I_{\mathbb R}x\rangle=\langle y,x\rangle$ for every $x$. Hence the identity is self-adjoint and therefore essentially self-adjoint.

Now let $A$ be $TT^*$ restricted to $M=T(\mathbb R)$. The product $TT^*$ is bounded on $\mathbb R^2$, so the second fact gives $\operatorname{dom}(A^*)=\mathbb R^2$. The first fact shows that $A$ is already closed. If $A$ were essentially self-adjoint, it would equal its adjoint, forcing $M=\mathbb R^2$. But $(0,1)$ does not belong to $M$, since membership would give some $x\in\mathbb R$ with $(x,0)=(0,1)$ and hence $0=1$ in the second coordinate. This proves the claimed failure of essential self-adjointness. The range is the closed horizontal axis, so it is nondense in the plane, as the problem permits.

To check the source's additional assumptions, take $D=\mathbb R$, which is dense in $X=\mathbb R$. Since $T^*T=I_{\mathbb R}$, its semigroup consists of the scalar operators $e^{-t}I_{\mathbb R}$ for $t\ge 0$, as follows by exponentiating the identity. Each preserves $D$. Also $T^*(T(D))=D$, because $T^*T$ acts as the identity on $D$. The failing operator has exactly the source's prescribed domain $\widetilde D=T(D)$ and ambient space $Y=\mathbb R^2$.

## Lean statements

- `OMA.S_mo_256621.Target` is the Euclidean plane, represented by the real product with its $L^2$ norm. `OMA.S_mo_256621.EssentiallySelfAdjoint` requires closability and self-adjointness of the graph closure.
- `OMA.S_mo_256621.main` states the existence of the injective map with the identity product and the two asserted essential self-adjointness properties.
- `OMA.Mo256621.closed_graph_closure` proves that every partially defined linear operator on a finite-dimensional real normed space is closable and equals its graph closure.
- `OMA.Mo256621.adjoint_domain_of_restriction` proves that the adjoint of the restriction of a bounded linear operator on a real Hilbert space has full domain.
- `OMA.Mo256621.identity_essentiallySelfAdjoint` proves that the full-domain identity on the real line is essentially self-adjoint.
- `OMA.solution` proves the type of `OMA.S_mo_256621.main` using the map $x\mapsto(x,0)$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
