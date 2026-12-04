# The joint kernel of coordinate actions on a finite tensor product of complex vector spaces is the image of the tensor product of the linear endomorphism kernels

## Source and exact scope

Peter Gothen, André Oliveira, and Rodrigo Pereira’s paper *Zero velocity Lagrangians in the Hitchin system* constructs zero velocity Lagrangians in Higgs bundle moduli spaces, gives a formula for their intersection count with a generic Hitchin fiber, and proposes a vector bundle as the mirror hyperholomorphic bundle. [Source problem](https://arxiv.org/abs/2609.38548)

Statement from LeftToSolve's open-math-agents repository (commit a6955ee74b54dd6a5a17c7ee915f3a61a996b845). The Lean statement identifies the joint-kernel identity as Lemma 6.5 of the paper. This formalization establishes that linear algebra identity as a supporting result for the source problem.

All tensor products are algebraic and taken over $\mathbb C$. A coordinate endomorphism acts by the given endomorphism in a single factor and by the identity in all other factors. The map collecting these coordinate endomorphisms takes values in a finite product, which represents the finite direct sum. The empty index set is allowed, with empty tensor product $\mathbb C$ and empty product of vector spaces the zero space.

For any finite family of complex vector spaces, with no restriction on their dimensions, choose one linear endomorphism on each space. The tensors killed by every corresponding coordinate endomorphism are exactly those that come from the tensor product of the individual kernels by the map induced by their inclusions.

**Theorem.** Let $I$ be any finite index set, let $(V_i)_{i\in I}$ be any family of complex vector spaces, and let $A_i:V_i\to V_i$ be a complex-linear endomorphism for every $i\in I$. Put $T=\bigotimes_{i\in I}V_i$ and $K_i=\ker A_i$. For each $i\in I$ let $C_i(A):T\to T$ act by $A_i$ on factor $i$ and by the identity on the other factors. Define $D:T\to\prod_{i\in I}T$ by $D(z)=(C_i(A)z)_{i\in I}$. Let $\iota_i:K_i\hookrightarrow V_i$ be the inclusion and let $J:\bigotimes_{i\in I}K_i\to T$ be the map induced by these inclusions. Then
$$
\ker D=\operatorname{im} J.
$$

## Proof

For a family of linear maps $F_i:U_i\to W_i$, write $\bigotimes_i F_i$ for the induced map of tensor products. It sends a pure tensor $\bigotimes_i u_i$ to $\bigotimes_i F_i(u_i)$. Pure tensors span the tensor product, so this formula determines the map. In particular, tensoring identity maps gives the identity, and composing two maps induced by families gives the map induced by the factorwise compositions. Both facts follow by applying the formula to pure tensors.

### Projections onto the individual kernels

For each $i$, view $A_i$ as a surjection $a_i:V_i\to\operatorname{im} A_i$ by restricting its codomain. Since these are vector spaces over a field, $a_i$ has a linear right inverse $s_i:\operatorname{im} A_i\to V_i$. Indeed, each member of a basis of $\operatorname{im} A_i$ has a preimage by surjectivity, and the chosen preimages extend linearly to a right inverse. The inclusion of $\operatorname{im} A_i$ into $V_i$ is injective and has a linear left inverse $r_i:V_i\to\operatorname{im} A_i$. Extend a basis of the image to a basis of $V_i$ and send the added basis vectors to zero. These splitting facts apply in arbitrary dimension.

Set $B_i=s_i r_i$. For $v\in V_i$, the vector $A_i v$ belongs to the image, so $r_i(A_i v)=a_i(v)$ as an element of that image. Applying $a_i$ to $s_i(a_i(v))$ gives $a_i(v)$. Viewing the equality in $V_i$ yields $A_iB_iA_i v=A_i v$. Thus the linear map $P_i=\operatorname{id}_{V_i}-B_iA_i$ satisfies
$$
A_i P_i v=A_i v-A_i B_i A_i v=0.
$$
It fixes every vector in $K_i$, since $A_i$ vanishes there. Let $Q_i:V_i\to K_i$ be $P_i$ with its codomain restricted to $K_i$, so $\iota_i Q_i=P_i$.

### From the joint kernel to the image

Let $z\in\ker D$. The product map is zero on $z$ precisely when $C_i(A)z=0$ for every $i$. Use the same notation $C_i(B)$ and $C_i(P)$ for the coordinate maps formed from $B$ and $P$. On a pure tensor, $C_i(P)$ replaces its $i$th factor $v_i$ by $v_i-B_iA_i v_i$. Multilinearity in that factor makes the result the original tensor minus the tensor with $i$th factor $B_iA_i v_i$. This latter tensor is obtained by applying $C_i(A)$ and then $C_i(B)$. Since pure tensors span $T$, this gives
$$
C_i(P)=\operatorname{id}_T-C_i(B)C_i(A).
$$
Hence $C_i(P)z=z$ for every $i$.

For a subset $S\subseteq I$, let $M_S$ be the tensor product map using $P_j$ for $j\in S$ and the identity elsewhere. Then $M_\varnothing$ is the identity. If $i\notin S$, the factorwise composition rule gives $M_{S\cup\{i\}}=M_S C_i(P)$, since $M_S$ uses the identity at $i$ and $C_i(P)$ uses the identity at every other index. If $M_Sz=z$, then $M_{S\cup\{i\}}z=M_Sz=z$. Induction over the finite index set gives $(\bigotimes_i P_i)z=M_I z=z$.

Now take $w=(\bigotimes_i Q_i)z\in\bigotimes_i K_i$. By the composition rule and $\iota_i Q_i=P_i$,
$$
Jw=\left(\bigotimes_i(\iota_i Q_i)\right)z
   =\left(\bigotimes_iP_i\right)z=z.
$$
Thus $z\in\operatorname{im} J$.

### From the image to the joint kernel

For any $i\in I$, applying $C_i(A)J$ to a pure tensor of vectors $k_j\in K_j$ gives a tensor whose $i$th factor is $A_i\iota_i(k_i)=0$. This tensor is zero by multilinearity, so $C_i(A)J$ is the zero map by spanning. Therefore, for any $w\in\bigotimes_i K_i$, every component of $D(Jw)$ vanishes. This proves $\operatorname{im} J\subseteq\ker D$ and completes the equality. For $I=\varnothing$, the induction uses only its base case, $J$ is the identity on $\mathbb C$, and $D$ has zero target.

## Lean statements

- `OMA.S_arxiv_2609_38548.coordinate` defines the map that acts in one tensor factor. `OMA.S_arxiv_2609_38548.main` states the kernel–range equality for a finite index type and a family of complex-linear endomorphisms. [Lean statement](statement.lean)
- `OMA.HitchinKernel.exists_innerInverse` proves that every complex-linear endomorphism $a$ admits a complex-linear map $b$ with $aba=a$. `OMA.HitchinKernel.coordinate_tprod` gives the single-factor action on pure tensors, and `OMA.HitchinKernel.coordinate_projection` gives the identity for $C_i(P)$ when $P_i=\operatorname{id}_{V_i}-B_iA_i$.
- `OMA.HitchinKernel.map_fixed_of_coordinate_fixed` shows that for finitely many factors, a tensor fixed by every single-factor map is fixed by the map applying all of them. `OMA.HitchinKernel.coordinate_comp_inclusion` shows that each coordinate endomorphism annihilates the image of the tensor product of the kernel inclusions.
- `OMA.solution` proves the type of `OMA.S_arxiv_2609_38548.main` by establishing both subspace inclusions. [Lean proof](proof.lean)
