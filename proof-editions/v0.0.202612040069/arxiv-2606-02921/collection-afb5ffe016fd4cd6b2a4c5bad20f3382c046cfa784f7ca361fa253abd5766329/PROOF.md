# A subspace of a finite-dimensional complex symplectic space is coisotropic if and only if it contains a Lagrangian subspace

## Source and exact scope

The source problem in Suhas Vadan Gondi, Sarah Kumar, and Abhik Pal’s *Syzygies of Isotropic Kalman Varieties* conjectures the existence of a long exact sequence relating structure sheaves. The varieties are defined using symplectic morphisms that preserve a coisotropic subspace of a prescribed dimension inside $W^\perp$, where $W$ is the fixed isotropic subspace in the source. [Source problem](https://arxiv.org/abs/2606.02921)

The Lean declaration gives the statement from LeftToSolve's open-math-agents repository (commit ef7173b4423fb9883988745e598c41ca84451c7a). Its header cites Remark 4.2.6 of the paper for the equivalence below.

For a subspace $T$, write $T^\perp=\{x\in V:B(t,x)=0\text{ for every }t\in T\}$. A subspace is isotropic if $T\subseteq T^\perp$, coisotropic if $T^\perp\subseteq T$, and Lagrangian if $T=T^\perp$. In a finite-dimensional complex symplectic space, a subspace contains all the vectors orthogonal to it exactly when it contains a Lagrangian subspace. This supporting result concerns containment for an arbitrary subspace, without any condition involving a morphism or a prescribed dimension.

**Theorem.** Let $V$ be any finite-dimensional complex vector space and let $B\colon V\times V\to\mathbb C$ be an alternating, nondegenerate bilinear form. For every subspace $K\subseteq V$,
$$
K^\perp\subseteq K
\quad\Longleftrightarrow\quad
\text{there exists a subspace }S\subseteq K\text{ with }S=S^\perp.
$$

## Proof

Alternation means $B(x,x)=0$ for every $x\in V$. Applying it to a sum gives $B(u,v)=-B(v,u)$, so orthogonality is symmetric. We use two properties of orthogonal complements. If $U\subseteq T$, then $T^\perp\subseteq U^\perp$, since every vector orthogonal to all of $T$ is orthogonal to all of $U$. Also, $(T^\perp)^\perp=T$. Indeed, nondegeneracy and finite dimensionality give an isomorphism $V\to V^*$, $x\mapsto B(-,x)$. Under this isomorphism $T^\perp$ corresponds to the annihilator of $T$, which has dimension $\dim V-\dim T$ by extending a basis of $T$ to a basis of $V$. Applying the dimension formula twice shows that $(T^\perp)^\perp$ has dimension $\dim T$. Symmetry of orthogonality gives $T\subseteq(T^\perp)^\perp$, so equality follows.

Suppose $K^\perp\subseteq K$. Reversing this inclusion under orthogonal complementation gives $K^\perp\subseteq(K^\perp)^\perp$. Thus $K^\perp$ is isotropic. Choose an inclusion-maximal isotropic subspace $S$ containing $K^\perp$. Such a choice exists because the family is nonempty and the dimension strictly increases under proper inclusion of subspaces, with all dimensions bounded by $\dim V$.

If there were an $x\in S^\perp$ outside $S$, the subspace $S+\mathbb Cx$ would still be isotropic. Its elements have the form $a+rx$ with $a\in S$ and $r\in\mathbb C$. For $a,c\in S$ and $r,s\in\mathbb C$, bilinearity gives
$$
B(c+sx,a+rx)=B(c,a)+rB(c,x)+sB(x,a)+srB(x,x)=0.
$$
The first term vanishes by isotropy of $S$. The second vanishes because $x\in S^\perp$, the third by that same membership and symmetry of orthogonality, and the last by alternation. The larger subspace contains $K^\perp$ and properly contains $S$ because it contains $x$. This contradicts maximality. Hence $S^\perp\subseteq S$, and isotropy gives $S=S^\perp$. Finally, reversing $K^\perp\subseteq S$ and using double complementation gives $S^\perp\subseteq(K^\perp)^\perp=K$. Combining this with isotropy gives $S\subseteq S^\perp\subseteq K$.

Conversely, suppose $S\subseteq K$ and $S=S^\perp$. Reversing the inclusion yields $K^\perp\subseteq S^\perp=S\subseteq K$. Thus $K$ is coisotropic.

## Lean statements

- `OMA.S_arxiv_2606_02921.main` states the equivalence for every subspace of a finite-dimensional complex vector space with an alternating, nondegenerate bilinear form. [Lean statement](statement.lean)
- `OMA.S_arxiv_2606_02921.isotropic_sup_span_singleton` proves that adjoining the span of a vector in an isotropic subspace’s orthogonal complement preserves isotropy for an alternating complex bilinear form.
- `OMA.solution` proves the type of `OMA.S_arxiv_2606_02921.main`. It uses `wellFounded_gt` to choose a maximal candidate under inclusion and Mathlib’s `LinearMap.BilinForm.orthogonal_le` and `LinearMap.BilinForm.orthogonal_orthogonal` for inclusion reversal and double complementation. [Lean proof](proof.lean)
