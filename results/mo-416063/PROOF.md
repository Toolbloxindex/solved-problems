# Vanishing of self-extensions can fail after restriction to an index-two subgroup

There is a left Noetherian group ring $\mathbb QG$ and a cyclic $\mathbb QG$-module $X$ with $\operatorname{Ext}^i_{\mathbb QG}(X,X)=0$ for every $i\ge1$, but $\operatorname{Ext}^1_{\mathbb QH}(X,X)\ne0$ for an index-two subgroup $H$.

## Proof

Take $G$ to be the infinite dihedral group acting on the integer line by translations and reflection, and let $H$ be the translation subgroup. The ring $\mathbb QH$ is a Laurent polynomial ring and is Noetherian. Since $\mathbb QG$ is free of rank two as a left $\mathbb QH$-module, its left ideals satisfy the ascending chain condition. Take $X=\mathbb Q$ with the trivial action, which is cyclic.

Let $P_0$ and $P_1$ be the rational finite chains on vertices and on oriented edges of the integer line, respectively. Their boundary and augmentation give the exact sequence

$$
0\longrightarrow P_1\longrightarrow P_0\longrightarrow\mathbb Q\longrightarrow0.
$$

The oriented edge from $k$ to $k+1$ has boundary $[k+1]-[k]$. A finite vertex chain with total coefficient zero is a boundary by taking partial sums. A finite edge chain with zero boundary has constant coefficients, hence vanishes. The two modules are projective over $\mathbb QG$. Vertices are a transitive orbit with stabilizer of order two and carry the trivial character of that stabilizer. Unoriented edges are also a transitive orbit with stabilizer of order two, whose nontrivial element reverses orientation. Thus $P_0$ and $P_1$ are induced from the trivial and sign representations of their respective stabilizers. Over $\mathbb Q$ these characters are summands of the regular representation, so induction gives projective modules.

The length-one projective resolution yields vanishing in degrees at least two. Every $G$-equivariant map $P_1\to\mathbb Q$ is zero, since an edge reflection sends a chosen oriented edge to its negative and acts trivially on the target. This proves vanishing in degree one.

After restriction to $H$, there is an $H$-equivariant map $P_1\to\mathbb Q$ sending every increasing unit edge to one. No $H$-equivariant map $P_0\to\mathbb Q$ induces that map: such a map assigns the same value to every vertex and so vanishes on the boundary of each edge. The restricted short exact sequence therefore sends this edge augmentation to a nonzero class of $\operatorname{Ext}^1_{\mathbb QH}(X,X)$.

[Source problem on MathOverflow](https://mathoverflow.net/questions/416063)
