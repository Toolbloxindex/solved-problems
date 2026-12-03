# Mapping out of one cosimplicial scheme gives the homotopy type of every positive-dimensional sphere

## Source and exact scope

[Kiran's MathOverflow problem (2021)](https://mathoverflow.net/questions/393635) asks for a scheme-theoretic analogue of realizing spheres by mapping out of topological simplices. The category is the ordinary category of schemes. For a cosimplicial scheme $D^\bullet$ and a target scheme $S$, the simplicial set in degree $m$ is $\operatorname{Hom}(D^m,S)$, with operators given by precomposition. Realization is ordinary geometric realization.

**Theorem.** There exist a cosimplicial scheme $D^\bullet$ and schemes $S_n$ for every integer $n\ge1$ such that
$$
\big|\operatorname{Hom}(D^\bullet,S_n)\big|\simeq S^n
$$
by a homotopy equivalence. The sphere on the right is the Euclidean unit sphere in $\mathbb R^{n+1}$.

## Proof

### A simplicial set of polynomial tuples

Write $[m]=\{0,\ldots,m\}$ and
$$
A_m=\mathbb Z[t_i:i\in[m]]/(\textstyle\sum_i t_i-1).
$$
Eliminating $t_0$ identifies $A_m$ with a polynomial ring over $\mathbb Z$, in particular a domain. For an order-preserving $f:[m]\to[k]$, the homomorphism $A_k\to A_m$ sends $t_j$ to $\sum_{f(i)=j}t_i$. This preserves the sum-one relation, is the identity for the identity map, and respects composition because summing along two consecutive fibers is the same as summing along the composite fiber. Thus $D^m=\operatorname{Spec}A_m$ is cosimplicial.

For $r=n+1$ take $S_n=\operatorname{Spec}(A_r/(\prod_j t_j))$. A scheme map from $D^m$ to $S_n$ corresponds to a tuple $p=(p_j)_{j\in[r]}$ in $A_m$ with $\sum_jp_j=1$ and $\prod_jp_j=0$. Since $A_m$ is a domain, the product condition says some $p_j=0$. The ring map and the tuple determine each other by the generators and relations, and the simplicial operators act by the substitutions just described. Write $Y$ for this simplicial set.

### Maps to and from the real boundary

For each integer vector of sum one, fix a choice of one nonzero coordinate. At vertex $i$ of the standard $m$-simplex, evaluate $p$ by setting $t_i=1$ and all other $t$'s zero, and let $\lambda_p(i)$ be the chosen coordinate of the resulting vector. Substitution along $f:[m]\to[k]$ followed by evaluation at $i$ is evaluation at $f(i)$, so $\lambda_{f^*p}=\lambda_p\circ f$. Moreover, if $p_j=0$ identically, then $j$ is never a label. Thus $a\mapsto(\lambda_p)_*a$, which adds the barycentric weights $a_i$ of vertices with the same label, maps the $p$-cell into the real boundary $\partial\Delta^r$. The label identity makes these maps compatible with the realization identifications
$$
[f^*p,a]=[p,f_*a].
$$
They give a continuous map $F:|Y|\to\partial\Delta^r$.

For a nonempty proper face given by a vertex set $J\subsetneq[r]$, use its increasing enumeration to obtain a simplex of $Y$ sending barycentric coordinates identically to the coordinates in $J$ and setting the others to zero. This defines a map from the real face into $|Y|$. These maps agree on overlaps: on a smaller face, using its inclusion into the larger face gives the same tuple by substitution and the same point by the realization identifications. Since the real boundary is the union of finitely many closed faces, the maps glue to a continuous $G:\partial\Delta^r\to|Y|$. For each of these tuples the label at a vertex is that vertex's image in $[r]$, since only one evaluated coordinate is nonzero. Hence $F G$ is the identity.

### The two cell homotopies

For any tuple $p$ in degree $m$, its straightened tuple has coordinate $j$ equal to $\sum_{\lambda_p(i)=j}t_i$. It is a simplex of $Y$ with the same missing coordinate as $p$, and is natural under pullback by the label identity. Write the induced map of realizations as $H$.

To homotope the identity to $H$, use the simplex whose vertices consist of two ordered copies of $[m]$, with barycentric variables $u_i,v_i$ and $U=\sum_i u_i$. In its ring use the tuple
$$
q_j=U\,p_j((u_i+v_i)_i)+\sum_{\lambda_p(i)=j}v_i.
$$
It is well-defined by the sum-one relation and has coordinate sum $U+\sum_i v_i=1$. Any coordinate missing from $p$ still vanishes. The two inclusions recover $p$ and its straightening respectively. For a point $a$ of the $p$-cell take the path represented by this joined tuple at barycentric point $((1-s)a,sa)$, $0\le s\le1$. This path depends continuously on $(a,s)$. Under an order-preserving map, the map on the joined vertices applies it to both copies, so fiber sums preserve $U$ and commute with both the folded variables $u_i+v_i$ and the label sums. The paths thus agree with the realization identifications and give the homotopy on $|Y|$.

For the next homotopy, let $J=\lambda_p([m])$, a nonempty proper face. Take the join of the $m$-simplex with the face on $J$. Its tuple is the linear tuple for the vertex map which is $\lambda_p$ on the first part and the inclusion of $J$ on the second. Its image lies in $J$. At parameter $s$, use left barycentric weights $(1-s)a$ and right barycentric weights $s(\lambda_p)_*a$, the latter read in the ordered face. The endpoints are $H([p,a])$ and $GF([p,a])$. Under pullback, the new label set is contained in $J$, so the inclusion of that smaller ordered face and the original map on the left preserve this prescription. The paths again descend to the realization. In both homotopies, gluing the compatible continuous cell families is valid by the realization's quotient description, or by adjointing into the compact-open path space before gluing. Consequently $GF$ is homotopic to the identity, proving the homotopy equivalence.

### The sphere

Subtract the barycenter of $\Delta^{n+1}$ and drop coordinate zero to identify the resulting sum-zero directions with $\mathbb R^{n+1}$. Map each boundary point to its normalized direction. For a unit direction $v$ in $\mathbb R^{n+1}$, restore coordinate zero as minus the sum of the others. The resulting direction has both a positive and a negative coordinate since it is nonzero and sums to zero. Its ray from the barycenter reaches the boundary exactly at the first positive parameter at which a coordinate becomes zero. This proves bijectivity. The map is continuous, and the boundary is compact and the sphere Hausdorff, so this is a homeomorphism. Composing with the equivalence above proves the theorem, with the same $D^\bullet$ for every $n$.

## Lean statements

`OMA.S_mo_393635.main` states the simultaneous realization theorem. In namespace `OMA.Mo393635`, `schemeIso` identifies the scheme mapping sets with the polynomial tuples, `realBoundaryEquiv` proves the homotopy equivalence of the realizations, and `radialHomeo` identifies the real boundary with the sphere. `OMA.solution` combines these maps. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-393635/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-393635/proof.lean)
