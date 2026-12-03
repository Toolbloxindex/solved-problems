# A smooth separated scheme with the same global functions

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/363621) (2020).

**Theorem.** For every smooth scheme $X$ over a field $k$, there is a smooth separated scheme $Y$ over $k$ whose ring of global functions is isomorphic to that of $X$ as a $k$-algebra.

## Proof

Smooth schemes over a field are locally Noetherian and regular. Since their local rings are domains, their irreducible components are disjoint open integral schemes. Constructing the desired model for each component and taking the coproduct suffices, as its global function ring is the product of those of the components. Assume $X$ integral with function field $K$.

Choose one nonempty affine chart with ring $A$ and enumerate the distinct coordinate subrings $B_i\subseteq K$ of nonempty affine charts. For each $B_i$, choose a nonempty principal open of $\operatorname{Spec}A$ inside the intersection, then a smaller principal open of $\operatorname{Spec}B_i$ inside that one. The second open is principal in the first principal open, hence principal in $\operatorname{Spec}A$ by clearing a power of its defining denominator. Thus $A[1/h_i]=B_i[1/g_i]$ inside $K$ for some nonzero $h_i\in A$ and $g_i\in B_i$. The global ring is $A\cap\bigcap_i B_i$. The coordinate rings are finitely generated over $k$ and $K$ is a finitely generated field extension. Hence there are at most $\max(|k|,\aleph_0)$ distinct rings to index, and we can assign them distinct pairs $(a_i,n_i)\in k\times\mathbb N$.

### Making a separated affine atlas

Work in $K(t,y)$ with $t,y$ independent. Take three auxiliary chart rings

$$
A[t,t^{-1},y],\qquad A[t,y,y^{-1}],\qquad A[t^{-1},y^{-1}],
$$

and for each $i$ take $B_i[t/g_i,v_i,v_i^{-1}]$, where $v_i=(y-a_i t)/t^{n_i+2}$. These rings are polynomial or Laurent-polynomial extensions of the original smooth affine rings, so they are smooth. Glue the second and third charts to the first over $D(y)$ in the first. In the second chart this is $D(t)$, and in the third it is $D(t^{-1}y^{-1})$. Glue the $i$th marked chart over $D(h_i(y-a_i t))$ in the first, which equals $D(t)$ in the marked chart. The equalities follow from $A[1/h_i]=B_i[1/g_i]$ and $y=a_i t+t^{n_i+2}v_i$.

Use the intersections of the indicated opens in the first chart for all other pairwise overlaps. This gives consistent gluing. To see separatedness, on each pair the two chart rings together generate the overlap ring inside $K(t,y)$. For two marked charts they already contain $t,y$ and their marker units. If their $a_i$ differ, the two expressions for $y/t$ give $t^{-1}=(t^{n_j}v_j-t^{n_i}v_i)/(a_i-a_j)$. If $a_i=a_j$ and $n_i<n_j$, they give $v_i=t^{n_j-n_i}v_j$ and $t^{-1}=t^{n_j-n_i-1}v_jv_i^{-1}$. With a marked chart and the second auxiliary chart, $y^{-1}(a_i+t^{n_i+1}v_i)=t^{-1}$. With the third auxiliary chart $t^{-1}$ is already present. The pairs involving only auxiliary charts give the same conclusion directly from their generators. With $t,t^{-1},y$ recovered, the marker units and $t/g_i$ recover the relevant inverted elements of the overlap, since $(t/g_i)t^{-1}=g_i^{-1}$ and $B_i[1/g_i]=A[1/h_i]$. Surjectivity from each tensor product of affine chart rings to its overlap ring is the affine criterion for the diagonal to be closed. This proves separatedness.

### Recovering the functions

All charts have the same generic function field, so the global functions on the glued scheme are the intersection of their coordinate rings there. The three auxiliary charts intersect in $A$: the possible exponent pairs of the Laurent monomials common to all three reduce to $(0,0)$. For each marked chart, its intersection with $K$ is $B_i$, by algebraic independence over $K$ of $t/g_i,v_i$. Thus the full intersection is $A\cap\bigcap_i B_i$, which is precisely the original global ring, with the same scalar map from $k$.

## Lean statements

- `OMA.S_mo_363621.main` states the separated smooth realization of the global $k$-algebra. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-363621/statement.lean).
- `OMA.solution` constructs separated affine charts and compares their global functions. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-363621/proof.lean).
