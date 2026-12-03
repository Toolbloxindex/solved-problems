# A simplicial quasi-isomorphism with nonzero degree-two homology in its relative differentials

## Source and exact scope

Kenny Lau posed the problem on [MathOverflow in 2021](https://mathoverflow.net/questions/391970). All rings are commutative with unit. Quasi-isomorphism and acyclicity refer to normalized Moore complexes of the underlying simplicial abelian groups. The relative differential diagram in degree $n$ has additive group $\Omega^1_{B_n/A_n}$. Its transition maps are semilinear over the maps of $B$ and commute with the universal derivations under the degreewise identifications.

**Counterexample.** There is a map $A_\bullet\to B_\bullet$ of simplicial commutative rings that induces a quasi-isomorphism on the normalized additive complexes, yet every relative differential diagram as defined above has nonzero homology in degree $2$.

## Proof

Take $R=\mathbb Z$. Let $V_n$ be the group of labels $v_i\in R$ on the vertices $0,\ldots,n$ and $E_n$ the group of directed edge labels $e_{ij}\in R$, with $e_{ii}=0$. A map of simplices induces pullback of labels on both groups. Form $A_n=R\oplus V_n$ and $B_n=R\oplus E_n$, with products $(r,x)(s,y)=(rs,ry+sx)$. In each degree the ring map is the identity on the scalar and sends a vertex label to $(v_j-v_i)_{ij}$. This commutes with pullback, including when two vertices map to the same vertex.

The scalar projections augment the two additive simplicial groups to the constant group $R$. On each group of labels, insert a new initial vertex. Give that vertex label zero, or set every directed edge incident with it to zero in the edge group. Deleting vertex zero recovers the original labels. Deleting vertex $i+1$ after insertion has the same effect as deleting vertex $i$ before insertion. These identities give $dh+hd=1$ on the alternating face complex of each group of labels, with $h$ the insertion map. The alternating face complex and the normalized Moore complex have the same homology by the normalization comparison. Thus each augmentation is a quasi-isomorphism, and the ring map is one by compatibility with the scalar projections.

In degree $2$ define $T(e)=e_{01}+e_{12}-e_{02}$. On $B_2$ apply $T$ to the edge component. This is a relative derivation with coefficients in $R$ via the scalar projection. The product rule follows from the square-zero multiplication, and $T$ vanishes on the image of $A_2$ by telescoping. It induces a map from the degree $2$ relative differentials to $R$. For a label $e$ in degree $3$, summing $T(d_i e)$ with signs $+,-,+,-$ over the four faces gives zero, since each directed edge in the sum occurs twice with opposite signs. The same identity holds for all degree $3$ differentials. Indeed they are sums of ring multiples of universal differentials, and each face preserves the scalar by which a ring multiple acts after applying $T$.

In degree $2$ let $e_{12}=1$, $e_{21}=-1$, and all other entries zero. The universal differential of $(0,e)$ has faces $1$ and $2$ zero because their edge labels all vanish. Its face $0$ also vanishes, since the surviving edge labels are the difference of the two vertex labels $0,1$ and therefore come from $A_1$. Lean checks these three face computations and $T(e)=1$. This gives a cycle in the normalized Moore complex, which uses the intersection of the kernels of the positive faces and the differential given by face zero. If the cycle were a boundary, a degree $3$ element in all the positive face kernels would have face zero equal to the cycle. The alternating face identity would force the value of $T$ on it to be zero. All computations use only the degreewise identifications and their two transition-map properties, so they apply to every eligible diagram.

## Lean statements

The universal implication is [`OMA.S_mo_391970.main`](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-391970/statement.lean). The ring comparison and the homology obstruction are `OMA.Mo391970.comparison_quasiIso` and `OMA.Mo391970.differential_nonacyclic`, assembled as the checked [`OMA.disproof`](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-391970/proof.lean).
