# A quasi-isomorphism with nonacyclic relative Kähler differentials

A quasi-isomorphism of simplicial commutative rings can have a nonacyclic degreewise complex of relative Kähler differentials. The example uses square-zero extensions over $\mathbb Z$ and gives a nonzero normalized degree-two homology class. The official LeftToSolve checker verified the counterexample in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/391970)

## Two square-zero simplicial rings

In degree $n$, let $V_n$ be the group of integer labels on the vertices $0,\ldots,n$ and let $E_n$ be the group of labels on ordered pairs of vertices, with the diagonal labels zero. For any simplex map, pull back the labels. The natural difference map $V_n\to E_n$ takes $v$ to $(v_j-v_i)_{ij}$. Use it to define the ring map $A_n=\mathbb Z\oplus V_n\to B_n=\mathbb Z\oplus E_n$, making the label summands square-zero ideals. These maps form a map of simplicial rings.

Both simplicial label groups contract to zero. Insert a new initial vertex with label zero, shifting the other indices by one. For edge labels set every label incident to the new vertex to zero. Deleting the new vertex gives the identity, and deleting or repeating any other vertex commutes with insertion after shifting its index. The resulting extra degeneracies contract the augmented additive complexes onto their constant $\mathbb Z$ summands. The comparison is the identity there, so it is a quasi-isomorphism on the underlying normalized complexes.

## A triangle detects a nonzero class

Give $\mathbb Z$ the $B_2$-module structure from the scalar augmentation. Define an additive map on $B_2$ by ignoring the scalar and sending an edge label $e$ to $e_{01}+e_{12}-e_{02}$. The square-zero multiplication makes it a derivation into this module, and the sum telescopes on a vertex difference. Hence it is an $A_2$-derivation and induces a functional on $\Omega^1_{B_2/A_2}$. The alternating sum of its four face pullbacks in degree three is zero, because each edge occurs twice with opposite signs in the alternating boundary of a tetrahedron. Since the relative differentials are generated over $B_3$ by the universal derivations of elements of $B_3$, this proves the functional vanishes on normalized boundaries.

Now in degree two take the edge label with value $1$ on $(1,2)$, value $-1$ on $(2,1)$, and zero elsewhere. Its faces deleting vertex $1$ or $2$ vanish. Its face deleting vertex $0$ is a vertex difference on the remaining two vertices. Thus every face of its universal differential vanishes in the relative module. The differential therefore defines a normalized cycle. Its triangle value is $1$, so it is not a boundary. This proves nonacyclicity.
