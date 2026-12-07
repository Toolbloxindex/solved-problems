### Cancelling the block palettes

Trim the lists to size $\min\{9,d_G(v)\}$, and write $\phi$ for a proper list coloring of $X$. Each vertex of a component $Q$ of $G-X$ retains at least $d_Q(v)$ colors after deleting the colors of its neighbors in $X$. The degree-choosability theorem colors every non-Gallai component from these lists.

If a Gallai tree $Q$ fails to extend, the residual list at each vertex consists of the disjoint palettes of the blocks incident with that vertex. Its residual list has size exactly $d_Q(v)$, so each neighbor in $X$ deleted a different list color there. Multiply each residual list vector by the corresponding weight and sum over $Q$. Each block palette cancels because the weights on its block sum to zero. With $\mathbf e_c$ the basis vector for color $c$, the necessary equation is

$$\sum_{v\in V(Q)}a_v\sum_{c\in L(v)}\mathbf e_c
=\sum_{w\in N_X(Q)}b_w\mathbf e_{\phi(w)}.$$

Give distinct colors to the three vertices with nonzero $b_w$. The right side then has precisely those three colors in its support. Non-extension can occur only when that support equals the support of the fixed left side. If the left side has three colors, make them the forbidden palette for that triangle. Otherwise use the empty palette, since the identity has no solution with a proper coloring of the triangle.

### Coloring the marked triangles

Draw a triangle around a three-arm tree extending from the three selected neighbors into $Q$. Its inside is an empty face. Different components have disjoint arms, including when their triangles meet in separate sectors at a shared core vertex. The resulting plane multigraph keeps the edges of $G[X]$ and has one marked face per constrained component.

The paper proves that any such plane multigraph can be colored from nine-element lists while giving each marked triangle a color outside its assigned palette. In a simple triangulated disk, fix distinct compatible colors on one outer edge and retain at least seven choices on the other boundary vertices. Each uncolored boundary list meets its outgoing edge palette in at most two colors. A chord divides the problem into two smaller disks. For a chordless boundary, reserve two compatible colors on the first uncolored vertex, with one outside the palette of its outgoing edge. Deleting the vertex and reserving these colors at its newly exposed neighbors transfers a triangle constraint to an edge only when the palette contains a reserved color. Removing the two colors leaves the required seven choices on the new boundary and removes at least one member of each transferred palette from those lists. The outgoing edge permits at least one of the two reserved colors when the smaller disk has been colored. The paper gives the base case and treats parallel edges and the augmentation to a triangulated disk.

Use this coloring on $X$. Each Gallai tree extends because the necessary equation for failure does not hold. Each non-Gallai component extends by degree-choosability. The components can be colored independently. For the corollary, give each degree-three singleton weight one. Its three neighbors each have sum one.
