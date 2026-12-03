# A cofiltered system of path-connected spaces with empty homotopy limit

There is a cofiltered diagram of path-connected spaces whose homotopy limit is empty.

## An inverse system with no compatible points

Let $I$ be the poset of finite subsets of the uncountable set $\mathcal P(\mathbb N)$, ordered by inclusion. Its opposite is cofiltered and has the empty set as terminal object. For $S\in I$, let $A_S$ be the discrete set of injections $S\to\mathbb N$, with restriction maps. A compatible family of injections would give an injection of $\mathcal P(\mathbb N)$ into $\mathbb N$, since each pair of labels occurs in one finite set. Such a family cannot exist. The permutation group $G$ of $\mathbb N$, with the discrete topology, acts transitively on each $A_S$ by postcomposition.

## Replacing the fibers by path-connected spaces

Take a path-connected free $G$-space $D$ with a covering quotient $D\to B=D/G$. One explicit model is the join of two discrete copies of $G$. Give a join point its two nonnegative weights summing to one and its labels on the coordinates whose weights are positive. Translation on both labels is free. On a neighborhood where a specified positive-weight coordinate keeps its discrete label, the distinct translates are disjoint, which gives covering charts. The join is path-connected by the segments between every pair of opposite vertices. The same construction can use the positive cone of pairs of weights with nonzero sum.

Define $E_S=(D\times A_S)/G$ with diagonal action, using the induced restriction maps over $B$. Each map $E_S\to B$ is a covering with fiber $A_S$: over a covering chart for $D$, the choice of a lift into $D$ identifies it with the product of that chart and the discrete set. Also $E_S$ is path-connected. By transitivity on $A_S$ every orbit has a representative in $D\times\{a\}$ for any fixed $a\in A_S$, so it is a continuous image of $D$.

## Coherent paths force a compatible family in a single fiber

A point of the homotopy limit supplies a point of each $E_S$, a path for every arrow relating the points under its map, and coherent homotopies on composable arrows. Use the paths for arrows into the terminal object to transport each chosen point by covering path lifting to the fiber over the base point of the terminal object's chosen point. Because the maps of the diagram are over $B$, the projected coherence triangle for an arrow and the two arrows to the terminal object identifies the two base paths used for that transport, up to endpoint-preserving homotopy. Uniqueness of path and homotopy lifting therefore makes the transported points agree under the restriction map. This produces a strictly compatible family in the fibers over a single point of $B$.

A lift of that base point to $D$ identifies these fibers and their restriction maps with the sets $A_S$ above, giving the impossible injection. Thus even the path and triangle data of a homotopy-limit point cannot exist.

[Source problem on MathOverflow](https://mathoverflow.net/questions/223124)
