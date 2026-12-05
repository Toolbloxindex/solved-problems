# No 31-vertex geodetic block of diameter exactly three and minimum degree at least three

**Theorem.** There is no finite simple 2-connected graph on 31 vertices with a unique shortest path between each vertex pair, diameter exactly three, and minimum degree at least three.

## Source and scope

Together with the published censuses through order 30, this makes 32 the lower bound for an example in Etgar and Linial’s Problem 1. Existence at orders 32 and above remains open in the literature checked.

## Proof

Root a hypothetical graph at a vertex of minimum degree. By Parthasarathy and Srinivasan's self-centeredness theorem, this vertex has eccentricity three. Its open neighborhood and that of a vertex at distance three are disjoint and exclude both endpoints. Since every vertex has degree at least the root degree, the root degree is between 3 and 14. The unique shortest paths to the root form a tree of height three. Each nonroot vertex has one preceding-layer neighbor, so every edge outside the tree joins two vertices in the same layer.

The preorder program generates multisets of rooted child shapes. The star-partition program partitions root branch sizes and enumerates star multisets in each branch. Each exhausts the eligible tree shapes up to rooted isomorphism and branches on same-layer edges. Both apply degree and shortest-path constraints. Stober and Weiß's Proposition 6 also requires a tree leaf to have a neighbor other than its parent and siblings. Two nonadjacent sibling neighbors of the leaf would have two common neighbors, the leaf and its parent. If the leaf had only its parent and siblings as neighbors, its closed neighborhood would therefore be a clique, contradicting the proposition's requirement of a neighbor outside that clique.

Both programs separately implement the following symmetry rule. When an undecided edge joins a vertex to a sibling leaf, consider the other undecided edges from that vertex to sibling leaves whose required and allowed adjacencies agree with the first leaf outside each compared pair. Swapping the two leaves preserves the rooted tree and the partial assignment. Every feasible completion with at least one of these edges can be relabeled to use the first edge. The two branches require the first edge or forbid all the edges in this set.

Each search covered 64 residues and 11,084,994 rooted tree shapes. The preorder program visited 611,472,910 nodes and checked complete assignments with breadth-first search and vertex deletion. The star-partition program visited 946,497,692 nodes and used Floyd–Warshall distances and unique predecessor checks. It enforced eccentricity three at every vertex, which excludes cut vertices. Both found zero graphs. The included sources detail the filters, archive coverage check and deterministic replay.

## Credits and license

OpenAI Codex (GPT-6 family) assisted the implementation, execution, literature checks, exposition and independent red-team review. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
