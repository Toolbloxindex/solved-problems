# The Graffiti.pc matching bound for 2-domination in connected graphs

## Source and exact scope

Graffiti.pc generated this conjecture, announced in January 2010 in Ermelinda DeLaViña’s *Written on the Wall II*. [Statement 392b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)

**Theorem.** For every finite simple connected graph $G=(V,E)$ on more than two vertices, let $A_\delta$ be the set of all vertices of minimum degree, and $A_2$ the set of vertices of degree exactly two. Write $X=\{v:|N(v)\cap A_2|=1\}$. Then

$$
\gamma_2(G)\leq \mu(G[V\setminus A_\delta])+|A_\delta|+|X|.
$$

Here $\gamma_2$ is the minimum size of a set $D$ such that every vertex outside $D$ has at least two neighbors in $D$. The matching number $\mu$ is the maximum number of pairwise vertex-disjoint edges. The catalogue defines the invariants in entries 2, 46, 66, 90 and 100. [Definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

## Proof

Put $P=A_\delta\cup X$. We first color the vertices with two colors so that each vertex outside $P$ has at least two neighbors that belong to $P$ or have the opposite color. This local condition is enough because a vertex cover of the edges between different colors contains every such neighbor outside $P$ whenever the vertex itself is omitted.

Consider the set $I$ of vertices outside $P$ that have degree two and *both* neighbors of degree two. It admits a proper two-coloring. Indeed, each nonempty subset $S\subseteq I$ omits a minimum-degree vertex. Connectedness gives an edge from a vertex of $S$ to the outside of $S$. Its endpoint in $S$ has at most one neighbor in $S$. Delete that endpoint, color the rest inductively, and extend the coloring to the endpoint.

Keep this coloring on $I$. Color every other degree-two vertex white, and every vertex of degree different from two that has a degree-two neighbor black. Among extensions of these fixed colors, choose one maximizing the number of edges with different-colored endpoints. Flipping a free vertex shows that at least half its neighbors have the opposite color. We now check the local condition for a vertex $v\notin P$.

- If $v$ has degree two and has no degree-two neighbor, it is white and both its neighbors are black.
- If $v$ has degree two and has a degree-two neighbor, it has two such neighbors because $v\notin X$. Each neighbor outside $P$ sees $v$, hence likewise has two degree-two neighbors. These endpoints are all in $I$, where adjacent vertices have opposite colors.
- If $v$ has degree different from two and sees a degree-two vertex, it is black and has at least two degree-two neighbors. Any such neighbor outside $P$ has no degree-two neighbors. It sees $v$, so it cannot see two degree-two vertices, and membership outside $X$ excludes exactly one. It is therefore white.
- Otherwise $v$ is free. A connected graph of this order has no isolated vertex, and a vertex of degree one would have minimum degree. Thus $v$ has degree at least three. The maximum-cut condition gives at least two opposite-colored neighbors.

Let $B$ have vertex set $V\setminus P$ and just the edges with opposite-colored endpoints. It is bipartite. Choose a smallest vertex cover $C$ of $B$. By König's theorem there is a matching in $B$ of size $|C|$. For completeness, for any monochromatic subset $S$ of $C$, exchanging $S$ for its neighbors outside $C$ preserves the cover. Minimality therefore gives at least $|S|$ such neighbors. Hall's theorem matches the cover vertices of each color to distinct outside neighbors. The two matchings use disjoint vertices, since their sources are in $C$, their targets are outside $C$, and the two target colors differ.

For $v\notin C\cup P$, each of its two neighbors supplied by the local condition is in $P$ or joined to $v$ by an edge of $B$. In the second case the neighbor belongs to $C$. Thus $C\cup P$ is 2-dominating. Its size is at most $|C|+|A_\delta|+|X|$, and the matching in $B$ is also a matching in $G[V\setminus A_\delta]$. This proves the inequality even when $A_\delta$ and $X$ overlap.

### Examples attaining the bound

Subdivide every edge of $K_t$ once and attach a leaf to one original vertex, where $t\ge4$. The leaf is the only minimum-degree vertex and $X$ is empty. The $t$ original vertices cover all edges after the leaf is deleted. Match each original vertex to the subdivision vertex on its outgoing edge of a directed Hamilton cycle in $K_t$. Thus the matching number after deleting the leaf is $t$.

Taking the leaf and the $t$ original vertices gives a 2-dominating set. Conversely, the leaf is compulsory. If a 2-dominating set omits $j$ original vertices, it must contain the $j$ distinct subdivision vertices on their outgoing cycle edges. It therefore has size at least $t+1$.

Now attach a disjoint $K_5$ to an original vertex by a single bridge. The minimum-degree set and $X$ are unchanged. The nonleaf graph has matching number $t+2$. At most $t$ matching edges are incident with original vertices, and at most two other matching edges lie in the clique. The cycle matching and two edges of the clique attain the bound. A 2-dominating set still needs the leaf and at least $t$ original or subdivision vertices. It also needs at least two clique vertices, since only one clique vertex has a neighbor outside. The leaf, the original vertices and two clique vertices attain the bound $t+3$.

## Lean statements

- `Graffiti392.Graph.conjecture392b` proves the bound for connected graphs on at least three vertices. [Checked declaration](https://github.com/Toolbloxindex/solved-problems/blob/v1.2.0/results/graffiti-pc-392b-two-domination/Conjecture392b.lean) · [Verification manifest](https://github.com/Toolbloxindex/solved-problems/blob/v1.2.0/results/graffiti-pc-392b-two-domination/LeanVerification.json)
