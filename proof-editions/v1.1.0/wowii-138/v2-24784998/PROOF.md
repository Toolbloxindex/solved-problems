# A 19-vertex counterexample to Graffiti.pc Conjecture 138

## Source and exact scope

[Conjecture 138 in Ermelinda DeLaViña’s *Written on the Wall II* (2005)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=80) proposes that a finite simple connected graph $G$ have an induced path on at least $(2+u(G))d$ vertices. Here $u(G)=1$ when $G$ has a unique largest independent set and $u(G)=0$ otherwise. The square $G^2$ joins distinct vertices whose distance in $G$ is at most two. The parameter $d$ is the minimum distance in $G^2$ between two distinct vertices of maximum degree in $G^2$.

**Counterexample.** Take the path on vertices $0,1,\ldots,14$ and attach leaves $15,16$ to $0$ and leaves $17,18$ to $14$. This tree has a unique largest independent set. Its two square-degree maximizers are at square distance six, and its longest induced path has 17 vertices. The conjecture requires at least 18.

## Proof

**Independent sets.** In any largest independent set, an endpoint of the spine must be absent. Replacing such an endpoint by its two leaves would increase the size by one. With both endpoints absent, every leaf must be selected. On the remaining path from $1$ to $13$, at least one unselected vertex separates two successive selected vertices. There can therefore be at most seven selected vertices, and selecting seven uses all six available separators. This forces the alternating choice $1,3,5,7,9,11,13$. Including the four leaves gives the unique largest set, of size eleven.

**Degrees and distances in the square.** The square neighbors of $1$ are $0,2,3,15,16$. Reflection gives degree five at $13$ as well. Each leaf has square degree three, each endpoint of the spine has square degree four, and each other interior spine vertex has the two closest spine vertices on either side as its four square neighbors. Thus only $1$ and $13$ maximize degree. They are twelve edges apart in the tree. Each square edge traverses at most two tree edges, so a square path between them takes at least six steps. The path $1,3,5,7,9,11,13$ attains this bound.

**Longest induced path.** Every simple path in a tree is induced. A simple path contains at most two leaves, since any leaf on it must be an endpoint. There are only fifteen spine vertices, so every path has at most seventeen vertices. The path from $15$ through the entire spine to $17$ attains seventeen. With $u(G)=1$ and $d=6$, the lower bound in the conjecture is $3\cdot6=18$.

EvanDashRust’s independent Lean verification uses the same witness. It checks all independent subsets by recursively including or excluding vertices in increasing order and discarding a branch as soon as the chosen set contains an edge. For each of the nineteen vertices it counts the square neighbors and checks that the two maximizers are $1$ and $13$. Reachability in at most six square edges succeeds between them, while reachability in at most five fails in both directions. The path checker extends each starting vertex by unused neighbors and rules out a simple path with seventeen edges. It also checks the explicit seventeen-vertex path. These finite checks are proved by Lean kernel evaluation.

## Lean statements

- `Graffiti138.Conjecture` states the proposed bound. `Graffiti138.witness` defines the tree above. [Statement and construction](https://github.com/EvanDashRust/Conjecture-Killers/blob/5ea46d1651c936693b8332082de8b45f9c670fab/Results/Graffiti138/Counterexample.lean)
- `Graffiti138.conjecture138_false` refutes the bound using that tree and its verified invariants. [Proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/5ea46d1651c936693b8332082de8b45f9c670fab/Results/Graffiti138/Counterexample.lean)
