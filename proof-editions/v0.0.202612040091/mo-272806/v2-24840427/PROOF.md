# Random graphs on a finite vertex set with a prescribed simple subgraph and independent Bernoulli edges of parameter $p \in [0,1]$ on the remaining pairs

## Source and exact scope

The 2017 MathOverflow problem asks for an Erdős–Rényi model whose graphs contain a fixed subgraph. The catalogue credits Nicolas Boerger for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/272806)

One comment on the problem points to upper-tail conditioning for subgraph counts, and the other asks how edge independence should enter the model. [Comment on conditioning](https://mathoverflow.net/questions/272806#comment675156_272806) · [Comment on independence](https://mathoverflow.net/questions/272806#comment675169_272806)

Statement from LeftToSolve's open-math-agents repository (commit 58c2f8300d91620caef2883f55992b6e53c947aa).

The construction answers the existence question by fixing the placement of the subgraph before sampling. On any finite vertex set, all edges of the prescribed simple graph are present with probability one. Each remaining pair of distinct vertices is sampled independently as an edge with probability $p$, for any $p$ from zero to one.

For a finite vertex set $V$, let $D$ be the set of unordered pairs of distinct vertices of $V$, and write $E(G)$ for the edge set of a simple graph $G$ on $V$. For $U \subseteq D$, the set Bernoulli law of parameter $p$ on $U$ is the law of the random subset formed by including each element of $U$ independently with probability $p$.

**Theorem.** For every finite vertex set $V$, every simple graph $H$ on $V$, and every $p \in [0,1]$, there exists a probability measure $P$ on the simple graphs on $V$ such that $E(H) \subseteq E(G)$ for $P$-almost every $G$ and the law under $P$ of $E(G) \setminus E(H)$ is the set Bernoulli law of parameter $p$ on $D \setminus E(H)$.

## Proof

Put $U = D \setminus E(H)$ and let $\mu$ be the set Bernoulli law of parameter $p$ on $U$. The imported facts about this law give that $\mu$ is a probability measure and that $S \subseteq U$ for $\mu$-almost every sample $S$. They apply to this $U$ and to every $p \in [0,1]$, including the two endpoints.

For any set $S$ of unordered pairs of vertices, possibly including diagonal pairs, let $A(S)$ be the union of $H$ with the simple graph formed from $S$ by discarding diagonal pairs. The edge-set identities for graph union and for the graph formed from a set of pairs give
$$
E(A(S)) = E(H) \cup (S \cap D).
$$
Define $B(G) = E(G) \setminus E(H)$. If $S \subseteq U$, each pair in $S$ lies in $D$ and outside $E(H)$. Thus $S \cap D = S$ and $S$ is disjoint from $E(H)$, so $B(A(S)) = S$.

The space of sets of unordered pairs is finite because $V$ is finite, and every subset of that space is measurable in the structure used here. Hence $A$ is measurable, as is the map on pair sets given by subtraction of $E(H)$. The imported measurability of $G \mapsto E(G)$ then makes $B$ measurable by composition. The set of graphs containing $H$ is also measurable, since it is the inverse image under the edge-set map of the collection of pair sets containing $E(H)$.

Set $P = A_*\mu$, the pushforward of $\mu$ by $A$. Measurability of $A$ and the fact that $\mu$ is a probability measure make $P$ a probability measure. The inverse image under $A$ of the containment event $E(H) \subseteq E(G)$ is the whole sample space, since $E(H) \subseteq E(A(S))$ for every $S$. Therefore that event has $P$-measure one.

By composition of measurable pushforwards, $B_*P = (B \circ A)_*\mu$. The support property $S \subseteq U$ almost surely and the identity $B(A(S)) = S$ on such samples give $B \circ A = \mathrm{id}$ almost everywhere with respect to $\mu$. Maps that agree almost everywhere have the same pushforward, so $B_*P = \mathrm{id}_*\mu = \mu$, as required.

## Lean statements

- `OMA.S_mo_272806.main` states the existence of the probability measure with almost-sure containment and the prescribed pushforward law for the additional edges. [Lean statement](statement.lean)
- `recover_sample` is the private lemma that recovers a sample contained in $D \setminus E(H)$ by removing the prescribed edges from the graph built using that sample. `OMA.solution` proves the type of `OMA.S_mo_272806.main` using the pushforward construction. [Lean proof](proof.lean)
