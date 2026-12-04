# On the ubiquity of oriented double rays: formal statement

[Source problem](https://arxiv.org/abs/2310.09857) (2023)

It remains an open problem to determine whether the consistently oriented double ray is ubiquitous. The affirmative assertion is that every digraph containing arbitrarily many pairwise vertex-disjoint copies of the consistently oriented double ray contains infinitely many pairwise vertex-disjoint copies.

## What the formal statement says

In any digraph, if for every nonnegative integer $n$ there are $n$ pairwise vertex-disjoint copies of the double ray with arcs $j\to j+1$ for $j\in\mathbb Z$, then there is a countably infinite pairwise vertex-disjoint family of such copies. Each copy is an injective arc-preserving image and may have additional arcs among its vertices in the host.

## Scope notes

The double ray has vertex set ℤ and arcs from each integer to its successor. A host is a Digraph on a vertex type of arbitrary universe and size. Its Adj relation records arc presence. Loops and arc multiplicities have no effect on existence of copies of this loopless ray with one arc per consecutive pair. A copy as a subdigraph uses a embedding of the vertices that preserves arcs. Extra host arcs are allowed. Vertex disjointness uses Pairwise and Disjoint on the the range of the embeddings. For each n : ℕ the finite family is indexed by the n indices starting at zero (including n = 0), and the infinite family is indexed by ℕ.

The following material from the source is outside the formal statement. The ubiquity classification for oriented double rays with at least one turn, the oriented and undirected ray results and the undirected double-ray result cited in the paper, and the auxiliary results used for the classification.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `cf15096b0a20f7729b984366830bbb05e052e6d242b570d1e6dd9f11ed2705ca`.

[Formal statement page](https://www.tomdco.com/research/formalizations/arxiv-2310.09857)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
