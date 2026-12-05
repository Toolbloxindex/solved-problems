# Five sequential bases of F₂⁵ admit irrevocable row assignments with five basis columns

**Theorem.** There is a deterministic algorithm for rearranging five bases of $V=\mathbf F_2^5$ that arrive sequentially. On receiving a basis, the algorithm assigns its five vectors to the five columns irrevocably, using the current and earlier bases only. After all five assignments every column is a basis. Occurrences in different rows have separate labels. Inputs may repeat a basis or a vector used in an earlier row.

**Corollary 2.** Let $B_1,\ldots,B_5$ be pairwise disjoint bases of a rank-five binary matroid. Their union partitions into five bases, each meeting every $B_i$ exactly once. The partition can be built online if, at each arrival, the algorithm may test independence among elements revealed so far and is promised that the matroid is binary.

## Source and scope

The theorem answers Question 2.1 in dimension five over F₂. The matroid corollary assumes a binary representation exists and uses queries only on the revealed restriction. Other ranks, other fields and the general rank-five matroid problem remain outside this result. [Guus P. Bollen and Jan Draisma, Question 2.1 (2013 preprint, 2015 journal article)](https://arxiv.org/pdf/1312.5953v3#page=2)

The 2022 rank-five SAT result addresses offline inputs of girth at least four. [Kirchweger, Scheucher and Szeider, A SAT Attack on Rota’s Basis Conjecture (2022), §5.1](https://doi.org/10.4230/LIPIcs.SAT.2022.4)

## Proof

A position after $k$ rows consists of the five $k$-dimensional column spans, $U_1,\ldots,U_5$. An assignment of an incoming basis is legal if each vector lies outside its matched span. It raises every span dimension by one. A dependence at any level persists to the final column, so the spans determine all possible continuations.

The level-five position is winning. At each earlier level a position is winning exactly when every incoming basis admits a legal assignment to a winning successor. This follows by induction on the remaining rows. A common invertible map and a column relabelling preserve this recurrence. The strategy tests permutations in a fixed order and takes the first winning reply in the original coordinates.

At level four, independent normals to the five hyperplanes give an invertible matrix of evaluations on any incoming basis. A nonzero determinant term supplies an assignment. Dependent normals give a common nonzero vector, and any basis containing it defeats the position. This is the binary rank-five instance of Bollen's Theorem 4.2.

| Rows assigned | Column-span orbits | Winning | Losing |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 16 | 1 | 15 |
| 2 | 390 | 93 | 297 |
| 3 | 390 | 85 | 305 |
| 4 | 16 | 1 | 15 |

The certificate covers all 813 orbits, including positions outside legal histories. The primary checker builds the ordered orbit tree by successive stabilizers, then identifies orbits connected by adjacent column swaps. It checks all 83,328 possible row bases at each winning representative. For losing representatives below level four it checks a supplied basis against all 120 permutations. A Burnside count checks orbit totals separately. The independent review reconstructs the multiset orbits by normalizing each possible first subspace and enumerating its stabilizer. It checks all 15,082,368 winning state and input pairs and all 632 losing records. The empty position is winning, which proves the theorem.

For the corollary, normalize a binary representation on the ordered first basis $B_1=(b_1,\ldots,b_5)$. The $j$-th coordinate of an arriving element $x$ is one exactly when $(B_1\setminus\{b_j\})\cup\{x\}$ is independent. These queries use only the first and arriving rows and recover consistent coordinates throughout. Apply the vector strategy and transport each assignment back to its labelled elements, including parallel copies.

## Credits and license

The finite-game approach comes from Tomás Correia’s separate online graphic edition of 5 December 2026, DOI 10.5281/zenodo.24862039. OpenAI Codex (GPT-6 family) developed the proof and code, ran the checks and searched the literature. Separate Codex sessions independently reviewed the result and prepared this edition. Tomás Correia takes responsibility for the content as published.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
