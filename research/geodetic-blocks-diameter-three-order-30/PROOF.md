# No 30-vertex geodetic block of diameter exactly three and minimum degree at least three

**Theorem.** There is no finite simple 2-connected graph on 30 vertices with a unique shortest path between each vertex pair, diameter exactly three, and minimum degree at least three.

## Source and scope

Together with the published censuses through order 29, this makes 31 the lower bound for an example in Etgar and Linial’s Problem 1. Existence at larger orders remains open.

## Proof

Root a hypothetical graph at a vertex of minimum degree. Parthasarathy and Srinivasan's self-centeredness theorem gives that vertex eccentricity three. The root and any vertex at distance three have disjoint open neighborhoods that exclude both endpoints. Since every vertex has degree at least the root degree, the root degree lies between 3 and 14. The unique shortest paths to the root form a tree of height three. Every other edge lies within a distance layer, since a second preceding-layer neighbor would give a second shortest path to the root.

The first program enumerates multisets of rooted child shapes. The second partitions the sizes of the root branches and enumerates star multisets within each size. Both enumerate the same domain up to rooted isomorphism. They branch on whether each same-layer edge is present. Their pruning uses the necessary degree bounds and the distance and path-uniqueness constraints described in the [earlier census](https://doi.org/10.5281/zenodo.24845422). One shared filter uses Stober and Weiß's Proposition 6. If all same-layer neighbors of a tree leaf were its siblings, its closed neighborhood would be a clique. Geodeticity forces two such siblings to be adjacent because they have both the parent and the leaf as common neighbors. Proposition 6 requires an external neighbor at every vertex of a clique in a biconnected noncomplete geodetic graph, so the leaf needs a neighbor with a different parent.

Both searches exhausted all 32 shards and all 6,790,384 rooted tree shapes. The first visited 1,061,723,850 search nodes using breadth-first distances for shortest-path checks. The second visited 1,498,491,352 using Floyd–Warshall distances and unique predecessor checks. Each found zero completions meeting the hypotheses.

## Credits and license

OpenAI Codex (GPT-6 family) assisted the implementation, execution, literature checks, exposition and independent red-team review. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
