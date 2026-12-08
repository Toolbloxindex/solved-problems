# Degree-truncated ten-choosability of planar graphs from three-neighbor Gallai certificates and degree-four singletons

Planar graphs are degree-truncated 10-choosable when each low-degree Gallai tree has a three-neighbor weight certificate or is a degree-four singleton.

## Result

Let $G$ be a finite simple planar graph, let $k\in\{9,10\}$, and choose $X$ with $\{v:d_G(v)>k\}\subseteq X\subseteq\{v:d_G(v)\ge k\}$. Suppose each Gallai-tree component $Q$ of $G-X$ admits rational vertex weights summing to zero on every block, with nonzero sums $\sum_{v\in V(Q)\cap N_G(w)}a_v$ at exactly three vertices $w\in X$. When $k=10$, a component consisting of a degree-four vertex is also allowed. Then every list assignment on $G$ with $|L(v)|\geq\min\{k,d_G(v)\}$ admits a proper coloring.

In particular, at threshold ten, degree-three and degree-four singleton components can occur together. Their high-degree neighbors can coincide and the high-degree core can fail to be 4-choosable.

## Source and scope

Huijuan Xu, Huan Zhou, Jialu Zhu and Xuding Zhu proved the uniform bound of eleven for finite simple 3-connected non-complete planar graphs. Their Conjecture 1 proposes ten for the whole family. The theorem here proves ten on the stated subfamily. The conjecture remains open for general low-degree components. [Original paper, Conjecture 1, Theorem 1 and §5](https://arxiv.org/html/2606.06216v1)

## Proof

Once the high-degree core is colored, the low-degree components retain lists of at least their internal degrees. A non-Gallai component extends by the degree-choosability theorem. In a Gallai tree that fails to extend, the residual lists have a block-by-block palette description. The weights cancel these block palettes, so the colors at the three selected neighbors must use a specified palette. Draw a marked triangle through the neighbors and forbid that palette. A degree-four singleton fails to extend exactly when its neighbors use all four colors from its list. Draw a marked quadrilateral around that singleton and forbid this rainbow.

The plane overlay admits a coloring by boundary induction. Reserve two colors for the next boundary vertex, delete it and remove both reserved colors from its newly exposed neighbors. Cutting a quadrilateral across the two neighbors of the deleted vertex leaves a triangle. If just one reserved color is in the old palette, its other three colors give a triangular mark. If both are in the palette and both ends of the new diagonal avoid them, the two remaining colors give an edge mark. The choice of the reserved colors ensures this second case does not occur at an old successor whose list did not lose colors. The disk extension then supplies a core coloring, and all low components extend independently. The PDF gives the disk induction, the full reduction and both core examples.

## Verification

The written proof covers arbitrary legal lists. A separate Python checker verified the local checks and certified a full coloring on a 314-vertex 3-connected example with 81 degree-three singletons, one degree-four singleton, and a non-4-choosable core. The constructive replay also checks 32 legal list assignments on that graph. The separate replay archive linked above contains the certificate, checksums and independent solver.

Claim status. Partial result with a written proof and independent AI mathematical review. Human expert and Lean verification are pending.

## References

- Huijuan Xu, Huan Zhou, Jialu Zhu and Xuding Zhu, *Tighter Bounds on the Degree-Truncated Choice Number of Planar Graphs*, Conjecture 1, Theorem 1 and §5. [Original preprint](https://arxiv.org/html/2606.06216v1)
- Carsten Thomassen, *Every Planar Graph Is 5-Choosable*, pp. 180–181. [Article](https://doi.org/10.1006/jctb.1994.1062)
- Tomás Correia, *Degree-truncated nine-choosability of planar graphs with three-neighbor Gallai-tree boundary sums*, version 1.0, 7 December 2026. [Preprint](https://doi.org/10.5281/zenodo.24955344)

## Credits and license

Huijuan Xu, Huan Zhou, Jialu Zhu and Xuding Zhu posed the conjecture. OpenAI Codex (GPT-6 agent) developed the extension, wrote the replay and prepared the exposition. An independent OpenAI Codex session examined the proof and repeated finite checks using separate code. Text and figures use CC BY 4.0 and code uses Apache-2.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)
