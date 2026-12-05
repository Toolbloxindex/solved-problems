# At most 13 parts of diameter at most seven for same-parity diameter-eight subsets of the Boolean 12-cube with no diameter four-clique and a diameter triangle with all singly adjacent points within four of its median

## Result

**Theorem.** Let S be a subset of the Boolean 12-cube of Hamming diameter exactly eight, with all words of the same weight parity. Join two words of S when their Hamming distance is eight. Suppose the resulting graph contains no four-clique and has a triangle a,b,c. Let m be the word formed by the coordinatewise majority of a,b,c. Assume that each point of S at distance eight from exactly one of a,b,c has Hamming distance at most four from m. Then S partitions into at most 13 parts, each of Hamming diameter at most seven.

## Source and scope

This settles a triangle-median special case of [Ziegler’s Borsuk(12;8)](https://doi.org/10.1007/3-540-45506-x_12). The remaining four-clique-free diameter-eight cases and the unrestricted Borsuk(12;8) problem remain open here, as does optimality of the 13-part bound. Batmanov and Voronov supplied the covering framework and established the dimension-11 diameter-eight bound. Their dimension-12 code records both a general diameter-eight search and a triangle-free search. [Paper](https://arxiv.org/abs/2504.01233v2) · [Experiment](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8.cpp)

## Proof

The common open neighborhood of any edge of the diameter graph is independent. Two adjacent common neighbors would form a four-clique with that edge. For the three edges of the given triangle these common neighborhoods are disjoint, since a point in two of them would be adjacent to all three triangle vertices. Color them with three distinct colors. This also colors the triangle vertices themselves. The remaining points are at distance eight from at most one anchor.

Translate by $a$. The supports of the other two anchors have size eight and intersection size four. Permute coordinates so that the anchors are encoded by integers $(0,255,3855)$, with the low bit first. Their median is $15$. In this encoding the input is even. The remaining points are contained in the set $D$ of even words within distance eight of each anchor that are either within distance six of all three or are at distance eight from exactly one and within distance four of the median.

To count $D$, translate again by the median, so that each anchor has ones in one of three disjoint blocks of four. If a word has block weights $w_1,w_2,w_3$ and weight $w$, its distance to anchor $i$ is $w+4-2w_i$. The words within distance six of all three have weight zero or two, or block weights given by permutations of $(2,1,1)$ and $(2,2,2)$. They number $1+66+288+216=571$. The extra words allowed by the median condition have block weights given by permutations of $(0,1,3)$ and $(0,2,2)$. They add $96+108$ words, giving $|D|=775$.

The [cover certificate](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-triangle-median/stage-10/shell4-peeled.jsonl) gives four partial proper 10-colorings of the distance-eight graph of $D$. Their 4,072 recorded placements are coordinate permutations and flips preserving the anchor set and hence its median and $D$. A hypothetical diameter-at-most-eight subset of $D$ missed by all placements would satisfy the [membership CNF](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-triangle-median/stage-10/shell4-peeled.cnf). Each of the 4,644 pairs of words at distance above eight gives a clause forbidding their joint membership. Each placed coloring gives a clause requiring the subset to contain some word outside its colored domain. The [RUP refutation in the replay bundle](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-triangle-median/REPLAY.md) rules out this conjunction. A standard-library checker rebuilds $D$, every pair clause and every placed hole clause. It also checks every same-color pair in the four colorings and every recorded isometry. DRAT-trim in RUP-only mode verifies the refutation. [Semantic replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-triangle-median/stage-10/shell4-replay.log) · [Proof replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-triangle-median/stage-10/shell4-rup.log)

Restrict the applicable coloring to the remaining points and add the three neighborhood colors. Every color class has pairwise distances at most eight from the input bound and avoids distance eight by construction. Thus it has diameter at most seven.

## Verification

Machine-reviewed only. An independent AI session reviewed the written reduction and replayed the finite checks. Human expert review and Lean formalization remain pending. Two checkers rebuilt the 775-word domain and all 8,716 clauses. They checked four partial colorings and 4,072 isometries. DRAT-trim accepted the RUP refutation. An independent Python checker replayed 21,864 LRAT additions through the empty clause. Replay used Python 3.14.4 and DRAT-trim built with GCC 15.2.0. Research repository base 10769e0c760caee08777498468bba6af0abde25b.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §§2–3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (2026), Theorem 1, Propositions 4 and 7, and §3](https://arxiv.org/abs/2504.01233v2)
- [Igor Batmanov and Vsevolod Voronov, BorsukResearch dimension-12 diameter-eight search driver (24 April 2026)](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8.cpp)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Codex (GPT-6 family, exact model variant and effort unavailable) assisted the mathematical reduction, search, code and exposition. A separate Codex session independently reviewed the result on 5 December 2026. OpenAI Codex prepared this edition and replayed the certificates.

Tomás Correia’s earlier project records appeared on 5 December 2026 UTC. [Diameter four](https://doi.org/10.5281/zenodo.24866425) (15:27:23) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) (16:33:16) · [Shared-edge wings](https://doi.org/10.5281/zenodo.24868785) (17:28:29) · [Two edge-cover conditions](https://doi.org/10.5281/zenodo.24869463) (18:02:48) · [Projection fibres](https://doi.org/10.5281/zenodo.24870139) (18:36:50) · [Triangle-free branch](https://doi.org/10.5281/zenodo.24871422) (19:10:20)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
