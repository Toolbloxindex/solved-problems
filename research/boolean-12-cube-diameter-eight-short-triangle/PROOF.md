# At most 13 parts of diameter at most seven for same-parity diameter-eight subsets of the Boolean 12-cube with a compatible side-four anchor triangle and at most two nonadjacent singly incident points

## Result

**Theorem.** Let S be a subset of the Boolean 12-cube of Hamming diameter exactly eight whose words all have the same weight parity. Suppose three words a, b and c of that parity have pairwise Hamming distance four, and every point of S is within Hamming distance eight of each anchor. The anchors may lie outside S. Let E be the set of points of S at Hamming distance eight from exactly one anchor. If E has at most two points, with Hamming distance at most six when both occur, then S partitions into at most 13 parts, each of Hamming diameter at most seven.

## Source and scope

This settles a side-four anchor triangle case of [Ziegler’s Borsuk(12;8)](https://doi.org/10.1007/3-540-45506-x_12). The unrestricted Borsuk(12;8) problem and optimality of the 13-part bound remain open here. Batmanov and Voronov supplied the covering framework and established the dimension-11 diameter-eight bound. Their dimension-12 code records both a general diameter-eight search and a triangle-free search. [Paper](https://arxiv.org/abs/2504.01233v2) · [Experiment](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8.cpp)

## Proof

Translate by $a$. The two nonzero anchors now have weight four, and their supports intersect in two places because their mutual distance is four. Permute coordinates so their intersection is in positions $0,1$ and their separate differences are in positions $2,3$ and $4,5$. In little-endian binary the anchors become $0,15,51$. The common parity becomes even.

Let $D$ be the even words within distance eight of all three normalized anchors. Enumerate its words using Hamming distance. There are 1,279 words at distance eight from zero, two or three anchors, and 585 words at distance eight from exactly one. Denote the former set by $C$ and the latter set by $L$. An input with exceptional set $E$ is contained in the union of $E$ and those members of $C$ within distance eight of every member of $E$.

The isometries of the cube that preserve the unordered anchor triangle can permute the anchors in all six orders. After prescribing where the three anchors map, the remaining choices permute positions inside each of the three two-coordinate blocks and the six-coordinate block. The independent enumeration checks the resulting $6(2!)^3 6!=34{,}560$ maps. Their orbits partition $L$ into four singleton types and its 122,850 unordered pairs at distance at most six into 81 types.

For $E$ empty, the certificate provides a full 13-coloring of the distance-eight graph of $C$. For each of the four singleton types and 79 of the pair types, it provides a full 13-coloring of the corresponding trim. For each of the last two pair types, the initial assignment on the trim has exactly one monochromatic distance-eight edge $xy$. An input omitting $x$ or $y$ can restrict that assignment. If it contains both, all of its words are within distance eight of both, and the certificate provides a full 13-coloring of that smaller trim. For these two types the coverage formulas pin the exceptional pair and forbid all pairs farther than eight. The covers omitting $x$ and $y$ force both words to be selected by a hypothetical uncovered input. The final proper coloring supplies a miss clause consisting of words incompatible with one of those two words. Unit propagation refutes each formula. [Certificate replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/boolean-12-cube-diameter-eight-short-triangle/REPLAY.md)

Apply the applicable normalized coloring to the image of $S$ and pull it back along the isometry. The diameter bound on $S$ and the absence of same-color distance-eight pairs give the asserted parts.

## Verification

Machine-reviewed only. An independent AI session reviewed the written reduction and replayed the finite checks. Human expert review and Lean formalization remain pending. Two checkers verified the base coloring, four singleton orbits and all 81 nonadjacent pair orbits covering 122,850 pairs. DRAT-trim accepted both split-case RUP refutations. A checked 310-point example has a distance-eight four-clique and an explicit 12-coloring. Replay used Python 3.14.4 and DRAT-trim built with GCC 15.2.0. Research repository base 653e6c946a3e3bc8581412d6718bfb2b789da091.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §§2–3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (2026), Theorem 1, Propositions 4 and 7, and §3](https://arxiv.org/abs/2504.01233v2)
- [Igor Batmanov and Vsevolod Voronov, BorsukResearch dimension-12 diameter-eight search driver (24 April 2026)](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8.cpp)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Codex (GPT-6 family, exact model variant and effort unavailable) assisted the mathematical reduction, search, code and exposition. A separate Codex session independently reviewed the result on 5 December 2026. OpenAI Codex prepared this edition and replayed the certificates.

Tomás Correia’s earlier project records appeared on 5 December 2026 UTC. [Diameter four](https://doi.org/10.5281/zenodo.24866425) (15:27:23) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) (16:33:16) · [Shared-edge wings](https://doi.org/10.5281/zenodo.24868785) (17:28:29) · [Two edge-cover conditions](https://doi.org/10.5281/zenodo.24869463) (18:02:48) · [Projection fibres](https://doi.org/10.5281/zenodo.24870139) (18:36:50) · [Triangle-free branch](https://doi.org/10.5281/zenodo.24871422) (19:10:20) · [Diameter-triangle median condition](https://doi.org/10.5281/zenodo.24872902) (19:49:38)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
