# A 13-part diameter-seven bound for exact diameter-eight subsets of the Boolean 12-cube with triangle-free distance-eight graphs

## Result

**Theorem.** Let S be a subset of the Boolean 12-cube of Hamming diameter exactly eight. If the graph on S joining pairs at Hamming distance eight is triangle-free, then S admits a partition into at most 13 parts, each of Hamming diameter at most seven.

## Source and scope

This settles the triangle-free branch of Ziegler’s $\operatorname{Borsuk}(12;8)$. The diameter-eight case with a diameter triangle and optimality of the 13-part bound remain open here. Batmanov and Voronov supplied the covering framework and established the dimension-11 diameter-eight bound. Their dimension-12 experiment already targeted the triangle-free branch. [Paper](https://arxiv.org/abs/2504.01233v2) · [Experiment](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8_2.cpp)

## Proof

Write $G$ for the distance-eight graph. The two weight parities have no edges between them, so color each parity using the same palette. If a parity class has no edge, one color suffices there. Otherwise, normalize an edge in the class to $(0,255)$ by XOR with its first endpoint and permuting the eight differing coordinates into the low block. Here an integer encodes its set of coordinate positions in binary, with the low bit at position zero. The normalized class has even weight.

The open neighborhood of any vertex of a triangle-free graph is independent. Assign one color to each open neighborhood of the two pinned endpoints. Those neighborhoods are disjoint, and they contain both endpoints between them. The remaining set $R$ satisfies $d(x,0),d(x,255)\le6$ for each $x\in R$ because these distances are even, at most eight, and different from eight. If $i$ and $j$ are the weights on the low eight and high four coordinates of $x$, respectively, then $i+j\le6$ and $8-i+j\le6$. In particular $j\le2$.

- If every $x\in R$ has $j\le1$, then $R$ lies in a fixed 574-word trim. The supplied full coloring uses eight colors and checks against every distance-eight edge of that trim. Use these colors disjointly from the two neighborhood colors.
- Otherwise choose $t\in R$ with $j=2$. Both displayed inequalities force $i=4$. Permutations of the two coordinate blocks preserve the pinned edge and take $t$ to $783=3\cdot256+15$. Assign a third color to the open neighborhood of $t$ within $R$. Every remaining word now lies in the even-parity trim $D=\{x\mid d(x,0),d(x,255),d(x,783)\le6\}$ of size 715. Every subset of $D$ of diameter at most eight admits a proper ten-coloring by the finite certificate below. Use these ten colors disjointly from the first three.

Both cases use at most 13 colors. Within each color class all distances are at most eight by the hypothesis on $S$, and the coloring excludes distance eight. This gives the required partition.

### Certificate for the 715-word trim

Each of four palettes properly colors part of $D$ with ten colors. All recorded isometries stabilize the unordered pinned edge and fix $783$, hence preserve $D$. This transports the palettes to colored subsets of $D$. For any subset $U\subseteq D$ of diameter at most eight, assign one membership variable for each word and set the variables for $U$ to true. For each pair farther than eight, impose a clause forbidding simultaneous membership. For each transported palette impose a positive clause on its uncolored words. If $U$ is contained in none of the colored subsets, its assignment satisfies these 4,495 additional clauses. The supplied refutation proves that the 9,675-clause formula is unsatisfiable, so some transported palette covers $U$. The formula uses only the diameter bound on $U$.

## Verification

Machine-reviewed only. An independent AI session reviewed the written reduction and replayed the finite checks. Human expert review and Lean formalization remain pending. Two checkers verified the 574- and 715-word trims, 420 pin isometries, one full coloring, four partial colorings and 4,495 palette transports. They rebuilt the 9,675-clause formula. DRAT-trim accepted the RUP refutation. An independent Python checker replayed 639 LRAT additions. Replay used Python 3.14.4 and DRAT-trim built with GCC 15.2.0. Research repository base 475cfcf6d3bc66eec632866aacfe0d7fe659d212.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §§2–3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (2026), Theorem 1, Propositions 4 and 7, and §3](https://arxiv.org/abs/2504.01233v2)
- [Igor Batmanov and Vsevolod Voronov, BorsukResearch dimension-12 triangle-free search driver (24 April 2026)](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k8_2.cpp)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Codex (GPT-6 family, exact model variant and effort unavailable) assisted the mathematical reduction, search, code and exposition. A separate Codex session independently reviewed the result on 5 December 2026. OpenAI Codex prepared this edition and replayed the certificates.

Tomás Correia’s earlier project records appeared on 5 December 2026 UTC. [Diameter four](https://doi.org/10.5281/zenodo.24866425) (15:27:23) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) (16:33:16) · [Shared-edge wings](https://doi.org/10.5281/zenodo.24868785) (17:28:29) · [Two edge-cover conditions](https://doi.org/10.5281/zenodo.24869463) (18:02:48) · [Projection fibres](https://doi.org/10.5281/zenodo.24870139) (18:36:50)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
