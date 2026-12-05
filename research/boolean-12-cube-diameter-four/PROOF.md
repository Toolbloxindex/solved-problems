# Every subset of the Boolean 12-cube of Hamming diameter exactly 4 partitions into at most 12 parts of Hamming diameter at most 3

## Result

**Theorem.** Every subset of the Boolean 12-cube of Hamming diameter exactly 4 is a disjoint union of at most 12 subsets of Hamming diameter at most 3. Equivalently, every subset of this cube with Euclidean diameter 2 admits a partition into at most 12 subsets of strictly smaller Euclidean diameter.

## Source and scope

Günter M. Ziegler asked about low-dimensional 0/1 counterexamples in 2001. [10.1007/3-540-45506-x_12](https://doi.org/10.1007/3-540-45506-x_12)

Karol Borsuk posed the original Euclidean partition problem in 1933. [10.4064/fm-20-1-177-190](https://doi.org/10.4064/fm-20-1-177-190)

This is one diameter class of the question of whether every positive-diameter subset of the Boolean 12-cube admits at most 13 parts of smaller diameter. This edition leaves the diameter-six and diameter-eight classes and the optimal diameter-four bound open.

Batmanov and Voronov gave the triangle, common-core and small-union covering method in dimension 10 (Proposition 8) and proved the bound of 12 in dimension 11 (Theorem 1, Proposition 10 and Table 2). The dimension-11 calculation here independently reproduces their known bound. [2504.01233v2](https://arxiv.org/abs/2504.01233v2)

Their [24 April 2026 dimension-12 experiment](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k4.cpp#L7-L44) targets 13 colors. McCammond and Ziegler’s [fixed-diameter preprint](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf) gives a bound of 10 for centered configurations at these parameters and an eventual bound for sufficiently large dimensions. The external screen found no prior proof of the bound of 12 for all diameter-four subsets in dimension 12.

## Proof

### Covering lemma
For $n\in\{11,12\}$, let $G_d(V)$ join pairs of vertices of $V$ at Hamming distance $d$. Hamming distance equals squared Euclidean distance on the cube. On a set of diameter 4, a proper coloring of $G_4(V)$ is exactly a partition into diameter-$\le3$ classes. The parity of Hamming weight separates $G_4(V)$ into induced graphs with no cross edges; they can reuse the same palette. In each parity separately, a part with no edge uses one color. Otherwise translate and permute its coordinates as below, so it lies in the even cube.

Write a vertex as its support, or as an integer with zero-based coordinates corresponding to bits (least-significant bit first). Use anchors $0$, $a=15$ and $b=51$, with supports $\varnothing,\{0,1,2,3\},\{0,1,4,5\}$. Let $U$ be the even vertices within distance 4 of both $0$ and $a$. Consider three sets:

- **Triangle:** the members of $U$ also within distance 4 of $b$.
- **Star:** every member of $U$ of weight at most 2, and all weight-4 members of $U$ containing $\{1,2,3\}$.
- **Top:** every member of $U$ of weight at most 2, and all weight-4 members of $U$ contained in $\{0,1,2,3,4\}$.

If $G_4$ in the parity part contains a triangle, translate one vertex to 0. The other vertices have weight 4 and their supports meet in exactly two coordinates. Permuting the intersection, the two differences and the unused coordinates sends this triangle to $(0,a,b)$; the whole parity part lies in the triangle cover.

Otherwise choose any edge and normalize it to $(0,a)$; every vertex lies in $U$. The weight-4 supports of the part contain $a$ as one member and are pairwise 3-intersecting: intersection at most 1 would violate diameter at most 4, and intersection 2 would complete the triangle through 0. If there is only one such support, use a star. If there are two distinct supports $X,Y$, put $R=X\cap Y$, $T=X\cup Y$. Any weight-4 support not containing $R$ must contain two points of $R$ and both points of $T\setminus R$, to meet both $X,Y$ in at least three points. If such a support exists, any support containing $R$ must lie in $T$, or those two supports would meet in only two points. Hence either all supports contain $R$ or all lie in $T$. In the first case $R\subseteq a$, and in the second $a\subseteq T$. A coordinate permutation fixing $a$ as a set maps the part into the displayed star or top, respectively.

Thus the three sets are a universal covering system **for single-parity diameter-four subsets**, up to cube isometry. This is sufficient for the claim on the whole cube, since colors are reused across parities. The covers themselves need not have diameter at most four.

### Finite witnesses and redundant coverage check

The actual color assignments are in `data/n12-k4/colors.json` and `data/n11-k4/colors.json`. Each is a list of `[vertex, color]` pairs for each of the three sets. `code/check_cert.py` reconstructs vertices as tuples, uses Hamming mismatches rather than XOR/popcount, requires exactly the specified domain, and checks that no distinct vertices of a common color are 4 apart. The measured witness sizes and numbers of colors used were:

| n | Triangle | Star | Top |
|--:|--:|--:|--:|
| 11 | 109 vertices / 11 colors | 43 / 5 | 40 / 5 |
| 12 | 128 vertices / 12 colors | 48 / 5 | 44 / 5 |

Independently of the star/top argument, coverage is checked by unsatisfiability. In both normalized cases put a variable on each eligible member of $U$ (in ascending integer order), demand that the anchors are present, and exclude simultaneous membership of pairs at distance greater than 4. In the no-triangle case exclude pairs of weight-4 vertices at distance 4, since they make a triangle with 0. For every admissible image of the cover, add a clause requiring some selected vertex to be outside it. The triangle case needs the displayed cover only, since its three anchors are fixed. The no-triangle case uses the four choices of a 3-subset of $a$ and the $n-4$ choices of a 5-superset of $a$; each is a coordinate-permutation image of the representative. Satisfiability would exhibit a normalized uncovered set satisfying these hypotheses. The two CNFs in each dimension are UNSAT. The checker reconstructs and compares each input clause multiset and checks each reverse-unit-propagation (RUP) addition through the empty clause. A second tool, DRAT-trim, independently accepted the four proof files relative to their DIMACS inputs. The coverage proof needs no enumeration of cube isometries beyond the normalization and the star/top images described here.

## Verification

Machine-reviewed only. Two independent checkers verified the explicit colorings and their domains. The review replayed the coverage certificates and checked the written reduction. Human expert review and Lean formalization remain pending.

## References

- Diameter-four statement by Tomás Correia.
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001)](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (25 November 2026), Theorem 1 and Propositions 8–10](https://arxiv.org/abs/2504.01233v2)
- [Igor Batmanov and Vsevolod Voronov, BorsukResearch, dimension-12 diameter-four experiment (24 April 2026)](https://github.com/igorbat/BorsukResearch/blob/c65aca081457d449c530371581b3d3c23aca1748/cpp_bool_cube_n10_n11_n12/experiments/v2_n12k4.cpp#L7-L44)
- [Jonathan P. McCammond and Günter M. Ziegler, The 0/1-Borsuk Conjecture Is Generically True for Each Fixed Diameter (6 April 2000), Corollary 5.3 and §7](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf)

## Credits and license

Günter M. Ziegler, low-dimensional 0/1-Borsuk question (2001), from Karol Borsuk’s original partition problem (1933). Tomás Correia, statement for this special case.

OpenAI Responses API (GPT-6.2 Sol high) assisted the mathematical reduction, code, certificate checks and exposition, and a separate session of the same model independently reviewed them on 5 December 2026. OpenAI Codex prepared this edition.

The Tomás Correia project recorded the proof and certificates on 5 December 2026 at 15:10:30 UTC (commit 4db783b3d5fafa7723367e8ac4f73338d3fea827).

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
