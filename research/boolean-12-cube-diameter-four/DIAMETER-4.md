# Computer-verified covering systems for diameter four in the Boolean 12-cube

**Result.** Every subset of \(\{0,1\}^{12}\) of Hamming diameter exactly 4 is a disjoint union of at most **12** subsets of Hamming diameter at most 3. Equivalently, a subset of Euclidean diameter 2 admits a partition into at most 12 subsets of strictly smaller Euclidean diameter. No optimality is claimed. This is one diameter class of the dimension-12 problem; it does not assert the full dimension-12 bound. The argument also independently establishes the known bound of 12 for diameter four in dimension 11.

## Covering lemma

For \(n\in\{11,12\}\), let \(G_d(V)\) join pairs of vertices of \(V\) at Hamming distance \(d\). Hamming distance equals squared Euclidean distance on the cube. On a set of diameter 4, a proper coloring of \(G_4(V)\) is exactly a partition into diameter-\(\le3\) classes. The parity of Hamming weight separates \(G_4(V)\) into induced graphs with no cross edges; they can reuse the same palette. In each parity separately, a part with no edge uses one color. Otherwise translate and permute its coordinates as below, so it lies in the even cube.

Write a vertex as its support, or as an integer with zero-based coordinates corresponding to bits (least-significant bit first). Use anchors \(0\), \(a=15\) and \(b=51\), with supports \(\varnothing,\{0,1,2,3\},\{0,1,4,5\}\). Let \(U\) be the even vertices within distance 4 of both \(0\) and \(a\). Consider three sets:

- **Triangle:** the members of \(U\) also within distance 4 of \(b\).
- **Star:** every member of \(U\) of weight at most 2, and all weight-4 members of \(U\) containing \(\{1,2,3\}\).
- **Top:** every member of \(U\) of weight at most 2, and all weight-4 members of \(U\) contained in \(\{0,1,2,3,4\}\).

If \(G_4\) in the parity part contains a triangle, translate one vertex to 0. The other vertices have weight 4 and their supports meet in exactly two coordinates. Permuting the intersection, the two differences and the unused coordinates sends this triangle to \((0,a,b)\); the whole parity part lies in the triangle cover.

Otherwise choose any edge and normalize it to \((0,a)\); every vertex lies in \(U\). The weight-4 supports of the part contain \(a\) as one member and are pairwise 3-intersecting: intersection at most 1 would violate diameter at most 4, and intersection 2 would complete the triangle through 0. If there is only one such support, use a star. If there are two distinct supports \(X,Y\), put \(R=X\cap Y\), \(T=X\cup Y\). Any weight-4 support not containing \(R\) must contain two points of \(R\) and both points of \(T\setminus R\), to meet both \(X,Y\) in at least three points. If such a support exists, any support containing \(R\) must lie in \(T\), or those two supports would meet in only two points. Hence either all supports contain \(R\) or all lie in \(T\). In the first case \(R\subseteq a\), and in the second \(a\subseteq T\). A coordinate permutation fixing \(a\) as a set maps the part into the displayed star or top, respectively.

Thus the three sets are a universal covering system **for single-parity diameter-four subsets**, up to cube isometry. This is sufficient for the claim on the whole cube, since colors are reused across parities. The covers themselves need not have diameter at most four.

## Finite witnesses and redundant coverage check

The actual color assignments are in `data/n12-k4/colors.json` and `data/n11-k4/colors.json`. Each is a list of `[vertex, color]` pairs for each of the three sets. `code/check_cert.py` reconstructs vertices as tuples, uses Hamming mismatches rather than XOR/popcount, requires exactly the specified domain, and checks that no distinct vertices of a common color are 4 apart. The measured witness sizes and numbers of colors used were:

| n | Triangle | Star | Top |
|--:|--:|--:|--:|
| 11 | 109 vertices / 11 colors | 43 / 5 | 40 / 5 |
| 12 | 128 vertices / 12 colors | 48 / 5 | 44 / 5 |

Independently of the star/top argument, coverage is checked by unsatisfiability. In both normalized cases put a variable on each eligible member of \(U\) (in ascending integer order), demand that the anchors are present, and exclude simultaneous membership of pairs at distance greater than 4. In the no-triangle case exclude pairs of weight-4 vertices at distance 4, since they make a triangle with 0. For every admissible image of the cover, add a clause requiring some selected vertex to be outside it. The triangle case needs the displayed cover only, since its three anchors are fixed. The no-triangle case uses the four choices of a 3-subset of \(a\) and the \(n-4\) choices of a 5-superset of \(a\); each is a coordinate-permutation image of the representative. Satisfiability would exhibit a normalized uncovered set satisfying these hypotheses. The two CNFs in each dimension are UNSAT. The checker reconstructs and compares each input clause multiset and checks each reverse-unit-propagation (RUP) addition through the empty clause. A second tool, DRAT-trim, independently accepted the four proof files relative to their DIMACS inputs. The coverage proof needs no enumeration of cube isometries beyond the normalization and the star/top images described here.

**Status:** machine-reviewed only, not Lean-formalized or human-reviewed. The explicit witnesses and RUP traces can be checked without trusting their generating SAT solvers; the interpretation, symmetry reduction and the translation to the geometric claim are written arguments. This arose from the covering-system method of Igor Batmanov and Vsevolod Voronov ([arXiv:2504.01233v2](https://arxiv.org/abs/2504.01233v2), §§3–8); see `LITERATURE.md` and `REPORT.md` for novelty limits and replay. OpenAI Responses API / gpt-6.2-sol high was used for the reduction, implementation, checks and writing; no other agent or human reviewer was involved.
