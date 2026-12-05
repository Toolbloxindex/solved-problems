# At most 13 parts of diameter at most 7 for same-parity diameter-8 subsets of the Boolean 12-cube with at least 25 compatible distance-8 four-cliques through one edge

## Result

**Theorem.** Let S be a subset of the Boolean 12-cube with Hamming diameter exactly eight and a single weight parity. If at least 25 of the 35 possible distance-eight four-cliques through one diameter edge are compatible with S, then S partitions into at most 13 sets of Hamming diameter at most seven. In a distance-eight four-clique all six pairwise distances are eight. It is compatible if each vertex is within distance eight of every point of S.

In particular, the conclusion holds if one diameter edge belongs to at least 25 distance-eight four-cliques already in $S$. Conversely, a non-13-colorable parity part of a diameter-eight set must block at least 11 of the 35 cliques at **every** diameter edge it contains. This is not asserted to be sufficient for noncolorability. If both parities separately meet the theorem or have no diameter edge, the colors can be reused: cross-parity distances are odd and hence at most seven.

## Source and scope

Günter M. Ziegler poses $\operatorname{Borsuk}(d;k)$ in §3 of his 2001 chapter. [Source](https://doi.org/10.1007/3-540-45506-x_12)

The unrestricted diameter-eight case, the all-positive-diameters question in dimension 12 and the optimality of the 25-clique threshold remain open here.

Batmanov and Voronov established the dimension-11 diameter-eight bound in Theorem 1 and Proposition 7. Their covering systems, edge trims and cube isometries inform this proof. [arXiv:2504.01233v2](https://arxiv.org/abs/2504.01233v2)

The diameter-eight proof and independent review were recorded on 5 December 2026. The project’s diameter-four and diameter-six editions were released that day at 15:27:23 and 16:33:16 UTC. [Diameter-four edition](https://doi.org/10.5281/zenodo.24866425) · [Diameter-six edition](https://doi.org/10.5281/zenodo.24867751)

## Proof

1. **Normalize the edge and list the possible cliques.** Translate by $a$ and permute coordinates so the endpoints are $\varnothing,I$, where $I=\{0,\ldots,7\}$, and let $J=\{8,\ldots,11\}$. The image of $S$ consists of even words. A point at distance eight from both anchors has four elements in $I$ and must contain $J$. For $P,Q\subset I$ of size four, $J\cup P$ and $J\cup Q$ have distance eight exactly when $Q=I\setminus P$. Thus the two nonanchor vertices of a possible clique (its *wing*) are $J\cup P,J\cup(I\setminus P)$, with one wing for each unordered complementary pair of four-subsets. There are $\binom84/2=35$. Any two wing vertices, even from different wings, have distance at most eight because they agree on $J$. In particular, on an inclusion-maximal even diameter-eight set, compatible wings are exactly the wings already present.

2. **Use the patterns of blocked wings as covering conditions.** Write $D$ for the even points within distance eight from both anchors. For $x\in D$, let $B(x)$ be the wings with at least one vertex at distance above eight from $x$. For $x=U\cup V$ with $U\subseteq I$ and $V\subseteq J$, the wing indexed by $P$ is in $B(x)$ exactly when $\big|\,|U|-2|U\cap P|\,\big|>|V|$. Let $M$ be the union of the $B(x)$ for $x\in S$. By the hypothesis $|M|\le10$, so enlarge $M$ arbitrarily to exactly ten wings. Then $S$ is contained in the full trim $T(M)=\{x\in D:B(x)\subseteq M\}$. A coordinate permutation of $I$ fixing $J$ acts equivariantly on $D$, $B$, and $T$. It is enough to find a proper 13-coloring of $T(M)$ for one $M$ in each orbit of ten-wing omissions under these permutations. The fact that points in $T(M)$ may have pairwise distance above eight is harmless: a proper coloring here forbids only distance eight and is restricted to the original diameter-eight set.

3. **Verify the covering system.** The cover transcript records 5,563 distinct canonical ten-wing patterns. Orbit replay verifies minimum representatives, computes their stabilizer sizes, and finds that the disjoint orbit sizes sum to $183{,}579{,}396=\binom{35}{10}$. For an independent count the same replay applies Burnside's lemma; on each permutation, its fixed ten-wing sets are the unions of action cycles of total size ten. The palette replay reconstructs the profiles $B(x)$ on the 1,788 points with $|B(x)|\le10$ and checks every within-color pair of every recorded palette. Some palettes give their classes as odd radius-three caps (assign to the first containing cap); others specify colors pointwise. For each of the 5,563 patterns the transcript exhibits a palette and an actual coordinate permutation such that every hole $x$ of the permuted palette has $B(x)\nsubseteq M$. This verifies $T(M)$ is covered. The palettes used in these placements number 17 (35 are in the recorded final bank). Pull back a covering palette and restrict it to $S$; each color class then has diameter below eight, as claimed.

The coverage also has a DIMACS/RUP pair checked by DRAT-trim. The formula selects a normalized exact omission pattern, gives each blocker-profile variable the semantics $B\subseteq M$, and for each proper cover demands that some hole profile be available, as a counterexample must select an uncolored point. The cut associated to each pattern contradicts all of that pattern's fixed flags by unit propagation. Refuting all selectors contradicts their disjunction. The soundness of encoding the counterexample through these necessary conditions, and of reducing to the recorded orbit list, is the written reduction above, not an assertion of the SAT checker.

## Verification

Machine-reviewed only. Independent checkers verified the finite coloring, coverage and orbit counts. An independent AI review checked the written reduction. Human expert review and Lean formalization remain pending. The replay checks 5,563 representatives covering all 183,579,396 ten-omission patterns and the proper color classes in all 35 palettes. The independent census checked 5,787,936 point placements. DRAT-trim verified both traces in RUP-only mode.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (25 November 2026), Theorem 1 and Propositions 4 and 7](https://arxiv.org/abs/2504.01233v2)
- [Tomás Correia, Boolean 12-cube diameter-four partition bound (5 December 2026)](https://doi.org/10.5281/zenodo.24866425)
- [Tomás Correia, Boolean 12-cube diameter-six partition bound (5 December 2026)](https://doi.org/10.5281/zenodo.24867751)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Responses API (GPT-6.2 Sol high) assisted the mathematical reduction, search, code, certificate checks and exposition. A separate session of the same model independently reviewed them on 5 December 2026. OpenAI Codex prepared this edition.

The diameter-eight proof and independent review were recorded on 5 December 2026. The project’s diameter-four and diameter-six editions were released that day at 15:27:23 and 16:33:16 UTC. [Diameter-four edition](https://doi.org/10.5281/zenodo.24866425) · [Diameter-six edition](https://doi.org/10.5281/zenodo.24867751)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
