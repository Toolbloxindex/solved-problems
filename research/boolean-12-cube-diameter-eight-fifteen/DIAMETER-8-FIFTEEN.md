# Fifteen parts suffice at Hamming diameter eight in the Boolean 12-cube

Tomás Correia · Independent researcher · Internal draft, 5 December 2026

## Abstract

Every subset of the Boolean 12-cube of Hamming diameter eight admits a partition into at most 15 parts of diameter at most seven. A radius-three near-cover in length 11, due to Ruturaj R. Raval, lifts to 15 caps of the even 12-cube. Its 28 uncovered words consist of 12 single-coordinate changes and 16 three-coordinate changes around one odd word. The triples form the addition table of the Klein four group. We use this structure to place the uncovered words outside any given input of diameter eight. The proof uses elementary matching arguments and a finite check of the cap complement.

## 1. Statement and comparison

**Theorem 1.** If $S\subseteq\{0,1\}^{12}$ has Hamming diameter exactly eight, it partitions into at most 15 nonempty parts of Hamming diameter at most seven. In one weight parity, the construction covers every set of diameter at most eight by 15 radius-three Hamming balls and gives parts of diameter at most six.

Günter M. Ziegler poses $\mathrm{Borsuk}(d;k)$ for every exact-diameter input and asks for at most $d+1$ parts. Igor Batmanov and Vsevolod Voronov prove the dimension-11 comparison with 12 parts and develop the universal covering method. A published 16-word radius-three covering-code bound in length 11 implies a 16-part bound for arbitrary diameter-eight inputs in dimension 12, by the parity lift below. Theorem 1 reduces this bound by one part, or 6.25%. It applies to the whole diameter-eight class. The 13-part question and the least universal number of parts remain open here. [Sources and precedence](stage-12/LITERATURE.md)

## 2. A near-cover and its complement

Write words as bit masks, use $\oplus$ for exclusive-or and number coordinates from 0 to 11, least significant first. Lift each length-11 word $x$ in Raval's 15-center construction by appending the bit that gives odd weight. Appending the bit that gives even weight identifies the length-11 cube with the even half of the 12-cube. If a length-11 center and point differ in $d$ coordinates, their opposite-parity lifts differ in $d+1$ when $d$ is even and in $d$ when $d$ is odd. Distance at most three is preserved in both directions. The same lift justifies the comparison from the published length-11 covering bound. [Raval's pinned construction](https://github.com/ruturajr-raval/binary-covering-code-11-3/blob/3543518d89d35f57753caa25a8ce73b004c4561b/data/search/k2-11-3-near-cover-28.txt)

Set $h=2647$. The even words outside the 15 lifted radius-three balls are exactly $h\oplus 2^i$ for $0\le i<12$ and

\[
 h\oplus 2^{a_r}\oplus 2^{b_s}\oplus 2^{c_{r+s}}
 \qquad(r,s\in\mathbb F_2^2).
\]

Here addition on indices $0,1,2,3$ is binary exclusive-or. The ordered coordinate blocks are $a=(0,11,8,4)$, $b=(1,3,7,9)$ and $c=(5,2,6,10)$. This identity can be checked by listing the 2,048 even words and comparing their distances to the 15 odd centers. Every permitted placement below consists of translating $h$ to a chosen odd word and permuting the 12 coordinates, so it preserves parity and Hamming distances. [Direct certificate check](stage-12/verify.py)

For each fixed $r$, the triples match the eight coordinates in blocks $b,c$ in four disjoint pairs. Call this the row matching. Label those coordinates by $(0,s)$ and $(1,s)$ in $\mathbb F_2^3$ respectively. The four row matchings are the translation matchings of directions $(1,r)$. Two distinct rows give two disjoint alternating four-cycles. Any three distinct row directions are linearly independent.

## 3. Placing the complement outside the input

Let $S$ be nonempty and even, with diameter at most eight. Choose an odd word $z$ with a maximum number $m$ of neighbors in $S$ at distance one. Let $I$ be the set of coordinate directions of those neighbors. Then $m=|I|\ge1$. Let $w$ be the bitwise complement of $z$. A word $w\oplus 2^j$ has distance at least ten from each $z\oplus 2^i$ for $i\in I$. For a triple $T$, the distance from $w\oplus\bigoplus_{j\in T}2^j$ to $z\oplus 2^i$ is $12-|T\mathbin{\triangle}\{i\}|$, where $\triangle$ denotes symmetric difference. A triple meeting $I$ gives distance ten to at least one of the chosen neighbors. Thus all singleton holes and all triple holes meeting $I$ can be placed around $w$ outside $S$.

Put $\min(m,4)$ indices from $I$ in the first block $a$. If $m\ge4$, every hole is now outside $S$. For $m\le3$, use all of $I$ and fill the remaining $4-m$ positions of $a$ with arbitrary distinct indices from outside $I$. Let $U$ be the remaining eight coordinates. For each of these $4-m$ row indices $j$, let $F_j$ be the graph on $U$ consisting of pairs $\{u,v\}$ for which

\[
 w\oplus 2^j\oplus 2^u\oplus 2^v\in S.
\]

The degree of $u$ in $F_j$ counts some distance-one neighbors in $S$ of the odd word $w\oplus 2^j\oplus 2^u$. It is at most $m$. We choose a labeling of $U$ so that each live row matching avoids its $F_j$.

**Case $m=3$.** The complement of the single forbidden graph has minimum degree at least four on eight vertices and hence has a perfect matching. Indeed, if a maximum matching leaves vertices $u,v$ unmatched, they have no unmatched neighbors. A matched pair contributes at most two to the sum of their degrees, because otherwise the matching can be augmented along those four vertices. There are at most three matched pairs, contradicting $\deg(u)+\deg(v)\ge8$. Put the single live row matching on this perfect matching.

**Case $m=2$.** Let the two indices be $j,k$. Use the previous matching argument to find a perfect matching $M$ in the complement of $F_j$. Put a graph on the four pairs of $M$, joining two pairs when there is a cross-matching of their four vertices that avoids $F_k$. We show this graph has a perfect matching.

For a missing link, each of the two cross-matchings is blocked. Choose one forbidden edge from each. The two edges meet at a vertex of one pair and have distinct endpoints in the other pair. Orient the missing link from the pair containing their common vertex. At any pair there can be at most two missing links, since each link consumes two incidences of forbidden edges and each of the pair's vertices has $F_k$-degree at most two. A pair with two missing links cannot have one incoming and one outgoing, since the incoming link uses both vertices and the outgoing link already uses two incidences at a single vertex. Therefore the missing links contain no triangle, as its vertices would have to alternate between sources and sinks. The missing links also contain no three-edge star by the degree bound. If all three perfect matchings on the four pairs were blocked, selecting a missing edge from each would give three distinct pairwise incident edges. They would form either a triangle or a three-edge star. This proves the claimed matching of pairs.

Use the two corresponding cross-matchings to form a matching $N$ in the complement of $F_k$. The union of $M$ and $N$ consists of two alternating four-cycles. An edge-color-preserving bijection from the two live row matchings to $M,N$ gives the required labeling of $U$.

**Case $m=1$.** The three graphs $F_j$ are matchings. Label $U$ by $\mathbb F_2^3$ so that all pairs of the first forbidden matching have the same nonzero difference $e$. This is possible by completing it to a perfect matching and labeling its pairs by the pairs of a translation matching. Each of the other two forbidden matchings rules out at most four of the seven nonzero directions. Choose distinct allowed directions $d_2,d_3$ for these two rows. Choose $d_1$ outside their span and different from $e$. The three directions are independent and every corresponding translation matching avoids its own forbidden graph. A linear isomorphism taking the three live row directions to $d_1,d_2,d_3$ gives the required labeling.

All uncovered words of the placed near-cover are therefore outside $S$. Assign each input word to its first covering cap. The triangle inequality bounds the diameter of each class by six. For odd inputs, translate by one coordinate and apply the same proof. For a mixed-parity input of diameter eight, use the same 15 color labels on the two parity parts. Cross-parity distances are odd and at most eight, so they are at most seven. This completes the proof.

**Corollary 2.** Every positive-diameter subset of the Boolean 12-cube partitions into at most 15 parts of strictly smaller diameter, using the earlier diameter-four and diameter-six results. Odd diameters use the parity classes. At diameter two, within a single parity one can translate an input point to zero, leaving a pairwise-intersecting family of two-element supports. Such a family is a star or is contained in the three edges of a triangle, giving at most 12 points including zero. The two parities reuse the same palette. At diameter ten, fixing three coordinates gives at most eight classes of diameter at most nine. At diameter twelve, fixing one coordinate gives two classes of diameter at most eleven. Theorem 1 covers the remaining diameter eight. [Diameter four, version 1](https://doi.org/10.5281/zenodo.24866425) · [Diameter six, version 1](https://doi.org/10.5281/zenodo.24867751)

## 4. Verification and limits

The full 2,048-word complement check and the eight-vertex matching checks use integer or support-set arithmetic. The replay also produces and verifies explicit partitions of representative inputs, including all four values of $\min(m,4)$ and a mixed-parity input. The written proof establishes completeness for arbitrary inputs. The optional checked SAT refutations cover the local matching obstructions in the cases $m=2,3$. [Replay and certificate formats](stage-12/README.md)

This draft is computer-assisted and machine-reviewed only. OpenAI Codex (GPT-6 family, exact variant and effort unavailable) assisted the mathematical reduction, code, experiments and exposition. Separate-session review, human expert review and Lean formalization remain pending. Raval supplied the near-cover. The complement placement and its matching argument are the contribution here. The result uses one fixed near-cover up to cube isometry and makes no claim that its 15 centers cover the whole cube, or that 15 is optimal for the diameter-eight class.

## References

- Günter M. Ziegler, *Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions*, LNCS 2122 (2001), 159–171, §§2–3. [DOI](https://doi.org/10.1007/3-540-45506-x_12)
- Igor Batmanov and Vsevolod Voronov, *The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11*, arXiv:2504.01233v2, 25 November 2026, Theorem 1, Propositions 4 and 7, §3. [Preprint](https://arxiv.org/html/2504.01233v2)
- Gérard D. Cohen, Antoine C. Lobstein and Neil J. A. Sloane, *Further Results on the Covering Radius of Codes*, IEEE Transactions on Information Theory 32(5) (1986), 680–694, Table I(a). [Article](https://doi.org/10.1109/TIT.1986.1057227)
- Ruturaj R. Raval, *Binary covering code (11,3)*, pinned near-cover data at `3543518d89d35f57753caa25a8ce73b004c4561b`. [Project](https://github.com/ruturajr-raval/binary-covering-code-11-3)
