# A triangle criterion for 13-part diameter-eight partitions

Internal computer-assisted result · 5 December 2026 UTC

## Result

Let $S\subseteq\{0,1\}^{12}$ have Hamming diameter exactly eight and one weight parity. Suppose there are three words $a,b,c$ of that parity, at pairwise Hamming distance four, with every member of $S$ within distance eight of each of them. The words $a,b,c$ may be outside $S$. Define
$$
E=\{x\in S:\text{exactly one of }d(x,a),d(x,b),d(x,c)\text{ equals }8\}.
$$
If $|E|\le 2$ and every pair in $E$ has Hamming distance at most six, then $S$ partitions into at most 13 parts, each of Hamming diameter at most seven.

## Proof

Translate by $a$. The two nonzero anchors now have weight four, and their supports intersect in two places because their mutual distance is four. Permute coordinates so their intersection is in positions $0,1$ and their separate differences are in positions $2,3$ and $4,5$. In little-endian binary the anchors become $0,15,51$. The common parity becomes even.

Let $D$ be the even words within distance eight of all three normalized anchors. Enumerate its words using Hamming distance. There are 1,279 words at distance eight from zero, two or three anchors, and 585 words at distance eight from exactly one. Denote the former set by $C$ and the latter set by $L$. An input with exceptional set $E$ is contained in the union of $E$ and those members of $C$ within distance eight of every member of $E$.

The isometries of the cube that preserve the unordered anchor triangle can permute the anchors in all six orders. After prescribing where the three anchors map, the remaining choices permute positions inside each of the three two-coordinate blocks and the six-coordinate block. The independent enumeration checks the resulting $6(2!)^3 6!=34{,}560$ maps. Their orbits partition $L$ into four singleton types and its 122,850 unordered pairs at distance at most six into 81 types.

For $E$ empty, the certificate provides a full 13-coloring of the distance-eight graph of $C$. For each of the four singleton types and 79 of the pair types, it provides a full 13-coloring of the corresponding trim. For each of the last two pair types, the initial assignment on the trim has exactly one monochromatic distance-eight edge $xy$. An input omitting $x$ or $y$ can restrict that assignment. If it contains both, all of its words are within distance eight of both, and the certificate provides a full 13-coloring of that smaller trim. For these two types the coverage formulas pin the exceptional pair and forbid all pairs farther than eight. The covers omitting $x$ and $y$ force both words to be selected by a hypothetical uncovered input. The final proper coloring supplies a miss clause consisting of words incompatible with one of those two words. Unit propagation refutes each formula. [Certificate replay](stage-11/README.md)

Apply the applicable normalized coloring to the image of $S$ and pull it back along the isometry. The diameter bound on $S$ and the absence of same-color distance-eight pairs give the asserted parts.

## Source and verification

This is a structural case of Günter M. Ziegler's $\mathrm{Borsuk}(12;8)$ problem. The dimension-11 comparison and the covering-system method are due to Igor Batmanov and Vsevolod Voronov. A checked 310-point input has a distance-eight four-clique and satisfies the criterion with two exceptional points. Its explicit coloring uses 12 colors. The unrestricted diameter-eight case and optimality remain open here. [Ziegler, §§2–3](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/074PREPRINT.pdf) · [Batmanov–Voronov, Propositions 4 and 7](https://arxiv.org/html/2504.01233v2) · [Example](stage-11/boundary.json)

OpenAI Codex (GPT-6 family, exact variant and effort unavailable) assisted the reduction, search, checks and writing. The finite certificates have machine replay. The written reduction remains machine-reviewed only, with separate-session review, human expert review and Lean formalization pending. [Replay instructions](stage-11/README.md)
