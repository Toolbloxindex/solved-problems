# At most 13 parts of diameter at most seven for same-parity diameter-eight subsets of the Boolean 12-cube under two diameter-edge conditions

## Result

**Theorem.** Let S be a subset of the Boolean 12-cube of Hamming diameter exactly eight whose vertices all have the same weight parity. Fix a diameter edge. Its eight differing coordinates are the edge coordinates, and its four agreeing coordinates are the outside coordinates. A wing is the unordered pair of additional vertices of a distance-eight four-clique containing the edge. An input point blocks a wing if its distance to either wing vertex exceeds eight. A wing is compatible when no input point blocks it. Wing vertices may lie outside S. Measure supports and projections after translation by the first endpoint. The set S partitions into at most 13 parts of Hamming diameter at most seven if some diameter edge satisfies either condition.

1. For some pair of edge coordinates, at least 19 of the 20 wings separating that pair are compatible. A wing separates the pair if each wing vertex has exactly one of the two coordinates in its edge support.
2. Each input point blocks at most one of the 35 wings, and the outside projection lies in a four-cube Hamming ball of radius two.

## Source and scope

Günter M. Ziegler poses $\operatorname{Borsuk}(d;k)$ in §3 of his 2001 chapter. [Source](https://doi.org/10.1007/3-540-45506-x_12)

The unrestricted diameter-eight case in dimension 12 and optimality of the bounds remain open here.

Batmanov and Voronov established the dimension-11 diameter-eight bound in Theorem 1 and Proposition 7 and supplied the covering method used here. [arXiv:2504.01233v2](https://arxiv.org/abs/2504.01233v2)

The project’s diameter-four, diameter-six and shared-edge editions were released on 5 December 2026 at 15:27:23, 16:33:16 and 17:28:29 UTC, respectively. The shared-edge result informed the search. The two conditions here have their own certificates. [Diameter four](https://doi.org/10.5281/zenodo.24866425) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) · [Shared-edge criterion](https://doi.org/10.5281/zenodo.24868785)

## Proof

Translate by the first endpoint and place the eight differing coordinates first. The anchors are $0$ and $255$ in integer encoding. The input now has even weight and lies within distance eight of both anchors. A vertex at distance eight from both has edge weight $u$ and outside weight $v$ satisfying $u+v=8$ and $8-u+v=8$. Hence it has four bits set in each block. Two such vertices have distance eight exactly when their edge supports are complementary, giving $\binom{8}{4}/2=35$ wings.

**Separating wings.** Move the chosen coordinate pair to positions 6 and 7. A separating wing is determined by the three other edge coordinates of its endpoint using position 6. There are $\binom{6}{3}=20$ triples. Omit the incompatible wing if one exists, or any wing otherwise. Permute positions 0 through 5 to make the omitted triple $\{0,1,2\}$. The normalized input lies in the even domain within distance eight of both anchors and both vertices of each remaining wing. The [explicit coloring](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-12-cube-diameter-eight-edge-covers/stage-7/family-1.jsonl) colors the entire 1,162-vertex distance-eight graph in at most 13 colors.

**Blockers and projection.** Among the 1,914 even vertices within distance eight of both anchors, 1,340 block at most one wing. Restrict to those projecting into the given radius-two ball. One anchor projects to zero, so the center has weight 0, 1 or 2. Outside coordinate permutations preserve the anchors and permute the wings, reducing the centers to $0$, $1$ and $3$ in the four-bit encoding. The [explicit colorings](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-12-cube-diameter-eight-edge-covers/stage-7/projection.jsonl) color the resulting distance-eight graphs on 822, 780 and 958 vertices in at most 13 colors.

Restrict the applicable coloring to the image of the input and pull it back. The input has diameter eight and same-color pairs avoid distance eight, so every part has diameter at most seven.

## Verification

Machine-reviewed only. An independent AI session reviewed the written reduction and replayed the finite checks. Human expert review and Lean formalization remain pending. Independent checkers reconstructed the four domains and verified the explicit colorings. They checked all 560 labeled pair and omission choices and all 11 admissible projection centers. DRAT-trim accepted both coverage refutations and an auxiliary all-20 trace in RUP-only mode.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (25 November 2026), Theorem 1 and Propositions 4 and 7](https://arxiv.org/abs/2504.01233v2)
- [Jonathan P. McCammond and Günter M. Ziegler, The 0/1-Borsuk Conjecture is Generically True for Each Fixed Diameter, Theorems 7.1–7.3](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf)
- [Tomás Correia, Boolean 12-cube diameter-eight shared-edge criterion (5 December 2026)](https://doi.org/10.5281/zenodo.24868785)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Codex (GPT-6 family, exact model variant and effort unavailable) assisted the mathematical reduction, search, checkers and exposition. A separate Codex session independently reviewed the result on 5 December 2026. OpenAI Codex prepared this edition and replayed the certificates.

The project’s diameter-four, diameter-six and shared-edge editions were released on 5 December 2026 at 15:27:23, 16:33:16 and 17:28:29 UTC, respectively. The shared-edge result informed the search. The two conditions here have their own certificates. [Diameter four](https://doi.org/10.5281/zenodo.24866425) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) · [Shared-edge criterion](https://doi.org/10.5281/zenodo.24868785)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
