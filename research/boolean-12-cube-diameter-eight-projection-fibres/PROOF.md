# At most 13 parts of diameter at most seven for same-parity diameter-eight subsets of the Boolean 12-cube with a radius-two projection ball, at most one outside fibre and at most one blocked wing per noncentral in-ball point

## Result

**Theorem.** Let S be a same-weight-parity subset of the Boolean 12-cube with Hamming diameter exactly eight. Suppose S has a diameter edge with endpoints a and b. Project onto the four coordinates on which a and b agree. A wing is the pair of other vertices of a distance-eight four-clique in the cube containing the edge. A point blocks a wing if its distance from either of those vertices exceeds eight. Assume a closed Hamming ball of radius two contains the common projection of a and b and misses at most one occupied projected value. Each point of S projecting into the ball away from its center blocks at most one wing of the edge. The blocker count is unrestricted at the center and at any exceptional projected value, which may represent multiple points. Then S partitions into at most 13 parts of Hamming diameter at most seven.

## Source and scope

This is a special case of Ziegler’s $\operatorname{Borsuk}(12;8)$. The unrestricted diameter-eight case in dimension 12 and optimality of the bounds remain open here. It extends the projection-ball criterion in the [earlier edge-cover edition](https://doi.org/10.5281/zenodo.24869463). [Ziegler, §§2–3](https://doi.org/10.1007/3-540-45506-x_12) · [Batmanov–Voronov’s covering method and dimension-11 bound](https://arxiv.org/abs/2504.01233v2)

## Proof

Write $\pi$ for the projection onto the four agreeing coordinates. Translate by $a$ and permute the coordinates to take $a=0$ and $b=255$, with the eight differing coordinates at the low end of the bit word. Every input point lies in the 1,914-point domain $D$ of even words within distance eight of both anchors. A common distance-eight neighbor must have four ones in each coordinate block, by adding and subtracting the two distance equations. Two common neighbors form a wing exactly when their low eight-bit supports are complementary. The wing vertices range over the full cube. This gives $\frac{\binom{8}{4}}{2}=35$ wings.

The projected anchor is now zero, so the center has weight at most two. Choose $z$ outside the ball as the exceptional value. If there are no exceptions, any of the five outside values works. The containing trim consists of the words $x\in D$ such that $\pi(x)\in\{c,z\}$, or such that $d(\pi(x),c)\le2$ and $x$ blocks at most one wing. Permutations of the four outside coordinates preserve the anchors and the wings. They reduce the 55 labeled pairs $(c,z)$ to eight representatives. The checker enumerates every labeled pair and its full orbit. [Checker](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-12-cube-diameter-eight-projection-fibres/stage-8/verify.py)

Full colorings cover $(1,6)$, $(1,14)$ and $(1,15)$. The other cases are $(0,7)$, $(0,15)$, $(3,4)$, $(3,12)$ and $(3,13)$.

Every palette assigns up to 13 colors and is proper on the distance-eight graph of its colored domain. The full palettes give direct containment proofs. In the other cases, the membership CNF pins both anchors and forbids joint selection of any pair at distance greater than eight. Each proper partial palette, transported by a verified trim-preserving cube isometry, yields a clause that a hypothetical uncolorable set must select some word outside its colored domain. All five reconstructed CNFs have checked RUP refutations. Therefore every valid input is covered by a proper palette. Its distance bound converts the restricted coloring to the claimed partition. [Certificate replay](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-12-cube-diameter-eight-projection-fibres/REPLAY.md)

## Verification

Machine-reviewed only. An independent AI session reviewed the written reduction and replayed the finite checks. Human expert review and Lean formalization remain pending. Two checkers verified all 55 labeled center and exception choices in eight orbits, three full colorings, 24 partial colorings and 35,598 cover clauses. DRAT-trim accepted five RUP refutations. A separate Python checker verified the five LRAT cores. Replay used Python 3.14.4 and DRAT-trim built with GCC 15.2.0. Research repository base b2035e3002cdb3844370086944fd858101add116.

## References

- Diameter-eight special-case statement by Tomás Correia. Original partition problem by [Karol Borsuk (1933)](https://doi.org/10.4064/fm-20-1-177-190).
- [Günter M. Ziegler, Coloring Hamming Graphs, Optimal Binary Codes, and the 0/1-Borsuk Problem in Low Dimensions (2001), §3](https://doi.org/10.1007/3-540-45506-x_12)
- [Igor Batmanov and Vsevolod Voronov, The Borsuk Problem for Subsets of the Vertices of the Boolean Cube in Dimensions 10 and 11 (25 November 2026), Theorem 1 and Propositions 4 and 7](https://arxiv.org/abs/2504.01233v2)
- [Jonathan P. McCammond and Günter M. Ziegler, The 0/1-Borsuk Conjecture is Generically True for Each Fixed Diameter, Theorems 7.1–7.3](https://web.math.ucsb.edu/~mccammon/papers/borsuk.pdf)
- [Tomás Correia, Boolean 12-cube diameter-eight edge-cover criteria (5 December 2026)](https://doi.org/10.5281/zenodo.24869463)

## Credits and license

Günter M. Ziegler posed the parameterized 0/1-Borsuk question in 2001, following Karol Borsuk’s 1933 Euclidean partition problem. Tomás Correia is credited for this special-case statement.

OpenAI Codex (GPT-6 family, exact model variant and effort unavailable) assisted the mathematical reduction, search, checkers and exposition. A separate Codex session independently reviewed the result on 5 December 2026. OpenAI Codex prepared this edition and replayed the certificates.

The project’s diameter-four, diameter-six, shared-edge and earlier edge-cover editions were released on 5 December 2026 at 15:27:23, 16:33:16, 17:28:29 and 18:02:48 UTC, respectively. This theorem extends the earlier projection-ball criterion by allowing one outside fibre and exempting the center from the blocker limit. [Diameter four](https://doi.org/10.5281/zenodo.24866425) · [Diameter six](https://doi.org/10.5281/zenodo.24867751) · [Shared-edge criterion](https://doi.org/10.5281/zenodo.24868785) · [Earlier edge covers](https://doi.org/10.5281/zenodo.24869463)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); checker code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Bundled DRAT-trim retains its MIT licence.
