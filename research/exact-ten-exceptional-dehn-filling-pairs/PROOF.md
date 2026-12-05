# Exactly 38 reversing-only exceptional Dehn filling pairs in the one-cusped minimal ten-tetrahedron census

**Theorem.** For orientable finite-volume one-cusped hyperbolic 3-manifolds of minimal ideal size ten, exactly 38 of the 540,610 unordered pairs of distinct exceptional slopes on a common parent give homeomorphic closed fillings. Each occurs on a different parent and admits only orientation-reversing matches with the extending orientations. A parent homeomorphism exchanges 36 pairs. The other two parents are chiral. Thirty-seven pairs have slope intersection number one, and one pair has number two.

## Source and scope

An exceptional slope gives a nonhyperbolic filling. The census has no restriction on parent homology. The classification leaves reversing pairs of hyperbolic fillings open here. [Shana Yunsheng Li, The complete 10-tetrahedra census of orientable cusped hyperbolic 3-manifolds, Theorems 1 and 14](https://arxiv.org/html/2512.02142v2)

Li’s recognition table lists equal names for 37 of the pairs. Goerner, Haraway, Hoffman and Trnkova proved the absence of orientation-preserving pairs and certified the remaining reversing pair in their preprint submitted 22 September 2026. The December computation independently corroborates those results. Project stages 1–3 are dated 5 December 2026 and precede this first public edition.

## Proof

### Exhaustive comparison

Li’s census gives 439,898 distinct exceptional slopes on 144,016 parents, 56 of which have no exceptional slopes. Slopes are primitive peripheral pairs modulo simultaneous sign. For each parent, two exact first-homology computations left the same 3,745 tied pairs. The disjoint outcomes for the whole census were 536,865 separated by integral first homology, 2,746 by multisets of cover homology at indices 2 through 6, 954 by exact recognition and topological invariants, seven by finite images of the filled fundamental groups, and 38 reversing matches. These decisions use marked triangulations and certified invariants. Li’s display names supply historical identifications.

For 36 matches, a combinatorial map of the parent exchanges the slopes with peripheral determinant $-1$. The other matches are `o10_071801` at $(-1,1),(0,1)$ and `o10_144124` at $(1,0),(1,1)$ in Li’s marking. In both cases signed closed triangulations match after reversing one filling. A reversing self-homeomorphism of either filling would compose with the reversing match to give a preserving match of distinct slopes, excluded by Goerner and colleagues. The sole distance-two case is their previously reported pair on `o10_148196` at $(-1,1),(1,1)$.

### Parent actions

Choose a peripheral lattice basis $(e,h)$ with positive determinant, where $h$ is the primitive rational homological longitude. By Mostow–Prasad rigidity a parent homeomorphism acts by a cusp lattice isometry preserving the longitude line. The scale of any lattice similarity is one by covolume. A preserving action is $I$ or $-I$ and fixes every unoriented slope. Up to changing its overall sign, a reversing action sends $h$ to $-h$ and $e$ to $e+kh$ for an integer $k$. For cusp translations $E,H$ of $e,h$, preserving their inner product forces
$$
k=-2\operatorname{Re}(E\overline H)/|H|^2.
$$
Distinct slopes with equal filled first homology have the same nonzero transverse coefficient $p$ after choosing signs. The longitude is the unique slope without a free-rank drop. Off the longitude, the torsion order of the filled homology is $|p|$ times a constant determined by the parent and $e$. To exchange $pe+qh$ and $pe+q'h$ requires $kp=q+q'$.

Verified cusp intervals rule out the required equality for 3,704 of the 3,745 tied pairs. Among the remaining 41, the marked triangulations give 15 exchanges and verified canonical retriangulations give 21 exchanges and three exclusions. Exact double-cover homology gives the last two exclusions. On each of the two chiral parents above, the verified shape puts $k$ strictly between $-1$ and $0$, ruling out every reversing self-homeomorphism. The independent review also excludes every negative-determinant cusp lattice isometry there and verifies disjoint normalized squared lengths for the two slopes on each parent.

## Credits and license

OpenAI Responses API (gpt-6.2-sol high) developed the computation and write-up and independently reviewed and replayed the third stage. OpenAI Codex (GPT-6) independently reviewed the second stage, checked the archived ledgers and prepared this edition. Tomás Correia takes responsibility for the content as published.

Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
