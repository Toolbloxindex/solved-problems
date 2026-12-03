# One copy of each of the 261 hypercube nets makes a supertile for three-space

## Source and exact scope

Joseph O’Rourke asked whether the $261$ unfoldings of the unit four-dimensional cube can be joined face to face, each used once, to make a tile whose congruent copies fill three-space. The checked statement counts shapes up to all Euclidean isometries, including reflections. An unfolding places the eight cubical facets with disjoint interiors in $\mathbb R^3$ and connects them along hinges where the placements agree pointwise on the common ridge of the original facets. [MathOverflow 420028 (2022)](https://mathoverflow.net/questions/420028).

**Theorem.** There is an indexed family of $261$ unfoldings of the unit four-cube such that every unfolding solid is congruent to exactly one member. The placed cubes of distinct members have pairwise disjoint interiors. The graph on the members, with an edge for two cubes meeting in a whole square face of each, is connected. The union tiles $\mathbb R^3$ by congruent copies with pairwise disjoint interiors.

## Proof outline

The complete argument, including the exact tables of cube placements, moves, and verification of their finite checks, is the checked Lean proof.

### Reducing all unfoldings to a finite search

Move the facet with axis zero and side zero to the standard cube with its given coordinates. Across a retained hinge the neighboring cube must lie on the opposite side of the common square from the first cube, by disjointness of interiors. Agreement at corresponding points of the square and this choice of side fix the next cube's placement. The relative placement is integral, with a permutation and flips of the coordinate axes. Induction along hinge paths puts all facets on the integer cube grid. Each occupied cell can be specified by its lower corner and each oriented placement by that corner, a permutation of the three axes, and three flip bits.

Begin with the normalized root facet. For each partial placement, try every ordered pair of a placed and an unplaced facet with different fixed axes, fold across their common ridge, and keep the result if the new cell has a distinct corner. Every unfolding occurs after seven extensions. Indeed, while some facet is missing, a hinge path from the root to it has a first edge leaving the placed set, and that edge supplies an allowed extension.

Instead of expanding the full search, the checked certificate uses eight lists of representative partial placements, of sizes $1,1,2,6,17,58,152,261$. Lean checks the initial row, and for each row before the final level it computes all the allowed extensions just described. For each extension, a stored pointer must name an in-range row at the next level and a relabelling and rigid motion taking that row to the extension, with equality checked on every facet. Lean also checks all $103$ relabelling entries used for this purpose, including their inverse facet maps and compatibility with the relative folds. Since the relabellings preserve the allowable extension operation, induction covers every full search result. For every final row Lean checks equality of its transformed set of cell corners with the corners of its indicated net. Independently, for each listed net Lean checks its eight distinct corners and a seven-edge hinge certificate reaching all facets.

### Distinguishing the shapes

An isometry taking one grid solid to another carries boundary to boundary. For each coordinate, choose a cube whose upper face in that coordinate has maximal position in the solid. The relative interior of that face lies in the boundary. Its image lies in a plane and in the union of the finitely many integer coordinate planes containing the target boundary. A planar open square cannot be covered by finitely many lines, so its plane must be one of those coordinate planes. This sends each coordinate normal to a coordinate normal up to sign. It also sends a plane at an integer coordinate to another such plane in each direction, so the translation part is integral. The isometry therefore carries integer cubes to integer cubes and acts on their lower corners by a signed permutation and an integer translation. In particular it preserves the multiset of the values
$$
s(c)=\sum_d 9^{\|c-d\|^2}
$$
where $c,d$ run over the occupied lower corners of one net. The finite check reduces the sum of the squares of $s(c)$ modulo $1{,}000{,}000{,}007$. Lean checks the computed residue of each of the $261$ nets against a stored rank in a table whose consecutive entries it checks are strictly increasing. At every such rank it also checks the stored inverse index. This proves the residues are all distinct, so the nets are pairwise noncongruent. Combined with coverage of the search, this gives exactly one representative of every shape.

### Assembling a connected tile

The placement table specifies a permutation, flips, and an integer translation for each net. Let $c$ be the lower corner of a placed cube and use the residue
$$
\pi(c)=c_1+2c_2+4c_3\pmod{2088}.
$$
For each of the $261\cdot8$ placed cubes, Lean computes this residue and checks that the owner table at that residue returns exactly its pair of net and facet indices. Hence their residues are distinct. Lean checks the equal cardinalities of the cube index set and residue group, making the residue map bijective.

The placements can be adjusted by offsets in $\ker\pi$ to make their adjacency graph connected without changing their residues. In the quotient, an integer-grid path between any two chosen corners gives a path of net owners, discarding steps that keep the same owner. Thus the quotient graph on owners is connected. Choose a rooted spanning tree in that graph. When placing a child, translate it by a period vector so that the pair of cubes realizing its edge to its parent are actual grid neighbors: the difference between the requested corner and its current corner lies in $\ker\pi$ by the residue equation. This connects the chosen nets by full square faces. The cube interiors are disjoint because different cubes still have different residues and occupy integer grid cells.

Translate the resulting union by the lattice $\ker\pi$. Every integer cube corner has exactly one representative among the placed cubes modulo this lattice, so it is occupied by exactly one translated cube. The integer cubes cover $\mathbb R^3$. The translates of the finite union have disjoint interiors, since an intersection of interiors would contain a point away from the grid planes, hence inside a single cube shared by both translates. This gives the required monohedral tiling.

## Lean statements

`OMA.S_mo_420028.main` states the complete enumeration, connected assembly, and tiling claim. `OMA.Mo420028.normalize_unfolding` and `OMA.Mo420028.covers_actual_unfoldings` give exhaustive coverage. `OMA.Mo420028.all_signatures_distinct` gives uniqueness. `OMA.Mo420028.covering_certificate` checks the residue packing, `OMA.Mo420028.result_of_quotient_frames` connects the nets and tiles space, and `OMA.solution` combines the results. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-420028/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-420028/proof.lean).
