# A counterexample to uniformity from vertex and edge transitivity

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/322045) (2019).

**Counterexample.** Label the eight points of $\mathbb F_2^3$ by $0,\ldots,7$, using binary coordinates. Let $P\subset\mathbb R^8$ be the convex hull of the indicator vectors of all four-point affine bases. A four-set is an affine basis precisely when its bitwise sum in $\mathbb F_2^3$ is nonzero. A nontrivial affine dependence over $\mathbb F_2$ uses an even number of the four points, and two distinct points cannot sum to zero. Its indicator is a vertex of the cube $[0,1]^8$, so it is also a vertex of $P$. The affine group permutes the coordinates isometrically and acts transitively on these bases.

## Proof

Two vertices form an edge exactly when their bases share three points. When three are shared, fixing the three common indicator coordinates to one and all coordinates outside the union to zero gives a face consisting of their segment. When at most two are shared, use symmetric basis exchange for the linear bases of the augmented vectors $(1,x)\in\mathbb F_2^4$. Swapping suitable elements of the two differences gives two other bases whose indicators have the same midpoint. The face property then prevents the original segment from being an edge.

An affine map can send the common triple of an edge to any given common triple. The possible fourth points form the other coset of the plane spanned by the triple. Affine maps fixing the plane pointwise act as all translations on this coset. Permuting the common triple also permutes the three nonzero direction differences in its plane transitively. These actions let us send any ordered pair of distinct fourth points to any other, proving edge transitivity.

Now fix coordinates $0$ and $1$ to one and coordinate $2$ to zero. This defines a face. Its vertices correspond to pairs from $\{3,4,5,6,7\}$ after adjoining $0$ and $1$, with $\{4,5\}$ and $\{6,7\}$ excluded because their bitwise sums equal $1$. Two face vertices are at squared Euclidean distance $2$ exactly when the corresponding pairs share one label. The pair $\{3,4\}$ has five neighbors at that distance and $\{4,6\}$ has four. An isometry of the face preserves these counts, so the face fails vertex transitivity. The definition of uniformity requires each nonempty face to be vertex-transitive under its own Euclidean symmetries. This face violates that requirement.

Lean checks the finite data by enumerating the four-subsets of the eight labels and retaining those with nonzero bitwise sum. It checks that the specified coordinate permutations preserve them, that all bases are in the orbit of the standard basis, and that its twelve neighbors are in one orbit under its stabilizer. The checker verifies symmetric exchanges for the other bases and counts five and four neighbors at squared distance two for the two face vertices. The convex-hull argument transfers these checks to the polytope.

## Lean statements

- `OMA.S_mo_322045.main` states the proposed implication from vertex and edge transitivity to face uniformity. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-322045/statement.lean).
- `OMA.disproof` gives the computed affine-basis polytope and the face obstruction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-322045/proof.lean).
