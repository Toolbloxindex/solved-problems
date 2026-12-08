### Fully commutative elements

The heap of a reduced expression of a fully commutative element is a poset on its letter positions. Equal or noncommuting labels give comparable positions in the order of the word. The right weak interval below the element is the lattice of order ideals of this poset, by Stembridge's Theorem 3.2.

The parts of a partition have join the top element and pairwise meet the identity. Their ideals therefore cover the heap and are pairwise disjoint. Comparable positions belong to the same part because an ideal contains every position below one of its members. Consequently, the maximal positions split across the ideals, and no label can occur twice among these maxima. Their labels are exactly the right descents.

Each connected component of the Coxeter graph on the support must stay in one ideal. Conversely, different components generate commuting standard parabolic factors. Grouping those factors gives precisely the nonidentity parts of a partition, by the reduced-product inversion formula. Every element of a right-angled Coxeter system is fully commutative, since the finite braid moves between distinct generators are commutations.

### Affine alcoves and the rank-three check

For each positive finite root $f$ let $k_f(w)$ be the floor of $f$ on the alcove of $w$. The left inversions in family $f$ correspond to the integer levels from the fundamental strip to the alcove, and $\ell(w)=\sum_f |k_f(w)|$. Two nonempty separating sets in the same family overlap if both are on the same side of the fundamental strip. If they lie on opposite sides, their union cannot be the separating set of an alcove. Hence a bipartition is equivalent to two nonzero realizable vectors with disjoint nonzero support that sum to the top vector.

Integer shifts in the simple-root coordinates preserve the wall arrangement. Every floor vector is uniquely a translated vector of one of the finitely many alcove types in the unit cube. The type determines which walls are present. The signs of the floor coordinates determine which of these walls separate the alcove from the fundamental alcove, and hence give right descents.

The finite checks enumerate all compatible ordered pairs of alcove types and realizable signs, and test the descent identity on each pair. The counts are 12 in $\widetilde A_2$, 26 in $\widetilde B_2$, and 58 in $\widetilde G_2$, with zero violations. Exact elimination verifies realizability. A second check scans a bounded box whose completeness follows from the same translation inequalities. This accounts for alcoves of every length.

### The finite type $H_4$

Exact reflection matrices generate all 14,400 elements, and breadth-first distances give their lengths. Every possible part lies below its top in right weak order. The census traverses those lower intervals and looks up the inversion complement of each potential part. The 10,967 unordered proper bipartitions all satisfy right-descent additivity. A second enumeration by signed root permutations agrees at every length.

### Affine length series

For any fixed affine Weyl system, the finite type list gives a Presburger formula for realizable floor vectors. The condition for a bipartition adds existentially quantified realizable vectors and disjointness of their supports. Encoding each coordinate by its unique positive and negative parts makes the length constraint linear. The finite fibers at each length count the elements, and Woods's Theorem 1.10 gives a rational generating function. The complementary Presburger formula counts partition-irreducible elements by Hohlweg and Pons's amalgamation lemma.

In $\widetilde A_2$ a realizable vector satisfies $c=a+b+\epsilon$ with $\epsilon\in\{0,1\}$. Every bipartition has a singleton-support part. The three possible singleton parts yield the top vectors $(-1,m,m)$, $(m,-1,m)$ and $(m,-m,1)$ for nonzero integers $m$. There are three distinct tops at $|m|=1$ and six at each larger absolute value. Thus $\mathrm{Bip}(q)=3q^3+6q^5/(1-q^2)$.
