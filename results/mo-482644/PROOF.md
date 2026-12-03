# A compact nondiscrete projective realization space of a polytope

A convex polytope can have a projective realization space that is compact and nondiscrete. The checked construction has 136 vertices and uses the quotient of all realizations of one face lattice by projective equivalence. The official LeftToSolve checker verified the construction in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/482644)

## A compact family of configurations in dimension three

Use the compact set of triples $x,y,z\ge0$ satisfying

$$
x+y+z=3,\qquad xyz=1-1/45793.
$$

It is closed and bounded. It is infinite because above an interval of $x$ around one, the quadratic for $y,z$ has positive discriminant and positive roots. The triple product is just below its unique maximum of one on the simplex. The checked estimates bound $|x-1|$ and $|y-1|$ uniformly near zero.

For each parameter, form 34 vectors in $\mathbb R^3$. Their coefficients are given below. The moving vectors are specified by three lists $A,B,C$ and equal $A+(x-1)B+(y-1)C$. The list includes three coordinate axes, a frame vector with all three entries nonzero, and the vector $(x,y,z)$. Three of the moving vectors have determinant $45793(xyz-(1-1/45793))$, so they are dependent on precisely the stated parameter level.

For the remaining triples of vectors, the determinant signs are constant across the compact set. The finite check expands a determinant into a cubic polynomial in $x-1,y-1$. Either all coefficients vanish or the constant term dominates the sum of the variations using the parameter bounds. Only triples involving one of the seven moving vectors need this check, as all others are constant. The same determinant incidences also recover the configuration. Normalize the three axis directions and the frame vector. The incidences construct the fixed vectors in order as intersections of pairs of projective lines. The positive coordinates of the distinguished moving vector give $x,y,z$ after normalizing their sum to three. The incidences then give the other moving vectors relative to this one, and their determinant imposes the cubic equation. The signs decide the positive rescalings after normalizing the directions. These checks are on the explicit vectors, with the finite incidence and determinant certificates in the formal proof.

## Passing from configurations to polytopes

For each of the 34 vectors take two copies of that vector and two of its negative to obtain a balanced list of 136 vectors. Its span has dimension three. Use its kernel as the space of homogeneous affine evaluation vectors in a Gale transform. The all-ones vector belongs to the kernel by balance. A choice of basis with that vector first gives a full-dimensional affine point configuration. The Gale face criterion says that a subset of these points is a face exactly when the complementary Gale vectors admit a positive dependence using all indices of the complement. Each singleton is a vertex because removing one of the doubled signed list still leaves a strictly positive dependence. The determinant signs determine the positive dependences, so every member of the parameter family has the same face lattice.

Conversely, any realization of that face lattice, after matching its vertex labels, has Gale vectors with the same positive-dependence supports. The dependencies on doubled vectors force the identical directions within each pair of copies, and those on opposite copies force the opposite directions. The positive-dependence supports of the signed list thereby recover the determinant incidences and relative signs of the original 34 directions. The normalized-incidence calculation just described gives one of the parameter configurations. Gale duality then identifies the corresponding polytope projectively, since the remaining changes of the Gale vectors are a common invertible linear change and positive rescalings of the individual vectors. The map from the compact parameter set to the projective realization space is continuous by choosing the kernel basis using the three fixed axis columns, and it is surjective by this reconstruction. Hence the quotient is compact.

In the marked configuration, a projective equivalence fixes the three axis directions and the frame direction. It is diagonal from the first three conditions and scalar from the fourth. It then fixes the normalized $(x,y,z)$. An unmarked equivalence can make only finitely many identifications, because there are only finitely many vertex permutations. Thus the projective realization space is infinite, and an infinite compact space cannot be discrete.

## Coordinates used in the configuration

| Index | Fixed vector | Index | Fixed vector | Index | Fixed vector |
|---:|:---|---:|:---|---:|:---|
| 0 | $(1,0,0)$ | 9 | $(1,0,4)$ | 18 | $(7,-1,0)$ |
| 1 | $(0,1,0)$ | 10 | $(3,7,-8)$ | 19 | $(7,-7,-4)$ |
| 2 | $(0,0,1)$ | 11 | $(4,7,-4)$ | 20 | $(0,6,-1)$ |
| 3 | $(2,7,-8)$ | 12 | $(1,0,-1)$ | 21 | $(5,-6,-4)$ |
| 4 | $(0,7,-8)$ | 13 | $(0,1,-1)$ | 22 | $(5,-6,37)$ |
| 5 | $(2,7,0)$ | 14 | $(1,-1,0)$ | 23 | $(5,-6,1)$ |
| 6 | $(1,7,-4)$ | 15 | $(0,7,-4)$ | 24 | $(13,35,-48)$ |
| 7 | $(1,7,-8)$ | 16 | $(28,-7,-24)$ | 25 | $(53,-53,362)$ |
| 8 | $(1,0,-8)$ | 17 | $(7,5,-6)$ | 26 | $(6360,-7632,47065)$ |

| Index | $A$ | $B$ | $C$ |
|---:|:---|:---|:---|
| 27 | $(1,1,1)$ | $(1,0,-1)$ | $(0,1,-1)$ |
| 28 | $(1,-3,0)$ | $(1,0,0)$ | $(0,0,0)$ |
| 29 | $(0,1,-4)$ | $(0,0,0)$ | $(0,1,0)$ |
| 30 | $(-3816,0,45793)$ | $(0,0,-45793)$ | $(0,0,-45793)$ |
| 31 | $(1,10,-8)$ | $(1,7,-8)$ | $(0,0,0)$ |
| 32 | $(-7,1,9)$ | $(0,0,0)$ | $(-7,1,6)$ |
| 33 | $(8,-6,1)$ | $(-5,6,-1)$ | $(-5,6,-1)$ |
