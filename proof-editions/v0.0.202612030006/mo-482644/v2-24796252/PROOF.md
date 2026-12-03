# A compact nondiscrete projective realization space of a polytope

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/482644) (2024).

**Theorem.** There is a convex polytope with 136 vertices whose projective realization space is compact and nondiscrete. This space is the quotient of all vertex enumerations with the same face order, up to projective maps taking one entire convex hull onto another. The topology is the quotient of the subspace topology on the vertex coordinates.

## Proof

### A compact family of configurations in dimension three

Set $c=1-1/45793$ and consider triples $x,y,z\ge0$ satisfying $x+y+z=3$ and $xyz=c$. This set is closed and bounded, and all three coordinates are positive. For $x$ in an open interval about one, the equation $y(3-x-y)=c/x$ has two positive roots. At $x=1$ the discriminant is positive, and this and positivity of the roots persist for nearby $x$. Hence the parameter set is infinite.

For the determinant estimates we use $|x-1|,|y-1|\le1/128$. The identity
$$
(x-1)^2(4-x)=4-4xyz-x(y-z)^2
$$
gives $(x-1)^2(4-x)\le4/45793$. Since $0\le x\le3$, first obtain $(x-1)^2\le4/45793$ and hence $x\le2$. Now $4-x\ge2$ gives $(x-1)^2\le2/45793<1/128^2$. The same argument applies to $y$.

The coordinates below give 34 nonzero vectors $v_i$. The last seven are $A+(x-1)B+(y-1)C$. The first three are the axes, the fourth is a frame direction with all coordinates nonzero, and $v_{27}=(x,y,z)$. Multilinearity expands any triple determinant as a cubic polynomial in $x-1,y-1$. There are 3,058 strictly ordered triples with a moving vector other than the exceptional triple $(28,29,30)$. For each of these, Lean checks that either all ten coefficients vanish or the sum of absolute values of the nine nonconstant coefficients is strictly below 128 times the absolute value of the constant coefficient. Every nonconstant monomial has absolute value at most $1/128$, so these determinants have constant signs. Triples of fixed vectors are constant, and the remaining determinant is $\det(v_{28},v_{29},v_{30})=45793(xyz-c)=0$, also checked in Lean.

### Recovering the marked configuration

The same signed linear dependencies recover all the normalized directions. Normalize three independent axis vectors to the coordinate directions using a linear change and positive rescalings. The dependency with vector 3 fixes the signs of its three coordinates; a diagonal change with positive coefficients and a rescaling then normalize it to $(2,7,-8)$. The dependency with vector 27 indicates that its three coordinates are positive, so normalize their sum to three. This gives a candidate parameter $(x,y,z)$.

With the axes, frame and vector 27 in place, the incidence table below recovers all other directions. Each row for index $e$ asserts that the intersection of the projective lines through $(v_a,v_b)$ and $(v_c,v_d)$ is the direction of $v_e$. Lean checks the identity
$$
(v_a\times v_b)\times(v_c\times v_d)=m\,v_e
$$
with the listed nonzero multiplier $m$. In any configuration with the same dependencies, the two zero determinants for those incidences put the corresponding vector in both projective lines. Induction over the rows then gives its direction, since the nonzero cross product shows that the lines intersect in exactly that direction. Its sign relative to the chosen vector is determined by the signed dependencies with the axes. Applying the determinant condition on $(28,29,30)$ now gives $xyz=c$. Conversely the determinant bounds ensure that every triple on the parameter set has the same signs.

### Passing between configurations and polytopes

For each of the 34 vectors use two copies each of $v_i$ and $-v_i$ to obtain a balanced list of 136 Gale vectors $w_j$. The rank is three. Regard their matrix as a map $\mathbb R^{136}\to\mathbb R^3$. Its kernel contains the all-ones vector by balance. Fix one positive copy of each axis as the three pivot indices $k_0,k_1,k_2$. With $e_i$ the coordinate vectors in $\mathbb R^{136}$, the vectors $e_j-\sum_a (w_j)_a e_{k_a}$ for nonpivot $j$ are a basis of the kernel. Their sum is the all-ones vector. Replacing the basis vector for one fixed nonpivot index by this sum gives a basis with the all-ones vector first. Use these basis vectors as rows of a matrix. Its columns are homogeneous vectors $(1,p_i)$ for points $p_i$ in dimension $132=136-3-1$.

A nonempty complement of a face is exactly the support of a dependency of the $w_j$ with coefficients positive at every index in the complement. Indeed a supporting affine functional gives its nonnegative slack vector in the kernel, vanishing on just that face. Conversely such a kernel vector is an affine evaluation vector, so its zero set on the hull gives the face. The full face corresponds to the zero vector, and the empty face to a strictly positive vector. Removing a single index leaves a positive dependence on all remaining indices. In each signed pair assign positive weights so the total on each sign is the same. Therefore all 136 indices are distinct vertices. The same determinant signs give the same supports of positive dependencies. In rank three, signs of minimal linear dependencies are obtained from triple determinants by completing an independent sublist to a basis. A positive dependence is a sum of minimal positive dependencies. A nonzero dependence in the cone of nonnegative solutions can be split along a dependence on its own support until the pieces have minimal support. Thus a support is a union of supports of minimal positive dependencies, and the face lattice stays fixed.

Conversely, take any realization of that face lattice, match its vertices with the chosen labels, and select Gale vectors using the kernel of its affine evaluation matrix. The face criterion gives exactly the same supports of positive dependencies. A support of size two consisting of opposite signed copies forces their directions to be opposite. Using both signs against the same copy then forces the two copies with each sign to have the same directed ray. Each Gale vector in the realization is thus a positive multiple of a signed representative for its index. The positive-dependence supports on signed copies determine the zero determinants and signs of minimal dependencies of the 34 representatives. For example, a dependency on a given list with prescribed signs is detected by choosing the corresponding signed copies. In particular these supports give the incidences and relative signs used in the normalization above, so the resulting normalized list is one of the parameter configurations. A common invertible change in the Gale vectors leaves the kernel unchanged, and positive column rescalings induce reciprocal coordinate rescalings of the kernel. On the homogeneous columns that is precisely a projectivity, since any remaining change is a change of basis in the affine evaluation space. Positivity ensures that it maps the entire convex hull onto the other convex hull.

The homogeneous columns vary continuously with the parameter by the displayed basis construction. Thus the compact parameter set maps continuously and surjectively to the realization quotient, so that quotient is compact. A projectivity preserving the marks induces a common invertible transformation on the Gale directions with positive scalings. Fixing the three axes makes the transformation diagonal. Fixing the frame direction makes it scalar. Hence it preserves the normalized coordinates of vector 27 and gives the same parameter. An unmarked quotient class has only finitely many possible vertex permutations, and any given permutation can match at most one parameter to a chosen representative of the class. The infinite parameter set therefore has infinitely many quotient classes. A compact discrete space is finite, so this quotient is nondiscrete.

### Coordinates used in the configuration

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

### Projective intersections used in the reconstruction

| Recovered index $e$ | $a,b$ | $c,d$ | Multiplier $m$ |
|---:|:---:|:---:|---:|
| 4 | $(3,0)$ | $(2,1)$ | 1 |
| 5 | $(3,2)$ | $(1,0)$ | 1 |
| 6 | $(5,4)$ | $(3,1)$ | 32 |
| 7 | $(6,2)$ | $(3,0)$ | 7 |
| 8 | $(7,1)$ | $(2,0)$ | -1 |
| 9 | $(5,4)$ | $(2,0)$ | -14 |
| 10 | $(8,5)$ | $(3,0)$ | 56 |
| 11 | $(10,9)$ | $(6,0)$ | 28 |
| 12 | $(11,1)$ | $(2,0)$ | -4 |
| 13 | $(12,7)$ | $(2,1)$ | -7 |
| 14 | $(12,7)$ | $(1,0)$ | -7 |
| 15 | $(6,0)$ | $(2,1)$ | 1 |
| 16 | $(15,12)$ | $(14,4)$ | 1 |
| 17 | $(16,1)$ | $(14,6)$ | -16 |
| 18 | $(17,13)$ | $(1,0)$ | -1 |
| 19 | $(14,2)$ | $(12,6)$ | -1 |
| 20 | $(19,17)$ | $(2,1)$ | -14 |
| 21 | $(20,12)$ | $(14,9)$ | -5 |
| 22 | $(21,2)$ | $(18,12)$ | -1 |
| 23 | $(21,22)$ | $(13,14)$ | 41 |
| 24 | $(14,23)$ | $(10,11)$ | -1 |
| 25 | $(22,10)$ | $(2,14)$ | -1 |
| 26 | $(2,22)$ | $(25,24)$ | 2 |
| 31 | $(1,8)$ | $(13,27)$ | -1 |
| 32 | $(2,18)$ | $(12,27)$ | -1 |
| 33 | $(0,20)$ | $(14,27)$ | 1 |
| 28 | $(0,1)$ | $(3,31)$ | -8 |
| 29 | $(1,2)$ | $(16,32)$ | 21 |
| 30 | $(2,0)$ | $(26,33)$ | -6 |

## Lean statements

- `OMA.S_mo_482644.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-482644/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-482644/proof.lean).
