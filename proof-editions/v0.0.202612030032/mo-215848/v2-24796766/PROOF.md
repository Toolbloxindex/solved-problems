# A counterexample to the geometric-median claim for minimum-area polygon fans

## Source and exact scope

The MathOverflow problem “Basic question about discrete minimal surfaces,” catalogued by jellybean, asks which height at an interior point of a convex polygon minimizes the area of a piecewise-linear graph with prescribed vertex heights. It also asks how the solution relates to the geometric median of the lifted vertices. [Source problem](https://mathoverflow.net/questions/215848)

The upstream Lean repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @jonradoff) uses the fan triangulation from the interior point. For $n>3$ planar vertices $v_0,\ldots,v_{n-1}$, the polygon convention is that every vertex other than the endpoints of a directed edge $v_i v_{i+1}$ lies strictly to its left. Indices are taken modulo $n$, and $P$ is the convex hull of the vertices. Given vertex heights $u_i$ and an interior point $x$, put $V_i=(v_i,u_i)$ and $X_h=(x,h)$. The graph at height $h$ is the union of the triangles with corners $X_h,V_i,V_{i+1}$. Its area $A(h)$ is the two-dimensional Euclidean Hausdorff measure, normalized to agree with ordinary area on a plane. A geometric median minimizes $F(q)=\sum_i\|q-V_i\|$ over $\mathbb R^3$.

Even when the vertical line through the interior fan center contains a geometric median of the noncoplanar lifted vertices, a height that minimizes the fan area can give a strictly larger sum of distances to those vertices. The same example rules out identifying that height with a minimizer of the distance sum along the vertical line, since the line contains a global minimizer. This is a supporting result about the median relationship in the source problem. The height calculation applies to the quadrilateral below.

**Counterexample.** There exist an integer $n>3$, vertices $v_0,\ldots,v_{n-1}\in\mathbb R^2$ satisfying the strict left-of-edge condition above, and real vertex heights $u_0,\ldots,u_{n-1}$ whose lifts $V_i$ are noncoplanar. For these data there are an $x\in\operatorname{int} P$ and real heights $h_0$ and $h$ satisfying
$$
\begin{aligned}
F(X_{h_0}) &\le F(q) &&\text{for every }q\in\mathbb R^3,\\
A(h) &\le A(t) &&\text{for every }t\in\mathbb R,\\
F(X_h) &> F(X_{h_0}).
\end{aligned}
$$
A witness has $n=4$, vertices $(1,0),(0,2),(-1,0),(0,-2)$ in that order, heights $0,4,0,4$, and $x=(0,0)$. The height $h_0=4/3$ gives a geometric median, and $h=4/5$ minimizes the fan area. The Lean proof credits the problem note by @advancedsuperintelligence for the witness.

## Proof

### The polygon and its lifts

Lean checks that the successors of indices $0,1,2,3$ are $1,2,3,0$, respectively, then enumerates all $16$ ordered index pairs for the orientation test. Eight pairs survive the endpoint exclusions. In each, the determinant of the directed edge vector and the vector from its initial vertex to the other vertex is $4$.

If $p=(a,b)$ satisfies $\|p\|<1/2$, then $|a|,|b|\le\|p\|$. The weights
$$
\frac14+\frac a2,\qquad
\frac14+\frac b4,\qquad
\frac14-\frac a2,\qquad
\frac14-\frac b4
$$
are nonnegative and sum to $1$. Their weighted sum of the four vertices is $p$, since the first and third weights differ by $a$ and twice the difference between the second and fourth is $b$. The open ball of radius $1/2$ about the origin is therefore contained in $P$.

The lifts are $(1,0,0),(0,2,4),(-1,0,0),(0,-2,4)$. Suppose real coefficients $w_i$ satisfy $\sum_i w_i=0$ and $\sum_i w_i V_i=0$. The three coordinates give $w_0=w_2$, $w_1=w_3$, and $4(w_1+w_3)=0$. Thus $w_1=w_3=0$, and the zero sum gives $w_0=w_2=0$. This is the affine independence criterion. Lean uses the four-element index set in the dimension formula for the affine span, which gives dimension $3$. Since $3>2$, the lifts are noncoplanar. The size hypothesis is $3<4$.

### The geometric median and the distance comparison

For $q=(a,b,c)$, bound each term $\|q-V_i\|$ below by its dot product with the corresponding vector in the list
$$
(-3/5,0,4/5),\quad
(0,-3/5,-4/5),\quad
(3/5,0,4/5),\quad
(0,3/5,-4/5).
$$
Lean machine-checks that each squared norm is $1$, so Cauchy–Schwarz gives the bound for every $q$. The four vectors sum to zero. The first and third dot products contribute constant terms of $3/5$ each, and the second and fourth contribute $22/5$ each. The terms linear in $q$ cancel, giving $F(q)\ge 10$ everywhere.

At $q=(0,0,4/3)$ the distances are $5/3$ to each of $V_0,V_2$ and $10/3$ to each of $V_1,V_3$. The squared distances are $1+(4/3)^2$ and $4+(4/3-4)^2$, respectively. Lean verifies these squared values against $(5/3)^2$ and $(10/3)^2$ by exact arithmetic and takes the nonnegative square roots. The sum is $10$, so $X_{4/3}$ is a global geometric median.

At $X_{4/5}$ the distance sum is
$$
2\sqrt{1+(4/5)^2}+2\sqrt{4+(4/5-4)^2}.
$$
The two radicals are strictly greater than $5/4$ and $15/4$, respectively. Lean machine-checks the comparisons of their squared values, $41/25>25/16$ and $356/25>225/16$, and uses nonnegativity to pass to the square roots. Hence $F(X_{4/5})>2(5/4)+2(15/4)=10$.

### The fan area

Let $T$ be the convex hull of $(0,0),(1,0),(0,1)$, and let $\operatorname{vol}(T)$ be its planar Lebesgue measure. For each of the four sign pairs
$$
(\sigma,\tau)=(1,1),\ (-1,1),\ (-1,-1),\ (1,-1),
$$
use the affine map
$$
(r,s)\longmapsto (\sigma r,2\tau s,h-hr+(4-h)s).
$$
Its values at the three corners of $T$ are $X_h$, $(\sigma,0,0)$ and $(0,2\tau,4)$. Affine maps take convex hulls to convex hulls of the images, so the image of $T$ is the lifted triangle in the indicated quadrant. Lean checks the corner matching for all four sign pairs against the cyclic edge list. Each image is compact because a finite convex hull in Euclidean space is compact, and therefore each image is measurable.

For a linear map $L$ from the Euclidean plane to Euclidean space, the Hausdorff measure image formula used in Lean gives
$$
\mathcal H^2(L(S))=J(L)\operatorname{vol}(S),
\qquad
J(L)^2=\det\bigl((\langle Le_i,Le_j\rangle)_{i,j=0}^1\bigr),
$$
where $e_0,e_1$ are the standard orthonormal basis and $J(L)$ is the nonnegative area scaling factor. The formula applies to the linear part of each affine map because its domain has dimension two, and translation preserves Hausdorff measure by isometry. For columns $(a,0,c)$ and $(0,b,d)$, the Gram determinant is
$$
(a^2+c^2)(b^2+d^2)-(cd)^2=a^2b^2+a^2d^2+b^2c^2.
$$
With $a=\sigma$, $b=2\tau$, $c=-h$ and $d=4-h$, this gives the same scaling factor $\sqrt{4+(4-h)^2+4h^2}$ for each triangle. The sign squares are machine-checked on all four pairs.

Each point of $T$ has both coordinates nonnegative, since each corresponding closed half-plane is convex and contains the three corners. Lean checks those inequalities for each of the three corners and both coordinates. It also checks that each of the $12$ ordered pairs of distinct entries in the four-pair sign list has opposite signs in at least one coordinate. At a point shared by two triangle images, equality in such a coordinate forces the corresponding reference coordinates to vanish. After cancelling the common factor $2$ in the second coordinate if needed, equality of opposite signs times nonnegative numbers gives that their sum is zero. The intersection thus lies in the image of the whole plane under the first affine map with the corresponding column of its linear part set to zero. The Gram determinant then vanishes by the displayed formula. The measure scaling law gives zero two-dimensional Hausdorff measure for that image, using multiplication by zero in the extended nonnegative reals even for the whole reference plane.

The four measurable images consequently have pairwise null intersections. Finite additivity under this hypothesis gives
$$
A(h)=\sum_{i=0}^3 \sqrt{4+(4-h)^2+4h^2}\,\operatorname{vol}(T).
$$
Lean embeds each real square-root factor into the extended nonnegative reals before multiplying by the reference area. For every real $t$ the radicand satisfies
$$
4+(4-t)^2+4t^2=\frac{84}{5}+5(t-4/5)^2.
$$
It is smallest at $t=4/5$ because the square is nonnegative. Monotonicity of the square root and multiplication by the nonnegative reference area give $A(4/5)\le A(t)$ term by term. The distance sum at the minimizing height $4/5$ is strictly larger than the distance sum at height $4/3$, which proves the counterexample.

## Lean statements

- `OMA.S_mo_215848.main` is the universal implication that the counterexample refutes. Under the size, convexity, interior and noncoplanarity hypotheses, it asserts that if a geometric median lies on the vertical line through $x$, then every area-minimizing height lifts $x$ to a geometric median. The definitions `IsConvexPolygon`, `lift`, `fanGraph`, `fanArea` and `IsGeometricMedian` specify the conventions for this implication. [Lean statement](statement.lean)
- In `OMA.Mo215848`, the definitions `vertices`, `heights` and `lifted` give the witness. The declarations `vertices_convex`, `origin_interior` and `lifted_noncoplanar` verify its geometric hypotheses.
- In the same namespace, `distance_sum_lower` gives the global lower bound $10$, and `median_distance_sum` gives equality at height $4/3$. The declarations `median_height` and `area_height_not_median` establish the median property at $4/3$ and its failure at $4/5$.
- The declarations `panel_image_measure` and `panel_det_sq` give the measure scaling law and its squared factor for the affine maps. The declarations `fanPanel_image`, `fanPanel_measurable` and `fanPanels_aeDisjoint` identify the four lifted triangles and justify adding their areas. The declaration `area_formula` computes that sum, and `area_minimum` proves that $4/5$ minimizes it over all real heights.
- `OMA.disproof` instantiates the universal implication with this witness and derives a contradiction. [Lean proof](proof.lean)
