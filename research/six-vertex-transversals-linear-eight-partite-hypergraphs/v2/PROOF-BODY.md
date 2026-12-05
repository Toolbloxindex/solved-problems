## Blocks and pairing

Index the edges by points. The vertices on each of the eight sides partition these points into incidence blocks, and every pair appears in exactly one block across the sides. A collection of blocks therefore gives a transversal exactly when its union contains every point. After choosing $j$ blocks covering $u$ points, pair the remaining points and take their common block, allowing a singleton at the end. On 20 points, $u\ge 8+2j$ with $j\le6$ is sufficient for a six-block cover.

## Residual covers and side capacities

The written argument through 19 edges is included in the paper. Pair counting on restricted partitions gives four-block covers through ten points and five-block covers through fourteen. A 20-edge counterexample can therefore have neither a block of size at least six nor two disjoint 5-blocks. Its 5-blocks lie on distinct sides and meet pairwise. Four through one point would cover 17 points, enough by pairing.

On one side, let $f,a,b$ count its 5-, 4- and 3-blocks. Disjointness gives $5f+4a+3b\le20$. Pairing gives $3f+2a+b\le7$. The pairs on the side number at most

$$
10f+6a+3b+\left\lfloor\frac{20-5f-4a-3b}{2}\right\rfloor.
$$

Maximizing this expression under the two bounds and summing over the sides shows that there are between three and eight 5-blocks. If there are $k$ of them, the total number $q$ of 4-blocks satisfies $30-3k\le q\le24-k$.

## Exact search

The triple intersections determine the possible incidence shapes of the 5-blocks. Each triple uses three label pairs, while every other pair supplies one point belonging to exactly its two blocks. The remaining points are private to a 5-block or outside all of them. The high-degree cases use a search for compatible 4-block families, with a direct counting argument when six 5-blocks have no triple intersections.

For $3\le k\le5$, at least $6-k$ sides contain a 5-block and two 4-blocks. The search marks that many such sides, enumerates possible shapes of their blocks up to relabeling, and checks every resulting root. At $k=3,4$ the search uses pointwise incidence bounds from the 19 pair partners of each point, and tests every possible $q$ in the interval above. At $k=5$ it suffices to check a subfamily of 15 compatible 4-blocks retaining the marked pair. Pair uniqueness and the union criterion constrain the extensions in every branch. The searches exclude all 23, 215 and 2,123 marked roots for $k=5,4,3$, respectively. The paper gives the bounds and the details of the high-degree checks.
