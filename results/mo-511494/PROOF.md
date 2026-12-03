# The proposed mutually farthest boundary configurations do not exist at every size in three-dimensional convex bodies

There is a size $k\geq 4$ for which no three-dimensional convex body has the proposed arrangement of $k$ mutually farthest boundary points in the surface metric.

## Proof

Assume there is such an arrangement of size $k$. Choose a pair at greatest Euclidean distance among its points and scale that distance to one. The arrangement lifts to the boundary of the parallel body at that scale by choosing supporting normals at its points. The lifted points lie in a fixed Euclidean ball. Cover that ball by finitely many balls of radius $1/8$ and choose $k$ larger than the number of cover elements. Two lifted points lie in one cover element. A short boundary path between them projects to a short boundary path between the original points, using that nearest-point projection onto a convex body is nonexpanding. This contradicts the common farthest-distance requirement, which gives a lower bound from the selected Euclidean pair.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-511494) at revision `8d9089cb74863a8d1b31d548255b22e35d00ac63`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/511494).
