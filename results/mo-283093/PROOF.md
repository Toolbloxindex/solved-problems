# No starting noncollinear triangle keeps the stated iterated Delaunay process both free of collinear triples and bounded in diameter

Every noncollinear starting triangle in the stated circumcenter iteration either eventually produces a collinear triple or generates point sets of unbounded diameter.

## Proof

Normalize the initial circumcircle to the unit circle, with center at the origin. The first update inserts the center. Classify the possible next circumcenters on the perpendicular bisectors of pairs of sites, using the empty open disk condition of the Delaunay rule. The bisector calculation either produces a collinear triple or forces a further center on a ray outside the previously generated sites. The acute and obtuse cases give the needed distance growth if no collinear triple appears. This contradicts bounded diameter in the normalized coordinates. Similarities preserve the circumcenter update, collinearity and boundedness, so the conclusion transfers to the original triangle.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-283093) at revision `938111cf712f92d0396aaeb853f8318828eaf97d`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/283093).
