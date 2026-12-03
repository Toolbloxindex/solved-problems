# Proof
For an integer diameter $n$, count points of the integer lattice whose squared distance from the disk center is at most $(n/2)^2$. Translating a center by an integer vector gives a bijection of the counted lattice points, so every attainable count occurs for a center in the closed unit square. For these centers, a covered lattice point has both coordinates between $-n$ and $n+1$. In `LatticeDiskDefinitions.lean`, `coveredCount` counts these points and `a` takes the minimum of the nonempty set of counts. The final declaration `OMA.solution` states that applying `a` to $21,\ldots,40$ gives the following list in order.

$$
\begin{array}{rrrrr}
332 & 374 & 408 & 438 & 484 \\
522 & 560 & 608 & 648 & 698 \\
740 & 794 & 846 & 894 & 952 \\
1006 & 1060 & 1124 & 1184 & 1248
\end{array}
$$

In `LatticeDiskCertificate.lean`, reflections and a coordinate swap reduce the unit square to the triangle $0\le x\le y\le 1/2$. Points present throughout the half-unit square contribute a fixed count. Points that cannot occur anywhere in the square are discarded. The remaining points are tested while subdividing rectangles covering the triangle. The farthest corner of each rectangle bounds squared distance to any fixed lattice point throughout the rectangle. A separate directional bound handles lattice points on the circle about the origin, splitting the triangle along $y=4x$. Every surviving rectangle is either certified to contain enough covered points throughout or replaced by four rectangles that cover it. The five `LatticeDiskValues` modules evaluate these certificates with integer arithmetic in Lean. For each diameter a center with coordinates that are integer multiples of $1/200$ attains the lower bound, giving equality.
