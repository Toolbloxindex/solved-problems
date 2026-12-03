# The complement of a square crossing an annulus is connected

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/479839) (2024).

**Theorem.** Let $f:[0,1]^2\to[0,1]\times S^1$ be a topological embedding which locally extends at every point of the square to a smooth map into $\mathbb R\times\mathbb C$ with injective derivative there. Assume $f$ takes the left edge into the rim at height zero and the right edge into the rim at height one. The two remaining open edges map into the cylinder interior. The complement of its image is connected.

## Proof

### Local behavior

Away from the annulus boundary, use local coordinates supplied by the embedding. At a square interior point the image fills a neighborhood. At a point in the interior of a horizontal side it occupies a closed half of a neighborhood. Along the interior of either vertical edge, which maps to a boundary circle, the image fills a relative neighborhood in the annulus. At a corner it occupies a closed quadrant within a half-plane neighborhood. The derivative of each ambient extension takes values in the tangent plane of $\mathbb R\times S^1$ at the image point. For an interior point this follows by differentiating the circle equation, and for edges and corners it follows by continuity from square interior points. Project the ambient extension onto local height and angle coordinates. The derivative in these two coordinates is invertible, so the inverse function theorem applies. By embedding and compactness, the neighborhood can also be chosen to avoid the image of the portion of the square outside the coordinate patch. In the boundary cases the vertical edge lies on the annulus boundary, its derivative along the boundary is nonzero, and the inward normal to the square maps to the inward side of that boundary. In fact the extension has constant height on the line segment representing the vertical edge, and its normal derivative has strict inward sign there. At a corner, the two image arcs therefore give a sector inside the half-plane, whose complementary sector is connected. The last assertion follows from the one-sided image condition and invertibility of the derivative.

In particular the complement in a sufficiently small neighborhood of each point of the image is connected if nonempty. The intersection of its closure with the image consists of precisely the two horizontal sides, including the corners. The complement is nonempty, for example beside either horizontal side.

### A separation cannot meet both sides

Suppose the complement splits as two disjoint nonempty relatively open sets $U,V$. Their closures in the annulus are disjoint. They cannot meet off the square because the separation is relative to the open complement, and they cannot meet on the square because a small local complement would then meet both pieces despite being connected.

Each horizontal side is connected and lies in the union of those two disjoint closures, so each side lies wholly in one closure. Their two endpoints on the lower boundary circle can be joined along the closure of the arc of that circle complementary to the left edge. To see this, the left edge is an embedded compact interval in the circle and it is the entire intersection of the square image with that circle, by the local descriptions above and the boundary conditions. The open complementary arc lies off the square. It is connected, so it lies in one piece of the separation, and both endpoints belong to that piece's closure. Therefore the two horizontal sides belong to the same closure, say $\overline U$.

Now the annulus is the union of $\overline U$ together with the closed square image, and $\overline V$. Both sets are closed and nonempty. They are disjoint because the square can meet $\overline V$ only on its horizontal sides, which lie in $\overline U$. This contradicts connectedness of the annulus.

## Lean statements

- `OMA.S_mo_479839.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-479839/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-479839/proof.lean).
