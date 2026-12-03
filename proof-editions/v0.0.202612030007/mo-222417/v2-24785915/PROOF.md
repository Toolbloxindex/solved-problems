# A two-sphere counterexample to preservation of connected invertibles

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/222417) (2015).

**Counterexample.** Let $A$ be the complex unital C*-algebra of continuous $2\times2$ matrix paths on $[0,1]$ that are diagonal at the endpoints. Its invertible group is connected and that of $C(S^2,A)$ is disconnected. In this example $C(S^2,A)$ identifies with the proposed C*-tensor product $C(S^2)\otimes A$.

## Proof

### The path algebra has connected invertibles

A path of matrices in $A$ is invertible exactly when every matrix on the path is invertible, since the pointwise inverse is continuous and diagonal at the endpoints. Start with a pointwise invertible path. Its top-left entry is nonzero at the endpoints. Approximate this continuous entry uniformly by a polynomial in the real path parameter. The polynomial is Lipschitz on the interval. Its image is covered by $N$ disks of radius $O(1/N)$, so it has planar area zero. An arbitrarily small constant shift therefore makes the image avoid zero. The resulting small perturbation of the matrix path is connected to the original by linear interpolation staying in the open set of invertibles. The off-diagonal entries and their endpoint values are preserved.

With the top-left entry $a$ nonzero, factor a matrix with entries $a,b,c,d$ into two triangular factors and a diagonal factor. For $0\le\tau\le1$ use
$$
\begin{pmatrix}1&0\\ \tau ca^{-1}&1\end{pmatrix}
\begin{pmatrix}a&0\\0&d-ca^{-1}b\end{pmatrix}
\begin{pmatrix}1&\tau a^{-1}b\\0&1\end{pmatrix}.
$$
At $\tau=1$ this is the given matrix, and at zero it is diagonal. Every factor is invertible, and both endpoint matrices of each path stay diagonal since $b$ and $c$ vanish there. A diagonal path contracts by shrinking its interval parameter to one endpoint. An invertible constant diagonal matrix then connects to the identity because $\mathbb C^\times$ is path connected. Thus the invertibles of $A$ are path connected.

### An obstruction over $S^2$

Regard $S^3$ as the suspension of $S^2$, with its suspension points chosen as $(1,0)$ and $(-1,0)$ in the unit sphere of $\mathbb C^2$. Both are first columns of unitary diagonal matrices. For each suspended point, interpret its four real coordinates as a unit vector $(z,w)\in\mathbb C^2$. The matrix with columns $(z,w)$ and $(-\overline w,\overline z)$ has determinant one and first column $(z,w)$. This gives a continuous family of invertible matrix paths over $S^2$, diagonal at both endpoints.

Suppose this family could be joined to the identity in the invertibles of $C(S^2,A)$. Normalize the nonzero first column throughout the joining path. This gives a homotopy into $S^3$ on the suspension cylinder, but at the ends the first column can vary in its equatorial circle. Postcompose with the self-map of $S^3$ that collapses the closed southern hemisphere to the south pole and maps the northern hemisphere onto the whole sphere. Explicitly, with north pole $p$ and last coordinate $x_4$, it is $x\mapsto 2\max(x_4,0)x-p$. It is homotopic to the identity by normalized straight-line interpolation because its value is nowhere antipodal to $x$. This postcomposition makes both endpoint slices constant, since diagonal columns lie in the equator. The homotopy now descends to the suspension by the compact quotient map.

At the initial endpoint it is the collapse map itself, and at the final endpoint it is constant. This would make the identity of $S^3$ null-homotopic, contradicting the no-retraction theorem for the closed four-ball. The invertibles of a unital Banach algebra form an open subset and are locally path connected, so the failure of a path to the identity proves disconnectedness.

## Lean statements

- `OMA.S_mo_222417.main` states the proposed equivalence of connected invertible groups. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-222417/statement.lean).
- `OMA.disproof` constructs the diagonal-endpoint path algebra and the sphere obstruction. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-222417/proof.lean).
