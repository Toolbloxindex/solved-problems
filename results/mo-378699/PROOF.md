# A vector-bundle description of the circle model for odd K-theory

Let $X$ be compact Hausdorff. Under the collapse map $X\times S^1\to(X\times\mathbb R)^+$ that sends $X\times\{1\}$ to infinity, the image of reduced degree-zero complex K-theory consists exactly of classes represented by differences $[E]-[F]$ in which the two bundles restrict to trivial bundles of equal rank on $X\times\{1\}$.

## Proof

For nonempty $X$, stereographic projection identifies the complement of $X\times\{1\}$ with $X\times\mathbb R$. Compactness of $X$ identifies the quotient by that closed slice with the one-point compactification. Indeed a compact set away from the slice corresponds to a compact set of $X\times\mathbb R$, and the complements of such sets give neighborhoods of the collapsed point. A bundle pulled back from this quotient is trivial on the slice, with rank the dimension of its fiber at infinity. Equal ranks there are exactly the reduced condition on a difference of two bundles.

Conversely, let $E$ be a vector bundle trivial on the slice. Choose a frame there. Represent $E$ by a continuous idempotent matrix on the compact Hausdorff base, extend each coordinate of the frame to the base by the extension theorem for continuous functions, and project these extensions into the bundle by its idempotent. Independence of the frame persists on a neighborhood of the slice. On a smaller such neighborhood the bundle has the same rank as it has on the slice, by local constancy of rank, so the extended frame trivializes it there.

Descend the bundle to the quotient. Use the resulting trivial bundle on the image of the neighborhood of the slice and the original bundle away from the slice, where the collapse is a homeomorphism. The existing trivialization glues these bundles on their overlap. Its pullback is $E$ and its rank at infinity is the rank of the trivial restriction of $E$. Apply the same construction to $F$. When their slice ranks agree, their descended difference is reduced at infinity. This gives the reverse inclusion for classes, since the construction starts with any representative having the stated restrictions. For empty $X$ the product is empty and the assertion has only the zero class.

[Source problem on MathOverflow](https://mathoverflow.net/questions/378699)
