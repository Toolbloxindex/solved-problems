# The image of odd complex K-theory under circle pullback

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/378699) (2020).

**Theorem.** Let $X$ be compact Hausdorff. Let $c:X\times S^1\to(X\times\mathbb R)^+$ send $X\times\{1\}$ to infinity and act by stereographic projection off the slice. A virtual bundle class on $X\times S^1$ is the pullback along $c$ of a reduced degree-zero class if and only if it can be represented by $[E]-[F]$ with $E$ and $F$ trivial of equal rank on $X\times\{1\}$.

Two differences represent the same virtual class when their cross sums become isomorphic after adding a common bundle. A difference on $(X\times\mathbb R)^+$ is reduced when its two ranks at infinity agree.

## Proof

For nonempty $X$, stereographic projection identifies the complement of $X\times\{1\}$ with $X\times\mathbb R$. Compactness of $X$ identifies the quotient by that closed slice with the one-point compactification. Indeed a compact set away from the slice corresponds to a compact set of $X\times\mathbb R$, and the complements of such sets give neighborhoods of the collapsed point. A bundle pulled back from this quotient is trivial on the slice, with rank the dimension of its fiber at infinity. Equal ranks there are exactly the reduced condition on a difference of two bundles.

Conversely, let $E$ be a vector bundle trivial on the slice. Choose a frame there. Represent $E$ by a continuous idempotent matrix on the compact Hausdorff base, extend each coordinate of the frame to the base by the extension theorem for continuous functions, and project these extensions into the bundle by its idempotent. Independence of the frame persists on a neighborhood of the slice. On a smaller such neighborhood the bundle has the same rank as it has on the slice, by local constancy of rank, so the extended frame trivializes it there.

Descend the bundle to the quotient. Use the resulting trivial bundle on the image of the neighborhood of the slice and the original bundle away from the slice, where the collapse is a homeomorphism. The existing trivialization glues these bundles on their overlap. Its pullback is $E$ and its rank at infinity is the rank of the trivial restriction of $E$. Apply the same construction to $F$. When their slice ranks agree, their descended difference is reduced at infinity. This gives the reverse inclusion for classes, since the construction starts with any representative having the stated restrictions. For empty $X$ the product is empty and the assertion has only the zero class.

## Lean statements

- `OMA.S_mo_378699.main` states the image characterization for stable classes of idempotent image bundles. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-378699/statement.lean).
- `OMA.solution` descends the two bundles and checks their ranks at infinity. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-378699/proof.lean).
