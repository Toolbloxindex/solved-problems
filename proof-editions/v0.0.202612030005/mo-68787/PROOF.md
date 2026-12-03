# Torsion-free injective quasi-coherent sheaves on an integral scheme

Every torsion-free injective object in the category of quasi-coherent sheaves on an integral scheme $X$ is a direct sum of copies of its sheaf of rational functions.

## Proof

Let $\eta$ be the generic point with function field $K$, write $j:\operatorname{Spec}K\to X$, and let $F$ be the given sheaf. There is a natural map $F\to j_*F_\eta$. On an affine open its restriction is the localization map from a torsion-free module over a domain to the tensor product with the fraction field, hence injective. The target is quasi-coherent. Indeed the generic point map is affine, and on every nonempty affine chart its pushforward comes from the same $K$-vector space, regarded as a module over the chart's ring through the inclusion into $K$.

Injectivity of $F$ in the quasi-coherent category gives a retraction of this monomorphism. The complementary summand is a quasi-coherent subsheaf of $j_*F_\eta$ and is therefore torsion-free. Its generic stalk is zero because the original map on that stalk is the identity. A torsion-free quasi-coherent sheaf with zero generic stalk is zero, by the same injection on each affine chart. Thus $F\cong j_*F_\eta$.

A $K$-basis of $F_\eta$ identifies it with a direct sum of copies of $K$. On every nonempty affine chart, the corresponding sections of $j_*F_\eta$ are the direct sum of the same copies of $K$, with the restriction maps induced by the function field. This identifies the sheaf with the asserted direct sum of copies of $\mathcal K_X$.

[Source problem on MathOverflow](https://mathoverflow.net/questions/68787)
