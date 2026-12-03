# A proper map out of a smooth reduction need not give a Cartesian scheme pushout

Over $mathbb C$, a proper map from the smooth reduction of a nonreduced scheme to a reduced scheme need not extend to a square that is simultaneously a pullback and a pushout.

## Proof

The construction glues two affine charts for the reduction, a smooth proper curve over the ground field. It then glues their square-zero thickenings so that the resulting nonreduced scheme has the same underlying points as its reduction. The gluing formulas imply that the restriction on global sections from the thickening to the reduction is injective, even though the closed immersion of the reduction is not an isomorphism. Use the proper structure map from the reduction to the ground-field point.

If the reduction were the pullback of that point along a map from the thickening, each point of the thickening would lie over its image. That image lies in an affine open neighborhood. On this neighborhood the two maps from the thickening, directly and through the ground-field point, agree on the reduction. Injectivity on global sections forces them to agree on the thickening. The pullback property would then give a retraction of the reduction inclusion over the thickening, forcing the inclusion to be an isomorphism. This contradicts nonreducedness. In particular there can be no square with both universal properties.

The official LeftToSolve checker verified the [counterexample in Lean 4](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030017/results/mo-140363). Found with AI assistance. [Source problem](https://mathoverflow.net/questions/140363).
