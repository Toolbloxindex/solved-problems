# For each prescribed dimension in [0,1], a subset of the real line with that Fourier, Hausdorff and Minkowski dimension

For each $s$ from zero through one there is a subset of the real line with Fourier, Hausdorff, and Minkowski dimensions all equal to $s$.

## Proof

For the endpoint dimensions use a point and a compact interval. For $0<s<1$, construct a recursive dyadic set retaining $2^{\lfloor ns\rfloor}$ cells at scale $2^{-n}$. The address measure distributes its mass equally among retained cells. Counting cells gives the Minkowski dimension, and the cell mass bounds give the Hausdorff dimension. Choose the orientations in the nontrivial refinements using the finite signed-sum estimates in the proof. The scale increment bound for the characteristic function, combined with the Fourier kernel estimates and a sum over scales, gives Fourier decay for every exponent below $s$. That proves the Fourier lower bound and the Hausdorff upper bound on Fourier dimension gives equality.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-371960) at revision `30f8cd6e5011349a91d3a1f51b09dfb5d17eb7ac`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/371960).
